/* ==========================================================
   Strange Stranger — Zero-Persistence Native WebSocket Server
   RAM-Only Queue • Reactions • Replies • Seen • Device Bans
   ========================================================== */

const http = require('http');
const crypto = require('crypto');
const { WebSocketServer, WebSocket } = require('ws');

const PORT = Number(process.env.PORT) || 8080;
const MAX_MESSAGE_LENGTH = 600;
const ANTI_REPEAT_WINDOW_MS = 30000;
const ANTI_REPEAT_SOLO_RETRY_MS = 1800;
const HEARTBEAT_INTERVAL_MS = 25000;
const ONLINE_BROADCAST_THROTTLE_MS = 1500;
const MODERATION_SWEEP_MS = 10 * 60 * 1000;
const REPORT_GRACE_MS = 120000;

// Must match public_html/strangestranger/api/config.php in production
const MODERATION_SALT = process.env.SS_MODERATION_SALT || '4b3a8a93e2d4c32b424dde397ec0c73e31e83549509d05cb';
const MODERATION_SECRET = process.env.SS_MODERATION_SECRET || '467353d7e58d69bb41a34648a28a05410c3557acbe46b61bc20ed27f13a17cb';
const REPORT_TOKEN_TTL_SEC = 1800;
const RAM_REPORT_THRESHOLD = 3;
const RAM_REPORT_WINDOW_MS = 30 * 60 * 1000;
const RAM_BAN_DURATION_MS = 20 * 60 * 1000;

const STRIKE_LIMIT = 5;
const STRIKE_WINDOW_MS = 30 * 60 * 1000;
const DEVICE_BAN_DURATION_MS = 30 * 60 * 1000;

const TRUST_PROXY = process.env.SS_TRUST_PROXY === 'true';

const ALLOWED_ORIGINS = (process.env.ALLOWED_ORIGINS || '')
  .split(',')
  .map((s) => s.trim())
  .filter(Boolean);

const ALLOWED_REACTIONS = new Set(['❤️', '😂', '😮', '😢', '👍', '🔥']);

// Link, shortener, adult, gambling & obfuscation patterns
const BAD_LINK_REGEX = /(?:bit\.ly|tinyurl\.com|t\.co|goo\.gl|cutt\.ly|rb\.gy|is\.gd|shorturl\.at|t\.me|telegram\.me|wa\.me|chat\.whatsapp\.com|discord\.gg|discordapp\.com\/invite|grabify|iplogger|blasze|pornhub|xvideos|xnxx|onlyfans|xhamster|redtube|youporn|1xbet|melbet|bet365|betway|mostbet|javascript:|data:text\/html)/i;
const BAD_TLD_REGEX = /(?:https?:\/\/|www\.|\b)[a-z0-9-]{2,}\.(?:tk|ml|ga|cf|gq|xyz|top|click|loan|porn|xxx|sex|adult|bet|casino)(?=$|[\s/?#!,;:'")\]])/i;
const IP_URL_REGEX = /(?:https?:\/\/|www\.)\d{1,3}(?:\.\d{1,3}){3}(?::\d+)?(?=$|[\s/?#!,;:'")\]])/i;
const ANY_LINK_REGEX = /(?:https?:\/\/|www\.|t\.me\/|wa\.me\/|discord\.gg\/|\b[a-z0-9-]{2,}\.(?:com|net|org|xyz|top|tk|ml|ga|cf|bd|io|me|co|in|info|app|dev)(?=$|[\s/?#!,;:'")\]])(?:\/\S*)?)/i;
const BD_PHONE_REGEX = /(?:\+?880|0)1[3-9][\s.-]?\d{2}[\s.-]?\d{6}\b/;

const LATIN_EXACT_WORDS = new Set([
  'fuck', 'fucker', 'fucking', 'fck', 'fuk', 'fack', 'fvck', 'phuck', 'shit', 'shits', 'bullshit',
  'bitch', 'bitches', 'asshole', 'assholes', 'bastard', 'bastards',
  'dick', 'dicks', 'pussy', 'cunt', 'cunts', 'whore', 'whores',
  'slut', 'sluts', 'rape', 'raped', 'rapist',
  'madarchod', 'maderchod', 'mc', 'bc', 'banchod', 'behenchod',
  'chud', 'choda', 'chuda', 'chudi', 'chudai', 'magi', 'khanki',
  'harami', 'haramjada', 'kuttarbaccha', 'kuttar', 'suorer', 'shuorer',
  'bokachoda', 'bokaachoda', 'bara', 'baal', 'bal', 'gandu', 'randi', 'sala', 'shala'
]);
const LATIN_SUBSTRING_STEMS = [
  'fuck', 'bullshit', 'bitch', 'asshole', 'bastard', 'pussy', 'whore',
  'madarchod', 'maderchod', 'banchod', 'behenchod', 'chudai', 'khanki',
  'harami', 'haramjada', 'kuttarbaccha', 'bokachoda', 'bokaachoda', 'gandu', 'randi'
];
const BANGLA_BAD_WORDS = [
  'মাগি', 'খানকি', 'চুদ', 'চোদা', 'চুদাই', 'মাদারচোদ', 'বাইনচোদ',
  'বোকাচোদা', 'হারামি', 'হারামজাদা', 'কুত্তার বাচ্চা', 'শুয়োরের বাচ্চা', 'গান্ডু', 'রান্ডি'
];

const waitingQueue = new Set();
const ramReports = new Map(); // targetIpHash -> Map(reporterIpHash -> timestamp)
const ramBans = new Map();    // ipHash or "dev:<deviceHash>" -> { until, reason }
const ramStrikes = new Map(); // key -> { count, firstAt }
const stats = { matches: 0, messagesRelayed: 0, gamesRelayed: 0, reactionsRelayed: 0, reports: 0, blockedLinks: 0, deviceBans: 0 };
let onlineBroadcastTimer = null;

function normalizeForLinkCheck(text) {
  return String(text || '')
    .toLowerCase()
    .replace(/hxxps?:\/\//g, 'http://')
    .replace(/\s*(?:\[dot\]|\(dot\)|\{dot\}|\[.\])\s*/g, '.')
    .replace(/\b(bit|t|wa)\s+\.\s*(ly|me)\b/g, '$1.$2');
}

function containsBadLink(text) {
  const norm = normalizeForLinkCheck(text);
  return BAD_LINK_REGEX.test(norm) || BAD_TLD_REGEX.test(norm) || IP_URL_REGEX.test(norm);
}

function containsAnyLinkOrPhone(text) {
  const norm = normalizeForLinkCheck(text);
  return ANY_LINK_REGEX.test(norm) || BD_PHONE_REGEX.test(text);
}

function maskLinksAndPhones(text) {
  if (!text) return '';
  let out = String(text).replace(
    /((?:https?:\/\/|www\.)[^\s]+|\b[a-z0-9-]{2,}\.(?:com|net|org|xyz|top|tk|ml|ga|cf|bd|io|me|co|in|info|app|dev)(?=$|[\s/?#!,;:'")\]])(?:\/[^\s]*)?)/gi,
    (url) => {
      const m = url.match(/^(https?:\/\/|www\.)?([^/?#]+)(.*)$/i);
      if (!m) return '***';
      const prefix = m[1] || '';
      const host = m[2] || '';
      const rest = m[3] || '';
      const dotIdx = host.lastIndexOf('.');
      const name = dotIdx > 0 ? host.slice(0, dotIdx) : host;
      const tld = dotIdx > 0 ? host.slice(dotIdx) : '';
      const maskedName = name.length > 2 ? `${name.slice(0, 2)}***` : '***';
      const maskedRest = rest && rest.length > 1 ? '/***' : '';
      return `${prefix}${maskedName}${tld}${maskedRest}`;
    }
  );
  out = out.replace(/(?:\+?880|0)1[3-9][\s.-]?\d{2}[\s.-]?\d{6}\b/g, (num) => {
    const clean = num.trim();
    return clean.length > 6 ? `${clean.slice(0, 3)}***${clean.slice(-3)}` : '***';
  });
  return out;
}

function normalizeLatinToken(word) {
  return word
    .toLowerCase()
    .replace(/[@4]/g, 'a')
    .replace(/[3]/g, 'e')
    .replace(/[1!|]/g, 'i')
    .replace(/[0]/g, 'o')
    .replace(/[$5]/g, 's')
    .replace(/[7]/g, 't')
    .replace(/[^a-z]/g, '');
}

const PROFANITY_ALLOW_WORDS = new Set(['brandish', 'brandished', 'brandishing', 'standish']);

function containsProfanity(text) {
  if (!text) return false;
  for (const bw of BANGLA_BAD_WORDS) {
    if (text.includes(bw)) return true;
  }
  const tokens = text.match(/[A-Za-z0-9@!$*._-]+/g) || [];
  for (const raw of tokens) {
    const norm = normalizeLatinToken(raw);
    if (!norm || norm.length < 2) continue;
    if (norm.length <= 2 && /\./.test(raw)) continue;
    if (PROFANITY_ALLOW_WORDS.has(norm)) continue;
    if (LATIN_EXACT_WORDS.has(norm) || /^b+a{2,}l+$/.test(norm)) return true;
    const collapsed = norm.replace(/(.)\1+/g, '$1');
    if (collapsed.length >= 4 && LATIN_EXACT_WORDS.has(collapsed)) return true;
    if (norm.length >= 5) {
      for (const stem of LATIN_SUBSTRING_STEMS) {
        if (norm.includes(stem) || collapsed.includes(stem)) return true;
      }
    }
  }
  return false;
}

function normalizeIp(ip) {
  return String(ip || '').trim().replace(/^::ffff:/i, '');
}

function isTrustedProxyIp(ip) {
  const clean = normalizeIp(ip);
  if (!clean) return false;
  if (clean === '127.0.0.1' || clean === '::1') return true;
  if (clean.startsWith('10.') || clean.startsWith('192.168.')) return true;
  if (/^172\.(1[6-9]|2\d|3[01])\./.test(clean)) return true;
  if (/^100\.(6[4-9]|[7-9]\d|1[01]\d|12[0-7])\./.test(clean)) return true;
  if (/^(?:fc|fd|fe80)/i.test(clean)) return true;
  return false;
}

function getClientIp(req) {
  const remote = normalizeIp((req.socket && req.socket.remoteAddress) || '0.0.0.0');
  if (TRUST_PROXY || isTrustedProxyIp(remote)) {
    const cfIp = req.headers['cf-connecting-ip'];
    if (typeof cfIp === 'string' && cfIp.trim()) return normalizeIp(cfIp);
    const xff = req.headers['x-forwarded-for'];
    if (typeof xff === 'string' && xff.trim()) return normalizeIp(xff.split(',')[0]);
  }
  return remote || '0.0.0.0';
}

function hashIp(ip) {
  return crypto.createHash('sha256').update(`${MODERATION_SALT}:${normalizeIp(ip)}`).digest('hex');
}

function hashDevice(deviceId) {
  const clean = String(deviceId || '').replace(/[^a-zA-Z0-9_-]/g, '');
  if (clean.length < 12) return '';
  return crypto.createHash('sha256').update(`${MODERATION_SALT}:dev:${clean}`).digest('hex');
}

function base64url(buf) {
  return Buffer.from(buf).toString('base64').replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/g, '');
}

function signToken(payload) {
  const payloadB64 = base64url(JSON.stringify(payload));
  const sig = crypto.createHmac('sha256', MODERATION_SECRET).update(payloadB64).digest();
  return `${payloadB64}.${base64url(sig)}`;
}

function createReportToken(targetIpHash, reporterIpHash) {
  return signToken({
    target: targetIpHash,
    reporter: reporterIpHash,
    exp: Math.floor(Date.now() / 1000) + REPORT_TOKEN_TTL_SEC
  });
}

function createDeviceBanToken(ipHash, deviceHash, reason) {
  return signToken({
    type: 'device_ban',
    ipHash,
    deviceHash,
    reason,
    duration: Math.floor(DEVICE_BAN_DURATION_MS / 1000),
    exp: Math.floor(Date.now() / 1000) + Math.floor(DEVICE_BAN_DURATION_MS / 1000)
  });
}

function getActiveBanForKeys(keys) {
  const now = Date.now();
  for (const key of keys) {
    if (!key) continue;
    const entry = ramBans.get(key);
    if (!entry) continue;
    if (now >= entry.until) {
      ramBans.delete(key);
      continue;
    }
    return entry;
  }
  return null;
}

function getSocketBan(ws) {
  const keys = [ws.ipHash];
  if (ws.deviceHash) keys.push(`dev:${ws.deviceHash}`);
  return getActiveBanForKeys(keys);
}

function recordStrike(ws, reason) {
  const now = Date.now();
  // Scope boundary strikes to deviceHash so another user on the same Wi-Fi/NAT is never banned
  const key = ws.deviceHash ? `dev:${ws.deviceHash}` : ws.ipHash;

  let entry = ramStrikes.get(key);
  if (!entry || (now - entry.firstAt) > STRIKE_WINDOW_MS) {
    entry = { count: 0, firstAt: now };
  }
  entry.count += 1;
  ramStrikes.set(key, entry);

  if (entry.count >= STRIKE_LIMIT) {
    const until = now + DEVICE_BAN_DURATION_MS;
    ramBans.set(key, { until, reason });
    ramStrikes.delete(key);
    stats.deviceBans += 1;
    const deviceBanToken = createDeviceBanToken(ws.deviceHash ? '' : ws.ipHash, ws.deviceHash || '', reason);
    removeFromQueue(ws);
    endChat(ws, true);
    sendJSON(ws, {
      t: 'banned',
      reason,
      remainingSeconds: Math.ceil(DEVICE_BAN_DURATION_MS / 1000),
      deviceBanToken
    });
    return { banned: true, strikes: entry.count };
  }

  return { banned: false, strikes: entry.count };
}

function recordRamReport(targetIpHash, targetDeviceHash, reporterIpHash, reason) {
  if (!targetIpHash || !reporterIpHash || targetIpHash === reporterIpHash) return;
  const now = Date.now();
  let reporters = ramReports.get(targetIpHash);
  if (!reporters) {
    reporters = new Map();
    ramReports.set(targetIpHash, reporters);
  }
  for (const [rHash, ts] of reporters.entries()) {
    if (now - ts > RAM_REPORT_WINDOW_MS) reporters.delete(rHash);
  }
  reporters.set(reporterIpHash, now);
  stats.reports += 1;

  if (reporters.size >= RAM_REPORT_THRESHOLD) {
    const banData = { until: now + RAM_BAN_DURATION_MS, reason: reason || 'multiple reports' };
    ramBans.set(targetIpHash, banData);
    if (targetDeviceHash) ramBans.set(`dev:${targetDeviceHash}`, banData);
  }
}

const server = http.createServer((req, res) => {
  const reqPath = '/' + (req.url || '/').split('?')[0].replace(/^\/+|\/+$/g, '');
  if (reqPath === '/health') {
    res.writeHead(200, {
      'Content-Type': 'application/json',
      'Cache-Control': 'no-store',
      'Access-Control-Allow-Origin': '*'
    });
    res.end(JSON.stringify({
      status: 'ok',
      app: 'Strange Stranger',
      online: wss.clients.size,
      waiting: waitingQueue.size,
      activeBans: ramBans.size,
      stats,
      uptimeSec: Math.floor(process.uptime())
    }));
    return;
  }

  res.writeHead(200, { 'Content-Type': 'text/plain' });
  res.end('Strange Stranger WebSocket Engine is running.');
});

const wss = new WebSocketServer({
  server,
  maxPayload: 8 * 1024,
  verifyClient: ({ origin }, done) => {
    if (!ALLOWED_ORIGINS.length || !origin) return done(true);
    return done(ALLOWED_ORIGINS.includes(origin), 403, 'Forbidden Origin');
  }
});

function clearRematchTimer(ws) {
  if (ws.rematchTimer) {
    clearTimeout(ws.rematchTimer);
    ws.rematchTimer = null;
  }
}

function removeFromQueue(ws) {
  waitingQueue.delete(ws);
  clearRematchTimer(ws);
}

function endChat(ws, notifyPartner = true) {
  const partner = ws.partner;
  if (!partner) return;

  const now = Date.now();
  ws.partner = null;
  partner.partner = null;

  ws.lastPartnerId = partner.id;
  ws.lastPartnerIpHash = partner.ipHash;
  ws.lastPartnerDeviceHash = partner.deviceHash || '';
  ws.lastPartnerReported = false;
  ws.lastLeftAt = now;

  partner.lastPartnerId = ws.id;
  partner.lastPartnerIpHash = ws.ipHash;
  partner.lastPartnerDeviceHash = ws.deviceHash || '';
  partner.lastPartnerReported = false;
  partner.lastLeftAt = now;

  if (notifyPartner && partner.readyState === WebSocket.OPEN) {
    sendJSON(partner, { t: 'partner_left' });
  }
}

function sendJSON(ws, payload) {
  if (!ws || ws.readyState !== WebSocket.OPEN) return;
  try {
    ws.send(JSON.stringify(payload), (err) => {
      if (err) {
        removeFromQueue(ws);
        endChat(ws, true);
      }
    });
  } catch (_) {
    removeFromQueue(ws);
    endChat(ws, true);
  }
}

function scheduleOnlineBroadcast() {
  if (onlineBroadcastTimer) return;
  onlineBroadcastTimer = setTimeout(() => {
    onlineBroadcastTimer = null;
    const msg = JSON.stringify({ t: 'online', count: wss.clients.size });
    for (const client of wss.clients) {
      if (client.readyState === WebSocket.OPEN) {
        try {
          client.send(msg, () => {});
        } catch (_) {}
      }
    }
  }, ONLINE_BROADCAST_THROTTLE_MS);
}

function isRecentPartner(a, b) {
  const now = Date.now();
  const aSawB = a.lastPartnerId === b.id && (now - a.lastLeftAt) < ANTI_REPEAT_WINDOW_MS;
  const bSawA = b.lastPartnerId === a.id && (now - b.lastLeftAt) < ANTI_REPEAT_WINDOW_MS;
  return aSawB || bSawA;
}

function pairUsers(a, b) {
  removeFromQueue(a);
  removeFromQueue(b);

  a.partner = b;
  b.partner = a;
  a.sessionMsgCount = 0;
  b.sessionMsgCount = 0;
  stats.matches += 1;

  sendJSON(a, { t: 'matched', reportToken: createReportToken(b.ipHash, a.ipHash) });
  sendJSON(b, { t: 'matched', reportToken: createReportToken(a.ipHash, b.ipHash) });
}

function sendBanNotice(ws, ban) {
  sendJSON(ws, {
    t: 'banned',
    reason: ban.reason,
    remainingSeconds: Math.max(1, Math.ceil((ban.until - Date.now()) / 1000))
  });
}

function tryMatch(ws, allowRecentFallback = false) {
  if (ws.readyState !== WebSocket.OPEN || ws.partner) return;

  const ban = getSocketBan(ws);
  if (ban) {
    removeFromQueue(ws);
    sendBanNotice(ws, ban);
    return;
  }

  let fallbackCandidate = null;

  for (const candidate of waitingQueue) {
    if (candidate === ws) continue;
    if (candidate.readyState !== WebSocket.OPEN || candidate.partner) {
      waitingQueue.delete(candidate);
      continue;
    }

    const candidateBan = getSocketBan(candidate);
    if (candidateBan) {
      removeFromQueue(candidate);
      sendBanNotice(candidate, candidateBan);
      continue;
    }

    if (!isRecentPartner(ws, candidate)) {
      pairUsers(ws, candidate);
      return;
    }

    if (!fallbackCandidate) {
      fallbackCandidate = candidate;
    }
  }

  if (fallbackCandidate && allowRecentFallback) {
    pairUsers(ws, fallbackCandidate);
    return;
  }

  waitingQueue.add(ws);
  sendJSON(ws, { t: 'searching' });

  if (fallbackCandidate && !ws.rematchTimer) {
    ws.rematchTimer = setTimeout(() => {
      ws.rematchTimer = null;
      if (waitingQueue.has(ws) && !ws.partner) {
        tryMatch(ws, true);
      }
    }, ANTI_REPEAT_SOLO_RETRY_MS);
  }
}

function allowMessageBurst(ws) {
  const now = Date.now();
  ws.msgTimestamps = ws.msgTimestamps.filter((ts) => now - ts < 3000);
  if (ws.msgTimestamps.length >= 6) return false;
  ws.msgTimestamps.push(now);
  return true;
}

function allowGameBurst(ws) {
  const now = Date.now();
  ws.gameTimestamps = ws.gameTimestamps.filter((ts) => now - ts < 3000);
  if (ws.gameTimestamps.length >= 16) return false;
  ws.gameTimestamps.push(now);
  return true;
}

wss.on('connection', (ws, req) => {
  ws.id = crypto.randomUUID();
  ws.ipHash = hashIp(getClientIp(req));
  ws.deviceHash = '';
  ws.isAlive = true;
  ws.partner = null;
  ws.sessionMsgCount = 0;
  ws.lastPartnerId = null;
  ws.lastPartnerIpHash = null;
  ws.lastPartnerDeviceHash = '';
  ws.lastPartnerReported = false;
  ws.lastLeftAt = 0;
  ws.rematchTimer = null;
  ws.msgTimestamps = [];
  ws.gameTimestamps = [];

  sendJSON(ws, { t: 'welcome', online: wss.clients.size });
  scheduleOnlineBroadcast();

  ws.on('pong', () => {
    ws.isAlive = true;
  });

  ws.on('message', (rawData) => {
    let data;
    try {
      data = JSON.parse(rawData.toString());
    } catch (_) {
      return;
    }

    if (!data || typeof data.t !== 'string') return;

    switch (data.t) {
      case 'hello':
        if (typeof data.deviceId === 'string') {
          ws.deviceHash = hashDevice(data.deviceId);
          const ban = getSocketBan(ws);
          if (ban) {
            removeFromQueue(ws);
            endChat(ws, true);
            sendBanNotice(ws, ban);
          }
        }
        break;

      case 'ping':
        sendJSON(ws, {
          t: 'pong',
          ts: typeof data.ts === 'number' ? data.ts : Date.now()
        });
        break;

      case 'find':
        if (ws.partner) endChat(ws, true);
        removeFromQueue(ws);
        tryMatch(ws, false);
        break;

      case 'cancel':
        removeFromQueue(ws);
        if (ws.partner) endChat(ws, true);
        break;

      case 'leave':
        removeFromQueue(ws);
        endChat(ws, true);
        break;

      case 'report': {
        const reason = typeof data.reason === 'string' ? data.reason : 'other';
        if (ws.partner) {
          recordRamReport(ws.partner.ipHash, ws.partner.deviceHash, ws.ipHash, reason);
          removeFromQueue(ws);
          endChat(ws, true);
          ws.lastPartnerReported = true;
        } else if (
          !ws.lastPartnerReported &&
          ws.lastPartnerIpHash &&
          (Date.now() - ws.lastLeftAt) < REPORT_GRACE_MS
        ) {
          recordRamReport(ws.lastPartnerIpHash, ws.lastPartnerDeviceHash, ws.ipHash, reason);
          ws.lastPartnerReported = true;
        }
        break;
      }

      case 'typing':
        if (ws.partner && ws.partner.readyState === WebSocket.OPEN) {
          sendJSON(ws.partner, { t: 'typing', active: Boolean(data.active) });
        }
        break;

      case 'msg': {
        if (!ws.partner || ws.partner.readyState !== WebSocket.OPEN) return;
        if (typeof data.text !== 'string') return;

        const cleanText = data.text.trim().slice(0, MAX_MESSAGE_LENGTH);
        if (!cleanText) return;

        if (!allowMessageBurst(ws)) {
          const floodRes = recordStrike(ws, 'spam flooding');
          if (!floodRes.banned) {
            sendJSON(ws, {
              t: 'rate_limit',
              message: `Slow down! (Warning ${floodRes.strikes}/${STRIKE_LIMIT})`
            });
          }
          return;
        }

        if (containsBadLink(cleanText)) {
          stats.blockedLinks += 1;
          const linkRes = recordStrike(ws, 'unsafe link');
          if (!linkRes.banned) {
            sendJSON(ws, {
              t: 'violation',
              blocked: true,
              reason: `Unsafe links are blocked. (${linkRes.strikes}/${STRIKE_LIMIT})`
            });
          }
          return;
        }

        if (ws.sessionMsgCount < 3 && containsAnyLinkOrPhone(cleanText)) {
          const earlyRes = recordStrike(ws, 'early spam link');
          if (!earlyRes.banned) {
            sendJSON(ws, {
              t: 'violation',
              blocked: true,
              reason: `Links & phone numbers blocked in first 3 messages. (${earlyRes.strikes}/${STRIKE_LIMIT})`
            });
          }
          return;
        }

        if (containsProfanity(cleanText)) {
          const profRes = recordStrike(ws, 'abusive language');
          if (profRes.banned) return;
          if (profRes.strikes === 2 || profRes.strikes === 3) {
            sendJSON(ws, {
              t: 'violation',
              blocked: false,
              reason: `Warning (${profRes.strikes}/${STRIKE_LIMIT}): Avoid bad words.`
            });
          } else if (profRes.strikes === STRIKE_LIMIT - 1) {
            sendJSON(ws, {
              t: 'violation',
              blocked: false,
              reason: `Final warning (${profRes.strikes}/${STRIKE_LIMIT}): 1 more fault bans your device for 30 min!`
            });
          }
        }

        const safeRelayedText = maskLinksAndPhones(cleanText);
        const outPayload = { t: 'msg', text: safeRelayedText };
        if (typeof data.id === 'string' && data.id.trim()) {
          outPayload.id = data.id.trim().slice(0, 32);
        }
        if (data.replyTo && typeof data.replyTo === 'object' && !Array.isArray(data.replyTo)) {
          const rText = typeof data.replyTo.text === 'string' ? data.replyTo.text.trim().slice(0, 140) : '';
          if (rText) {
            outPayload.replyTo = {
              id: typeof data.replyTo.id === 'string' ? data.replyTo.id.trim().slice(0, 32) : '',
              who: data.replyTo.who === 'me' ? 'stranger' : 'me',
              text: maskLinksAndPhones(rText)
            };
          }
        }

        // RAM-to-RAM relay — zero logging, zero storage
        ws.sessionMsgCount += 1;
        stats.messagesRelayed += 1;
        sendJSON(ws.partner, outPayload);
        break;
      }

      case 'seen': {
        if (!ws.partner || ws.partner.readyState !== WebSocket.OPEN) return;
        if (typeof data.msgId !== 'string' || !data.msgId.trim()) return;
        sendJSON(ws.partner, { t: 'seen', msgId: data.msgId.trim().slice(0, 32) });
        break;
      }

      case 'react': {
        if (!ws.partner || ws.partner.readyState !== WebSocket.OPEN) return;
        if (typeof data.msgId !== 'string' || !data.msgId.trim()) return;
        if (!ALLOWED_REACTIONS.has(data.emoji)) return;
        if (!allowGameBurst(ws)) return;
        stats.reactionsRelayed += 1;
        sendJSON(ws.partner, {
          t: 'react',
          msgId: data.msgId.trim().slice(0, 32),
          emoji: data.emoji
        });
        break;
      }

      case 'game': {
        if (!ws.partner || ws.partner.readyState !== WebSocket.OPEN) return;
        if (!data.payload || typeof data.payload !== 'object' || Array.isArray(data.payload)) return;
        if (!allowGameBurst(ws)) return;

        stats.gamesRelayed += 1;
        sendJSON(ws.partner, { t: 'game', payload: data.payload });
        break;
      }

      default:
        break;
    }
  });

  ws.on('close', () => {
    removeFromQueue(ws);
    endChat(ws, true);
    scheduleOnlineBroadcast();
  });

  ws.on('error', () => {
    removeFromQueue(ws);
    endChat(ws, true);
  });
});

// Sweep dead mobile/dropped sockets
const heartbeat = setInterval(() => {
  for (const ws of wss.clients) {
    if (!ws.isAlive) {
      removeFromQueue(ws);
      endChat(ws, true);
      ws.terminate();
      continue;
    }
    ws.isAlive = false;
    try { ws.ping(); } catch (_) {}
  }
}, HEARTBEAT_INTERVAL_MS);

// Sweep expired RAM reports, strikes & bans every 10 minutes
const moderationSweep = setInterval(() => {
  const now = Date.now();
  for (const [key, ban] of ramBans.entries()) {
    if (now >= ban.until) ramBans.delete(key);
  }
  for (const [key, s] of ramStrikes.entries()) {
    if (now - s.firstAt > STRIKE_WINDOW_MS) ramStrikes.delete(key);
  }
  for (const [targetHash, reporters] of ramReports.entries()) {
    for (const [rHash, ts] of reporters.entries()) {
      if (now - ts > RAM_REPORT_WINDOW_MS) reporters.delete(rHash);
    }
    if (reporters.size === 0) ramReports.delete(targetHash);
  }
}, MODERATION_SWEEP_MS);

wss.on('close', () => {
  clearInterval(heartbeat);
  clearInterval(moderationSweep);
  if (onlineBroadcastTimer) {
    clearTimeout(onlineBroadcastTimer);
    onlineBroadcastTimer = null;
  }
});

let shuttingDown = false;
function gracefulShutdown() {
  if (shuttingDown) return;
  shuttingDown = true;
  clearInterval(heartbeat);
  clearInterval(moderationSweep);
  if (onlineBroadcastTimer) {
    clearTimeout(onlineBroadcastTimer);
    onlineBroadcastTimer = null;
  }
  for (const ws of wss.clients) {
    removeFromQueue(ws);
    endChat(ws, true);
    try { ws.close(1001, 'Server restarting'); } catch (_) {}
  }
  wss.close(() => {
    server.close(() => process.exit(0));
  });
  setTimeout(() => process.exit(0), 1500).unref();
}

process.on('SIGTERM', gracefulShutdown);
process.on('SIGINT', gracefulShutdown);

server.listen(PORT, () => {
  console.log(`[Strange Stranger] WebSocket server listening on port ${PORT}`);
});
