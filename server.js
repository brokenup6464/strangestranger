/* ==========================================================
   Strange Stranger — Zero-Persistence Native WebSocket Server
   RAM-Only FIFO Queue • Signed Report Tokens • Game Relay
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
const REPORT_TOKEN_TTL_SEC = 1800; // Matches 30-min SQLite report window
const RAM_REPORT_THRESHOLD = 3;
const RAM_REPORT_WINDOW_MS = 30 * 60 * 1000;
const RAM_BAN_DURATION_MS = 20 * 60 * 1000;

const TRUST_PROXY = process.env.SS_TRUST_PROXY === 'true';

// Optional comma-separated origins, e.g. "https://strangestranger.jinnurain.xyz"
const ALLOWED_ORIGINS = (process.env.ALLOWED_ORIGINS || '')
  .split(',')
  .map((s) => s.trim())
  .filter(Boolean);

const waitingQueue = new Set();
const ramReports = new Map(); // targetIpHash -> Map(reporterIpHash -> timestamp)
const ramBans = new Map();    // ipHash -> { until, reason }
const stats = { matches: 0, messagesRelayed: 0, gamesRelayed: 0, reports: 0 };
let onlineBroadcastTimer = null;

function normalizeIp(ip) {
  return String(ip || '').trim().replace(/^::ffff:/i, '');
}

function isLoopbackIp(ip) {
  const clean = normalizeIp(ip);
  return clean === '127.0.0.1' || clean === '::1';
}

function getClientIp(req) {
  const remote = normalizeIp((req.socket && req.socket.remoteAddress) || '0.0.0.0');
  // Trust forwarded headers only behind a trusted proxy or local Apache/Nginx reverse proxy
  if (TRUST_PROXY || isLoopbackIp(remote)) {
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

function base64url(buf) {
  return Buffer.from(buf).toString('base64').replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/g, '');
}

function createReportToken(targetIpHash, reporterIpHash) {
  const payload = {
    target: targetIpHash,
    reporter: reporterIpHash,
    exp: Math.floor(Date.now() / 1000) + REPORT_TOKEN_TTL_SEC
  };
  const payloadB64 = base64url(JSON.stringify(payload));
  const sig = crypto.createHmac('sha256', MODERATION_SECRET).update(payloadB64).digest();
  return `${payloadB64}.${base64url(sig)}`;
}

function getActiveRamBan(ipHash) {
  const entry = ramBans.get(ipHash);
  if (!entry) return null;
  if (Date.now() >= entry.until) {
    ramBans.delete(ipHash);
    return null;
  }
  return entry;
}

function recordRamReport(targetIpHash, reporterIpHash, reason) {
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
    ramBans.set(targetIpHash, {
      until: now + RAM_BAN_DURATION_MS,
      reason: reason || 'multiple reports'
    });
  }
}

const server = http.createServer((req, res) => {
  const reqPath = (req.url || '/').split('?')[0];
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
  ws.lastPartnerReported = false;
  ws.lastLeftAt = now;

  partner.lastPartnerId = ws.id;
  partner.lastPartnerIpHash = ws.ipHash;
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

  const ban = getActiveRamBan(ws.ipHash);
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

    const candidateBan = getActiveRamBan(candidate.ipHash);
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
  ws.isAlive = true;
  ws.partner = null;
  ws.lastPartnerId = null;
  ws.lastPartnerIpHash = null;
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
          recordRamReport(ws.partner.ipHash, ws.ipHash, reason);
          removeFromQueue(ws);
          endChat(ws, true);
          ws.lastPartnerReported = true;
        } else if (
          !ws.lastPartnerReported &&
          ws.lastPartnerIpHash &&
          (Date.now() - ws.lastLeftAt) < REPORT_GRACE_MS
        ) {
          recordRamReport(ws.lastPartnerIpHash, ws.ipHash, reason);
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
          sendJSON(ws, { t: 'rate_limit', message: 'Slow down a bit!' });
          return;
        }

        // RAM-to-RAM relay — zero logging, zero storage
        stats.messagesRelayed += 1;
        sendJSON(ws.partner, { t: 'msg', text: cleanText });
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

// Sweep expired RAM reports & bans every 10 minutes
const moderationSweep = setInterval(() => {
  const now = Date.now();
  for (const [ipHash, ban] of ramBans.entries()) {
    if (now >= ban.until) ramBans.delete(ipHash);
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
