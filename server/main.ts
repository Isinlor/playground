// =============================================================================
// Banners of Aethra — game server entry point (agent: server-core). SPEC 4.
//
// startServer(overrides) loads (or generates) the world, assembles the context, serves the built client
// over HTTP (MIME types, cache headers, gzip, SPA fallback, no path traversal), accepts WebSocket
// connections at WS_PATH, runs the 250 ms tick loop (game, battles, market, leaderboard — each guarded)
// and autosaves every saveIntervalMs when something changed. close() stops everything and saves.
//
// Run directly (`npx tsx server/main.ts`, or the bundle `node dist/server.mjs`) it starts the server
// with the environment configuration, serves dist/client when present and saves on SIGINT/SIGTERM.
// =============================================================================
import fs from 'node:fs';
import http from 'node:http';
import path from 'node:path';
import zlib from 'node:zlib';
import { fileURLToPath } from 'node:url';
import { WebSocketServer } from 'ws';
import { MAX_MESSAGE_BYTES, WS_PATH } from '../shared/protocol';
import { GAME_NAME } from '../shared/constants';
import type { ServerConfig, ServerContext } from './types';
import { loadConfig } from './config';
import { consoleLogger, createContext, type CoreContext, type Logger } from './context';
import { Saver, createWorldState, loadState } from './persistence';

export const TICK_MS = 250;
const HEARTBEAT_MS = 30_000;
/** How long clients get to complete the WebSocket close handshake on shutdown. */
const CLOSE_GRACE_MS = 500;

export interface RunningServer {
  port: number;
  close(): Promise<void>;
  ctx: ServerContext;
}

// ----- Static files -------------------------------------------------------------------------------

const MIME: Record<string, string> = {
  '.html': 'text/html; charset=utf-8',
  '.js': 'text/javascript; charset=utf-8',
  '.mjs': 'text/javascript; charset=utf-8',
  '.css': 'text/css; charset=utf-8',
  '.json': 'application/json; charset=utf-8',
  '.map': 'application/json; charset=utf-8',
  '.svg': 'image/svg+xml',
  '.png': 'image/png',
  '.jpg': 'image/jpeg',
  '.jpeg': 'image/jpeg',
  '.gif': 'image/gif',
  '.webp': 'image/webp',
  '.ico': 'image/x-icon',
  '.woff': 'font/woff',
  '.woff2': 'font/woff2',
  '.ttf': 'font/ttf',
  '.txt': 'text/plain; charset=utf-8',
  '.wasm': 'application/wasm',
  '.webmanifest': 'application/manifest+json',
  '.mp3': 'audio/mpeg',
  '.ogg': 'audio/ogg',
  '.wav': 'audio/wav',
};

const COMPRESSIBLE = /^(text\/|application\/(json|javascript|manifest\+json)|image\/svg\+xml)/;

function securityHeaders(res: http.ServerResponse): void {
  res.setHeader('X-Content-Type-Options', 'nosniff');
  res.setHeader('Referrer-Policy', 'same-origin');
  res.setHeader('X-Frame-Options', 'SAMEORIGIN');
}

function sendText(res: http.ServerResponse, status: number, body: string, type = 'text/plain; charset=utf-8'): void {
  securityHeaders(res);
  res.writeHead(status, { 'Content-Type': type, 'Content-Length': Buffer.byteLength(body), 'Cache-Control': 'no-store' });
  res.end(body);
}

/**
 * Resolves a URL path inside `root`; null when it escapes the root, contains NUL bytes or cannot be
 * decoded. (path.resolve normalizes "..", and the prefix check rejects anything outside the root.)
 */
export function resolveStaticPath(root: string, urlPath: string): string | null {
  let decoded: string;
  try {
    decoded = decodeURIComponent(urlPath);
  } catch {
    return null;
  }
  if (decoded.includes('\0') || decoded.includes('\\')) return null;
  const rootResolved = path.resolve(root);
  const full = path.resolve(rootResolved, `.${path.posix.normalize(`/${decoded}`)}`);
  if (full !== rootResolved && !full.startsWith(rootResolved + path.sep)) return null;
  return full;
}

function statFile(file: string): fs.Stats | null {
  try {
    const st = fs.statSync(file);
    return st.isFile() ? st : null;
  } catch {
    return null;
  }
}

function serveFile(req: http.IncomingMessage, res: http.ServerResponse, file: string, st: fs.Stats, cacheControl: string): void {
  const type = MIME[path.extname(file).toLowerCase()] ?? 'application/octet-stream';
  const etag = `W/"${st.size.toString(16)}-${Math.floor(st.mtimeMs).toString(16)}"`;
  securityHeaders(res);
  res.setHeader('Content-Type', type);
  res.setHeader('Cache-Control', cacheControl);
  res.setHeader('ETag', etag);
  res.setHeader('Last-Modified', st.mtime.toUTCString());
  if (req.headers['if-none-match'] === etag) {
    res.writeHead(304);
    res.end();
    return;
  }
  const acceptsGzip = /\bgzip\b/.test(String(req.headers['accept-encoding'] ?? ''));
  const gzip = acceptsGzip && COMPRESSIBLE.test(type) && st.size > 1024;
  res.setHeader('Vary', 'Accept-Encoding');
  if (req.method === 'HEAD') {
    if (!gzip) res.setHeader('Content-Length', st.size);
    res.writeHead(200);
    res.end();
    return;
  }
  const stream = fs.createReadStream(file);
  stream.on('error', () => {
    if (!res.headersSent) sendText(res, 500, 'Internal Server Error');
    else res.destroy();
  });
  if (gzip) {
    res.setHeader('Content-Encoding', 'gzip');
    res.writeHead(200);
    stream.pipe(zlib.createGzip({ level: 6 })).pipe(res);
  } else {
    res.setHeader('Content-Length', st.size);
    res.writeHead(200);
    stream.pipe(res);
  }
}

function serveStatic(req: http.IncomingMessage, res: http.ServerResponse, staticDir: string, urlPath: string): void {
  const file = resolveStaticPath(staticDir, urlPath);
  if (!file) return sendText(res, 400, 'Bad Request');
  // Hidden files (".env", ".git/...") are never served, even if someone copies them into the build.
  if (path.relative(staticDir, file).split(path.sep).some((part) => part.startsWith('.'))) return sendText(res, 404, 'Not Found');
  const st = statFile(file);
  if (st) {
    const isHtml = file.endsWith('.html');
    const hashedAsset = urlPath.startsWith('/assets/');
    const cache = isHtml ? 'no-cache' : hashedAsset ? 'public, max-age=31536000, immutable' : 'public, max-age=3600';
    return serveFile(req, res, file, st, cache);
  }
  // SPA fallback: unknown routes without a file extension get the app shell.
  if (path.extname(urlPath) === '') {
    const index = path.join(staticDir, 'index.html');
    const ist = statFile(index);
    if (ist) return serveFile(req, res, index, ist, 'no-cache');
  }
  sendText(res, 404, 'Not Found');
}

function healthBody(ctx: CoreContext, startedAt: number): string {
  return JSON.stringify({
    status: 'ok',
    game: GAME_NAME,
    uptimeSec: Math.round((Date.now() - startedAt) / 1000),
    playersOnline: ctx.hub.onlinePlayerIds().length,
    players: Object.keys(ctx.world.players).length,
    connections: ctx.core.hub.connectionCount(),
    day: ctx.world.day,
    battles: Object.keys(ctx.world.battles).length,
  });
}

function createRequestHandler(ctx: CoreContext, startedAt: number): http.RequestListener {
  return (req, res) => {
    try {
      const url = new URL(req.url ?? '/', 'http://localhost');
      if (url.pathname === '/healthz') return sendText(res, 200, healthBody(ctx, startedAt), 'application/json; charset=utf-8');
      if (req.method !== 'GET' && req.method !== 'HEAD') {
        res.setHeader('Allow', 'GET, HEAD');
        return sendText(res, 405, 'Method Not Allowed');
      }
      const staticDir = ctx.config.staticDir;
      if (!staticDir) {
        if (url.pathname === '/') {
          return sendText(res, 200, `${GAME_NAME} server is running.\nThe client is not built here: run "npm run build", or use "npm run dev" and open the Vite URL.\n`);
        }
        return sendText(res, 404, 'Not Found');
      }
      serveStatic(req, res, staticDir, url.pathname);
    } catch (e) {
      ctx.core.log.error('http request failed', e);
      if (!res.headersSent) sendText(res, 500, 'Internal Server Error');
      else res.destroy();
    }
  };
}

// ----- Server lifecycle --------------------------------------------------------------------------------

export interface StartOptions {
  log?: Logger;
}

/** Starts the game server (tests: port 0 and a temporary dataDir). */
export async function startServer(overrides: Partial<ServerConfig> = {}, opts: StartOptions = {}): Promise<RunningServer> {
  const config = loadConfig(overrides);
  const log = opts.log ?? consoleLogger(process.env.VITEST !== undefined);
  const startedAt = Date.now();

  const loaded = await loadState(config.dataDir);
  for (const note of loaded.notes) log.warn(`[persistence] ${note}`);
  const saver = new Saver(config.dataDir);
  let world = loaded.world;
  if (world) {
    saver.markSaved(world, null);
    log.info(`loaded world "${world.map.name}" (${world.map.width}x${world.map.height}, day ${world.day}) from ${config.dataDir}`);
  } else {
    world = createWorldState(config, Date.now());
    log.info(`generated world "${world.map.name}" (${world.map.width}x${world.map.height}, seed ${world.seed})`);
  }
  const ctx = createContext(config, world, loaded.accounts, { log });
  const hub = ctx.core.hub;

  const save = async (force = false): Promise<void> => {
    ctx.core.beforeSave();
    await saver.save(ctx.world, ctx.accounts, force);
  };
  // Persist a freshly generated world right away (and verify the data dir is writable).
  await save(!loaded.world);

  const server = http.createServer(createRequestHandler(ctx, startedAt));
  server.on('clientError', (_err, socket) => {
    if (socket.writable) socket.end('HTTP/1.1 400 Bad Request\r\n\r\n');
    else socket.destroy();
  });
  const wss = new WebSocketServer({ noServer: true, maxPayload: MAX_MESSAGE_BYTES, perMessageDeflate: false });
  server.on('upgrade', (req, socket, head) => {
    try {
      const url = new URL(req.url ?? '/', 'http://localhost');
      if (url.pathname !== WS_PATH) {
        socket.write('HTTP/1.1 404 Not Found\r\nConnection: close\r\n\r\n');
        socket.destroy();
        return;
      }
      wss.handleUpgrade(req, socket, head, (ws) => hub.handleConnection(ws, req));
    } catch (e) {
      log.error('websocket upgrade failed', e);
      socket.destroy();
    }
  });

  await new Promise<void>((resolve, reject) => {
    const onError = (e: Error): void => reject(e);
    server.once('error', onError);
    server.listen(config.port, () => {
      server.off('error', onError);
      resolve();
    });
  });
  server.on('error', (e) => log.error('http server error', e));
  const address = server.address();
  const port = typeof address === 'object' && address ? address.port : config.port;

  const guardedTick = (name: string, fn: () => void): void => {
    try {
      fn();
    } catch (e) {
      log.error(`${name}.tick failed`, e);
    }
  };
  const tickTimer = setInterval(() => {
    const now = ctx.now();
    guardedTick('game', () => ctx.game.tick(now));
    guardedTick('battles', () => ctx.battles.tick(now));
    guardedTick('market', () => ctx.market.tick(now));
    guardedTick('leaderboard', () => ctx.leaderboard.tick(now));
  }, TICK_MS);
  let saving = false;
  const saveTimer = setInterval(() => {
    if (saving) return;
    saving = true;
    save()
      .catch((e: unknown) => log.error('autosave failed', e))
      .finally(() => {
        saving = false;
      });
  }, config.saveIntervalMs);
  const heartbeatTimer = setInterval(() => hub.heartbeat(), HEARTBEAT_MS);

  let closing: Promise<void> | null = null;
  const close = (): Promise<void> => {
    if (closing) return closing;
    closing = (async () => {
      clearInterval(tickTimer);
      clearInterval(saveTimer);
      clearInterval(heartbeatTimer);
      hub.closeAll(1001, 'Server shutting down');
      ctx.core.sync.stop();
      // wss.close() resolves once every client is gone; clients that ignore the close handshake are
      // terminated after a short grace period instead of stalling the shutdown.
      const wssClosed = new Promise<void>((resolve) => wss.close(() => resolve()));
      const grace = setTimeout(() => {
        for (const client of wss.clients) client.terminate();
      }, CLOSE_GRACE_MS);
      await wssClosed;
      clearTimeout(grace);
      await new Promise<void>((resolve) => {
        server.close(() => resolve());
        server.closeAllConnections();
      });
      await saver.idle();
      try {
        await save();
      } catch (e) {
        log.error('final save failed', e);
        throw e;
      }
      log.info('server stopped, world saved');
    })();
    return closing;
  };

  log.info(`${GAME_NAME} listening on http://localhost:${port} (WebSocket ${WS_PATH})${config.staticDir ? `, serving ${config.staticDir}` : ''}`);
  return { port, close, ctx };
}

// ----- Direct execution ------------------------------------------------------------------------------

/** dist/client next to the running file (bundle), else <repo>/dist/client, else null. */
export function detectStaticDir(runningFile: string): string | null {
  const here = path.dirname(runningFile);
  const candidates = [path.join(here, 'client'), path.join(here, '..', 'dist', 'client')];
  for (const dir of candidates) {
    if (fs.existsSync(path.join(dir, 'index.html'))) return path.resolve(dir);
  }
  return null;
}

function isMainModule(): boolean {
  const entry = process.argv[1];
  if (!entry) return false;
  try {
    const self = fs.realpathSync(fileURLToPath(import.meta.url));
    const target = fs.realpathSync(path.resolve(entry));
    return self === target;
  } catch {
    return false;
  }
}

async function runMain(): Promise<void> {
  const log = consoleLogger(false);
  process.on('uncaughtException', (e) => log.error('uncaught exception', e));
  process.on('unhandledRejection', (e) => log.error('unhandled rejection', e));
  const selfFile = fileURLToPath(import.meta.url);
  const envConfig = loadConfig();
  const overrides: Partial<ServerConfig> = {};
  if (!envConfig.staticDir && !envConfig.dev) overrides.staticDir = detectStaticDir(selfFile);
  const running = await startServer(overrides, { log });
  let stopping = false;
  const shutdown = (signal: string): void => {
    if (stopping) {
      log.warn(`${signal} again: exiting immediately`);
      process.exit(1);
    }
    stopping = true;
    log.info(`${signal} received, saving and shutting down...`);
    running.close().then(
      () => process.exit(0),
      (e: unknown) => {
        log.error('shutdown failed', e);
        process.exit(1);
      },
    );
  };
  process.on('SIGINT', () => shutdown('SIGINT'));
  process.on('SIGTERM', () => shutdown('SIGTERM'));
}

if (isMainModule()) {
  runMain().catch((e: unknown) => {
    console.error('failed to start the server', e);
    process.exit(1);
  });
}
