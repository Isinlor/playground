// Server core: HTTP side (SPEC 4): /healthz, static client files (MIME types, cache headers, ETag, gzip,
// HEAD, SPA fallback, no traversal or hidden files), behaviour without a built client, WebSocket path.
import fs from 'node:fs';
import http from 'node:http';
import os from 'node:os';
import path from 'node:path';
import zlib from 'node:zlib';
import WebSocket from 'ws';
import { afterAll, beforeAll, describe, expect, it } from 'vitest';
import { resolveStaticPath } from '../../server/main';
import { TestClient, startTestServer, uniqueName, type TestServer } from './helpers';

interface Reply {
  status: number;
  headers: http.IncomingHttpHeaders;
  body: Buffer;
}

/** Raw HTTP request (no URL normalization, no automatic decompression). */
function request(port: number, method: string, urlPath: string, headers: Record<string, string> = {}): Promise<Reply> {
  return new Promise((resolve, reject) => {
    const req = http.request({ host: '127.0.0.1', port, method, path: urlPath, headers }, (res) => {
      const chunks: Buffer[] = [];
      res.on('data', (c: Buffer) => chunks.push(c));
      res.on('end', () => resolve({ status: res.statusCode ?? 0, headers: res.headers, body: Buffer.concat(chunks) }));
      res.on('error', reject);
    });
    req.on('error', reject);
    req.end();
  });
}

const INDEX = '<!doctype html><title>Banners of Aethra</title><div id="app"></div>';
const APP_JS = `console.log(${JSON.stringify('x'.repeat(4000))});\n`;
const CSS = 'body { margin: 0 }';
const PNG = Buffer.from([0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a, 1, 2, 3, 4]);

describe('with a built client', () => {
  let srv: TestServer;
  let staticDir: string;
  let outside: string;

  beforeAll(async () => {
    staticDir = fs.mkdtempSync(path.join(os.tmpdir(), 'aethra-static-'));
    fs.mkdirSync(path.join(staticDir, 'assets'));
    fs.writeFileSync(path.join(staticDir, 'index.html'), INDEX);
    fs.writeFileSync(path.join(staticDir, 'assets', 'app-1a2b3c.js'), APP_JS);
    fs.writeFileSync(path.join(staticDir, 'style.css'), CSS);
    fs.writeFileSync(path.join(staticDir, 'logo.png'), PNG);
    fs.writeFileSync(path.join(staticDir, 'blob.xyz'), 'raw');
    fs.writeFileSync(path.join(staticDir, '.env'), 'SECRET=1');
    outside = `${staticDir}-outside.txt`;
    fs.writeFileSync(outside, 'outside the root');
    srv = await startTestServer({ staticDir });
  });

  afterAll(async () => {
    await srv.close();
    fs.rmSync(staticDir, { recursive: true, force: true });
    fs.rmSync(outside, { force: true });
  });

  it('/healthz reports status as JSON', async () => {
    const r = await request(srv.port, 'GET', '/healthz');
    expect(r.status).toBe(200);
    expect(r.headers['content-type']).toMatch(/^application\/json/);
    expect(r.headers['cache-control']).toBe('no-store');
    const body = JSON.parse(r.body.toString('utf8')) as Record<string, unknown>;
    expect(body).toMatchObject({ status: 'ok', day: srv.ctx.world.day, players: 0, playersOnline: 0 });
    expect(typeof body.uptimeSec).toBe('number');
  });

  it('serves the app shell with no-cache and security headers', async () => {
    const r = await request(srv.port, 'GET', '/');
    expect(r.status).toBe(200);
    expect(r.body.toString('utf8')).toBe(INDEX);
    expect(r.headers['content-type']).toBe('text/html; charset=utf-8');
    expect(r.headers['cache-control']).toBe('no-cache');
    expect(r.headers['x-content-type-options']).toBe('nosniff');
    expect(r.headers['x-frame-options']).toBe('SAMEORIGIN');
    expect(r.headers.etag).toBeTruthy();
  });

  it('hashed assets are immutable and gzip-compressed for clients that accept it', async () => {
    const plain = await request(srv.port, 'GET', '/assets/app-1a2b3c.js');
    expect(plain.status).toBe(200);
    expect(plain.headers['content-type']).toBe('text/javascript; charset=utf-8');
    expect(plain.headers['cache-control']).toBe('public, max-age=31536000, immutable');
    expect(plain.headers['content-encoding']).toBeUndefined();
    expect(Number(plain.headers['content-length'])).toBe(Buffer.byteLength(APP_JS));
    expect(plain.body.toString('utf8')).toBe(APP_JS);

    const gz = await request(srv.port, 'GET', '/assets/app-1a2b3c.js', { 'Accept-Encoding': 'gzip, deflate, br' });
    expect(gz.headers['content-encoding']).toBe('gzip');
    expect(gz.headers.vary).toBe('Accept-Encoding');
    expect(gz.body.length).toBeLessThan(Buffer.byteLength(APP_JS));
    expect(zlib.gunzipSync(gz.body).toString('utf8')).toBe(APP_JS);
  });

  it('other files: MIME types, one-hour caching, small files uncompressed', async () => {
    const css = await request(srv.port, 'GET', '/style.css', { 'Accept-Encoding': 'gzip' });
    expect(css.headers['content-type']).toBe('text/css; charset=utf-8');
    expect(css.headers['cache-control']).toBe('public, max-age=3600');
    expect(css.headers['content-encoding']).toBeUndefined();
    expect(css.body.toString('utf8')).toBe(CSS);
    const png = await request(srv.port, 'GET', '/logo.png');
    expect(png.headers['content-type']).toBe('image/png');
    expect(png.body.equals(PNG)).toBe(true);
    const blob = await request(srv.port, 'GET', '/blob.xyz');
    expect(blob.headers['content-type']).toBe('application/octet-stream');
  });

  it('answers conditional requests with 304 and HEAD without a body', async () => {
    const first = await request(srv.port, 'GET', '/style.css');
    const etag = String(first.headers.etag);
    const again = await request(srv.port, 'GET', '/style.css', { 'If-None-Match': etag });
    expect(again.status).toBe(304);
    expect(again.body.length).toBe(0);
    const head = await request(srv.port, 'HEAD', '/assets/app-1a2b3c.js');
    expect(head.status).toBe(200);
    expect(Number(head.headers['content-length'])).toBe(Buffer.byteLength(APP_JS));
    expect(head.body.length).toBe(0);
  });

  it('client-side routes fall back to index.html; missing files are 404', async () => {
    const route = await request(srv.port, 'GET', '/battle/42');
    expect(route.status).toBe(200);
    expect(route.body.toString('utf8')).toBe(INDEX);
    expect((await request(srv.port, 'GET', '/missing.png')).status).toBe(404);
    expect((await request(srv.port, 'GET', '/assets/nope.js')).status).toBe(404);
  });

  it('never serves files outside the root or hidden files', async () => {
    const name = path.basename(outside);
    for (const p of [`/../${name}`, `/..%2f${name}`, `/%2e%2e/${name}`, `/assets/..%2f..%2f${name}`]) {
      const r = await request(srv.port, 'GET', p);
      expect(r.body.toString('utf8')).not.toContain('outside the root');
    }
    for (const p of ['/%00index.html', '/..%5c..%5cindex.html', '/%E0%A4%A']) {
      expect((await request(srv.port, 'GET', p)).status).toBe(400);
    }
    const env = await request(srv.port, 'GET', '/.env');
    expect(env.status).toBe(404);
    expect(env.body.toString('utf8')).not.toContain('SECRET');
    expect((await request(srv.port, 'GET', '/assets/%2e%65nv')).body.toString('utf8')).not.toContain('SECRET');
  });

  it('only GET and HEAD are allowed', async () => {
    const r = await request(srv.port, 'POST', '/index.html');
    expect(r.status).toBe(405);
    expect(r.headers.allow).toBe('GET, HEAD');
    expect((await request(srv.port, 'DELETE', '/')).status).toBe(405);
  });

  it('health counts connected players', async () => {
    const c = await TestClient.connect(srv.url);
    try {
      await c.register(uniqueName('ht'));
      const body = JSON.parse((await request(srv.port, 'GET', '/healthz')).body.toString('utf8')) as Record<string, unknown>;
      expect(body).toMatchObject({ players: 1, playersOnline: 1, connections: 1 });
    } finally {
      await c.close();
    }
  });
});

describe('without a built client', () => {
  let srv: TestServer;

  beforeAll(async () => {
    srv = await startTestServer();
  });

  afterAll(async () => {
    await srv.close();
  });

  it('explains how to get the client on / and returns 404 elsewhere', async () => {
    const root = await request(srv.port, 'GET', '/');
    expect(root.status).toBe(200);
    expect(root.body.toString('utf8')).toMatch(/server is running/);
    expect((await request(srv.port, 'GET', '/index.html')).status).toBe(404);
    expect((await request(srv.port, 'GET', '/healthz')).status).toBe(200);
  });

  it('accepts WebSocket upgrades only on the game path', async () => {
    const status = await new Promise<number>((resolve) => {
      const ws = new WebSocket(`ws://127.0.0.1:${srv.port}/not-the-game`);
      ws.on('unexpected-response', (_req, res) => {
        resolve(res.statusCode ?? 0);
        ws.terminate();
      });
      ws.on('error', () => resolve(-1));
    });
    expect(status).toBe(404);
    const c = await TestClient.connect(srv.url);
    await c.act({ t: 'ping', ts: 1 });
    await c.close();
  });

  it('answers malformed HTTP with 400 instead of crashing', async () => {
    const net = await import('node:net');
    const reply = await new Promise<string>((resolve) => {
      const sock = net.connect(srv.port, '127.0.0.1', () => sock.write('THIS IS NOT HTTP\r\n\r\n'));
      let data = '';
      sock.on('data', (d) => (data += d.toString('utf8')));
      sock.on('close', () => resolve(data));
      sock.on('error', () => resolve(data));
    });
    expect(reply).toMatch(/^HTTP\/1\.1 400/);
    expect((await request(srv.port, 'GET', '/healthz')).status).toBe(200);
  });
});

describe('resolveStaticPath', () => {
  const root = path.resolve('/srv/www');

  it('maps URL paths inside the root and rejects everything else', () => {
    expect(resolveStaticPath(root, '/')).toBe(root);
    expect(resolveStaticPath(root, '/a/b.js')).toBe(path.join(root, 'a', 'b.js'));
    expect(resolveStaticPath(root, '/a/../b.js')).toBe(path.join(root, 'b.js'));
    expect(resolveStaticPath(root, '/../../etc/passwd')).toBe(path.join(root, 'etc', 'passwd'));
    expect(resolveStaticPath(root, '/%2e%2e/%2e%2e/etc/passwd')).toBe(path.join(root, 'etc', 'passwd'));
    expect(resolveStaticPath(root, '/a%00b')).toBeNull();
    expect(resolveStaticPath(root, '/..\\..\\x')).toBeNull();
    expect(resolveStaticPath(root, '/%zz')).toBeNull();
  });
});
