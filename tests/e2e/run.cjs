#!/usr/bin/env node
/**
 * End-to-end run against the production build with two real browsers.
 *
 *   npm run build && npm run e2e
 *
 * Starts dist/server.mjs on a free port with a temporary data directory, then drives two browser
 * contexts (two players) through: registration, chat between them, moving a hero, building in a
 * town, and a battle against a neutral monster (finished with auto-combat). Screenshots go to
 * screenshots/e2e-*.png. Exits with code 1 on the first failed step or on any page error.
 *
 * Options: --headed (show the browsers), --keep (keep the data directory), --port=N.
 */
'use strict';

const { chromium } = require('playwright');
const { spawn } = require('child_process');
const fs = require('fs');
const net = require('net');
const os = require('os');
const path = require('path');

const ROOT = path.resolve(__dirname, '..', '..');
const SHOTS = path.join(ROOT, 'screenshots');
const args = process.argv.slice(2);
const flag = (name) => args.includes(`--${name}`);
const opt = (name, def) => {
  const a = args.find((x) => x.startsWith(`--${name}=`));
  return a ? a.slice(name.length + 3) : def;
};

const DAY_MS = 20000;
const STEP_TIMEOUT = 30000;

function log(...parts) {
  const t = new Date().toISOString().slice(11, 19);
  console.log(`[${t}]`, ...parts);
}

function freePort() {
  return new Promise((resolve, reject) => {
    const srv = net.createServer();
    srv.unref();
    srv.on('error', reject);
    srv.listen(0, () => {
      const { port } = srv.address();
      srv.close(() => resolve(port));
    });
  });
}

async function waitForHealth(url, ms) {
  const end = Date.now() + ms;
  let lastErr = null;
  while (Date.now() < end) {
    try {
      const res = await fetch(`${url}/healthz`);
      if (res.ok) return res.json();
    } catch (e) {
      lastErr = e;
    }
    await new Promise((r) => setTimeout(r, 200));
  }
  throw new Error(`server did not become healthy: ${lastErr ? lastErr.message : 'timeout'}`);
}

/** Collects console errors and page errors of one page. */
function watchErrors(page, who, errors) {
  page.on('console', (msg) => {
    if (msg.type() === 'error') errors.push(`${who} console: ${msg.text()}`);
  });
  page.on('pageerror', (err) => errors.push(`${who} pageerror: ${err.message}`));
}

async function shot(page, name) {
  fs.mkdirSync(SHOTS, { recursive: true });
  const file = path.join(SHOTS, `e2e-${name}.png`);
  await page.screenshot({ path: file });
  log(`screenshot ${path.relative(ROOT, file)}`);
}

/** Registers a new account through the login screen and waits for the game screen and world state. */
async function register(page, name, faction) {
  await page.click('#tab-register');
  await page.fill('#login-name', name);
  await page.fill('#login-pass', 'secret-pass');
  await page.click(`.faction-card[data-faction="${faction}"]`);
  await page.click('#btn-register');
  await page.waitForFunction(
    () => {
      const g = window.__game;
      const root = document.getElementById('game-root');
      return !!(g && g.store.playerId && g.store.map && root && !root.hidden && g.store.myHeroes().length > 0);
    },
    null,
    { timeout: STEP_TIMEOUT },
  );
}

/** Nearest visible monster to the first own hero, by Chebyshev distance (at most `max` tiles). */
async function nearestMonsters(page, max) {
  return page.evaluate((maxDist) => {
    const { store } = window.__game;
    const hero = store.myHeroes()[0];
    const list = [];
    for (const o of store.objects.values()) {
      if (o.kind !== 'monster') continue;
      const d = Math.max(Math.abs(o.x - hero.x), Math.abs(o.y - hero.y));
      if (d <= maxDist) list.push({ id: o.id, x: o.x, y: o.y, d, count: o.count, creature: o.creature });
    }
    list.sort((a, b) => a.d - b.d || a.count - b.count);
    return { hero: { id: hero.id, x: hero.x, y: hero.y, movement: hero.movement }, list };
  }, max);
}

/** An explored, passable, unoccupied tile at the edge of what the player has seen, far from the hero. */
async function exploreTarget(page) {
  return page.evaluate(() => {
    const { store } = window.__game;
    const map = store.map;
    const hero = store.myHeroes()[0];
    const W = map.width;
    const H = map.height;
    let best = null;
    for (let y = 1; y < H - 1; y++) {
      for (let x = 1; x < W - 1; x++) {
        if (!store.isExplored(x, y)) continue;
        const i = y * W + x;
        if (map.terrain[i] === 7 || map.obstacles[i] !== 0 || store.objectByTile.has(i)) continue;
        let unexploredNear = 0;
        for (let dy = -2; dy <= 2; dy++) for (let dx = -2; dx <= 2; dx++) if (!store.isExplored(x + dx, y + dy)) unexploredNear++;
        if (!unexploredNear) continue;
        const d = Math.hypot(x - hero.x, y - hero.y);
        if (d > 9) continue;
        const score = d + unexploredNear * 0.3;
        if (!best || score > best.score) best = { x, y, score };
      }
    }
    return best;
  });
}

/** Waits until the game day changes. */
async function waitNextDay(page) {
  const day = await page.evaluate(() => window.__game.store.time && window.__game.store.time.day);
  await page.waitForFunction((d) => window.__game.store.time && window.__game.store.time.day !== d, day, { timeout: DAY_MS * 2 });
  await page.waitForTimeout(500);
}

async function main() {
  const serverFile = path.join(ROOT, 'dist', 'server.mjs');
  const clientIndex = path.join(ROOT, 'dist', 'client', 'index.html');
  if (!fs.existsSync(serverFile) || !fs.existsSync(clientIndex)) {
    throw new Error('dist/ is missing: run "npm run build" first');
  }

  const port = Number(opt('port', 0)) || (await freePort());
  const dataDir = fs.mkdtempSync(path.join(os.tmpdir(), 'aethra-e2e-'));
  const url = `http://localhost:${port}`;
  log(`starting server on ${url} (data ${dataDir})`);
  const server = spawn(process.execPath, [serverFile], {
    cwd: ROOT,
    env: { ...process.env, PORT: String(port), DATA_DIR: dataDir, MAP_SIZE: '64', SEED: '4242', DAY_MS: String(DAY_MS) },
    stdio: ['ignore', 'pipe', 'pipe'],
  });
  let serverLog = '';
  server.stdout.on('data', (d) => (serverLog += d));
  server.stderr.on('data', (d) => (serverLog += d));

  const errors = [];
  let browser = null;
  let failed = false;
  try {
    await waitForHealth(url, 20000);
    browser = await chromium.launch({ headless: !flag('headed') });
    const ctxA = await browser.newContext({ viewport: { width: 1440, height: 900 }, deviceScaleFactor: 1 });
    const ctxB = await browser.newContext({ viewport: { width: 1280, height: 720 }, deviceScaleFactor: 1 });
    const a = await ctxA.newPage();
    const b = await ctxB.newPage();
    watchErrors(a, 'A', errors);
    watchErrors(b, 'B', errors);

    // 1. Login screen and registration of two players.
    await a.goto(url);
    await a.waitForSelector('#btn-register', { state: 'attached', timeout: STEP_TIMEOUT });
    await shot(a, '01-login');
    await register(a, 'Alder', 'dominion');
    log('player A registered');
    await b.goto(url);
    await b.waitForSelector('#btn-register', { state: 'attached', timeout: STEP_TIMEOUT });
    await register(b, 'Briony', 'sylvan');
    log('player B registered');
    await a.waitForTimeout(1500);
    await shot(a, '02-adventure-A');
    await shot(b, '03-adventure-B');

    // 2. Both players see each other online.
    await a.waitForFunction(
      () => [...window.__game.store.players.values()].some((p) => p.name === 'Briony' && p.online),
      null,
      { timeout: STEP_TIMEOUT },
    );
    log('A sees B online');

    // 3. Global chat from A arrives at B.
    const text = `Greetings from Alder ${Date.now() % 10000}`;
    await a.fill('#chat-input', text);
    await a.press('#chat-input', 'Enter');
    await b.waitForFunction((t) => window.__game.store.chat.some((m) => m.text === t), text, { timeout: STEP_TIMEOUT });
    await b.waitForFunction((t) => document.body.innerText.includes(t), text, { timeout: STEP_TIMEOUT });
    log('chat delivered A -> B');

    // 4. Build something in A's town.
    const townId = await a.evaluate(() => window.__game.store.myTowns()[0].id);
    await a.evaluate((id) => window.__game.bridge.openTown(id), townId);
    await a.waitForSelector('.town-build-btn[data-building]', { timeout: STEP_TIMEOUT });
    await shot(a, '04-town');
    const before = await a.evaluate((id) => window.__game.store.objects.get(id).buildings.length, townId);
    const candidates = await a.$$eval('.town-build-btn[data-state="ready"]', (els) => els.map((e) => e.dataset.building));
    if (!candidates.length) throw new Error('no buildable building offered in the town screen');
    const pick = candidates.includes('market') ? 'market' : candidates.includes('tavern') ? 'tavern' : candidates[0];
    await a.click(`.town-build-btn[data-building="${pick}"]`);
    await a.waitForSelector('#confirm-ok', { state: 'visible', timeout: STEP_TIMEOUT });
    await a.click('#confirm-ok');
    await a.waitForFunction(
      ([id, n]) => window.__game.store.objects.get(id).buildings.length > n,
      [townId, before],
      { timeout: STEP_TIMEOUT },
    );
    log(`built ${pick}`);
    await shot(a, '05-town-built');
    await a.evaluate(() => window.__game.bridge.closeModals());

    // 5. Explore until a monster is in sight, walk into it and fight it with auto-combat.
    let found = await nearestMonsters(a, 64);
    for (let trip = 0; trip < 8 && !found.list.length; trip++) {
      const target = await exploreTarget(a);
      if (!target) throw new Error('no explored tile to walk to');
      log(`no monster in sight; exploring towards ${target.x},${target.y}`);
      await a.evaluate(([hid, x, y]) => window.__game.net.send({ t: 'move', heroId: hid, x, y }), [found.hero.id, target.x, target.y]);
      await a.waitForTimeout(3500);
      found = await nearestMonsters(a, 64);
      if (!found.list.length && found.hero.movement < 200) {
        log('out of movement; waiting for the next day');
        await waitNextDay(a);
        found = await nearestMonsters(a, 64);
      }
    }
    const { hero, list } = found;
    if (!list.length) throw new Error('no monster found after exploring');
    log(`hero ${hero.id} at ${hero.x},${hero.y} (movement ${hero.movement}); nearest monster ${list[0].creature} x${list[0].count} at ${list[0].x},${list[0].y}`);
    let battleStarted = false;
    for (let attempt = 0; attempt < 5 && !battleStarted; attempt++) {
      const target = list[0];
      await a.evaluate(([hid, x, y]) => window.__game.net.send({ t: 'move', heroId: hid, x, y }), [hero.id, target.x, target.y]);
      battleStarted = await a
        .waitForFunction(() => !!window.__game.store.battle, null, { timeout: 8000 })
        .then(() => true)
        .catch(() => false);
      if (!battleStarted) {
        log('no battle yet (out of movement?); waiting for the next day');
        await waitNextDay(a);
      }
    }
    if (!battleStarted) throw new Error('could not start a battle against the nearest monster');
    await a.waitForSelector('#battle-root:not([hidden])', { timeout: STEP_TIMEOUT });
    await a.waitForTimeout(1200);
    await shot(a, '06-battle');
    await a.click('#battle-btn-auto');
    await a.waitForSelector('#battle-result-close', { state: 'visible', timeout: 90000 });
    await a.waitForTimeout(600);
    await shot(a, '07-battle-result');
    const summary = await a.evaluate(() => window.__game.store.lastBattleSummary);
    log(`battle over: ${summary ? summary.text || JSON.stringify(summary).slice(0, 160) : 'no summary'}`);
    await a.click('#battle-result-close');
    await a.waitForSelector('#battle-root', { state: 'hidden', timeout: STEP_TIMEOUT });
    await a.waitForTimeout(800);
    await shot(a, '08-after-battle');

    // 6. B's view is still consistent and B can open the leaderboard.
    await b.evaluate(() => window.__game.bridge.openLeaderboard());
    await b.waitForTimeout(1500);
    await shot(b, '09-leaderboard-B');
    await b.keyboard.press('Escape');
    await b.waitForSelector('#leaderboard-dialog', { state: 'hidden', timeout: STEP_TIMEOUT });

    // 7. The help dialog opens from the game menu and with the ? key.
    await b.click('#btn-menu');
    await b.click('#btn-help');
    await b.waitForSelector('#help-dialog', { state: 'visible', timeout: STEP_TIMEOUT });
    await shot(b, '10-help-B');
    await b.keyboard.press('Escape');
    await b.waitForSelector('#help-dialog', { state: 'hidden', timeout: STEP_TIMEOUT });
    await a.keyboard.press('Shift+Slash');
    await a.waitForSelector('#help-dialog', { state: 'visible', timeout: STEP_TIMEOUT });
    log('help dialog opens from the menu and with ?');

    if (errors.length) throw new Error(`page errors:\n  ${errors.join('\n  ')}`);
    log('E2E PASSED');
  } catch (err) {
    failed = true;
    console.error('E2E FAILED:', err && err.message ? err.message : err);
    if (errors.length) console.error('page errors so far:\n  ' + errors.join('\n  '));
    console.error('--- server log (tail) ---\n' + serverLog.split('\n').slice(-30).join('\n'));
  } finally {
    if (browser) await browser.close().catch(() => {});
    server.kill('SIGTERM');
    await new Promise((r) => setTimeout(r, 500));
    if (!flag('keep')) fs.rmSync(dataDir, { recursive: true, force: true });
  }
  process.exit(failed ? 1 : 0);
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
