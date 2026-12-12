// Server core: persistence (SPEC 4). The world and the accounts survive a restart; unusable files are
// moved aside (never overwritten); damaged saves are repaired on load; writes are atomic.
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { afterEach, describe, expect, it } from 'vitest';
import type { WorldState } from '../../server/types';
import { ARMY_SLOTS } from '../../shared/types';
import { base64ToBitset, bitGet } from '../../shared/grid';
import {
  ACCOUNTS_FILE, Saver, WORLD_FILE, createWorldState, loadState, normalizeAccounts, normalizeWorld, writeFileAtomic,
} from '../../server/persistence';
import { TEST_PASSWORD, TEST_SEED, TestClient, firstHero, startTestServer, uniqueName } from './helpers';

const dirs: string[] = [];

function tempDir(): string {
  const d = fs.mkdtempSync(path.join(os.tmpdir(), 'aethra-persist-'));
  dirs.push(d);
  return d;
}

function readJsonFile(file: string): Record<string, unknown> {
  return JSON.parse(fs.readFileSync(file, 'utf8')) as Record<string, unknown>;
}

afterEach(() => {
  for (const d of dirs.splice(0)) fs.rmSync(d, { recursive: true, force: true });
});

describe('restart', () => {
  it('players, heroes, objects, ids, rng state, exploration and accounts survive a restart', async () => {
    const dataDir = tempDir();
    const name = uniqueName('peA');
    let token = '';
    let playerId = '';
    const srv = await startTestServer({ dataDir });
    try {
      const c = await TestClient.connect(srv.url);
      const auth = await c.register(name, 'dominion');
      token = auth.token;
      playerId = auth.playerId;
      const ctx = srv.ctx;
      ctx.world.players[playerId].resources.gold = 12345;
      firstHero(ctx, playerId).xp = 777;
      ctx.core.explored.reveal(playerId, 0, 0, 2);
      ctx.rng.next();
      ctx.newId('x');
      await c.close();
    } finally {
      await srv.close();
    }

    const files = fs.readdirSync(dataDir).sort();
    expect(files).toEqual([ACCOUNTS_FILE, WORLD_FILE].sort());
    for (const f of files) expect(fs.statSync(path.join(dataDir, f)).mode & 0o777).toBe(0o600);
    const accountsText = fs.readFileSync(path.join(dataDir, ACCOUNTS_FILE), 'utf8');
    expect(accountsText).not.toContain(token);
    expect(accountsText).not.toContain(TEST_PASSWORD);
    const saved = readJsonFile(path.join(dataDir, WORLD_FILE)) as unknown as WorldState;
    expect(saved.version).toBe(1);

    // Different seed / size: an existing world must be loaded, not regenerated.
    const srv2 = await startTestServer({ dataDir, seed: 99, mapSize: 96 });
    try {
      const w = srv2.ctx.world;
      expect(w.seed).toBe(TEST_SEED);
      expect(w.map.width).toBe(64);
      expect(w.players).toEqual(saved.players);
      expect(w.heroes).toEqual(saved.heroes);
      expect(w.objects).toEqual(saved.objects);
      expect(w.nextId).toBe(saved.nextId);
      expect(w.day).toBe(saved.day);
      expect(srv2.ctx.rng.state).toBe(saved.rngState);
      expect(w.players[playerId].resources.gold).toBe(12345);
      expect(firstHero(srv2.ctx, playerId).xp).toBe(777);
      expect(bitGet(base64ToBitset(saved.players[playerId].explored, 64 * 64), 0)).toBe(true);
      expect(bitGet(srv2.ctx.core.explored.get(playerId), 0)).toBe(true);

      const byToken = await TestClient.connect(srv2.url);
      expect((await byToken.resume(token)).playerId).toBe(playerId);
      await byToken.close();
      const byPassword = await TestClient.connect(srv2.url);
      const auth = await byPassword.login(name, TEST_PASSWORD);
      expect(auth.playerId).toBe(playerId);
      expect(auth.sync.upserts.length).toBeGreaterThan(0);
      await byPassword.close();
    } finally {
      await srv2.close();
    }
  });

  it('a corrupt world file is moved aside; old accounts get a new realm in the new world', async () => {
    const dataDir = tempDir();
    const name = uniqueName('peB');
    const srv = await startTestServer({ dataDir });
    try {
      const c = await TestClient.connect(srv.url);
      await c.register(name, 'sylvan');
      await c.close();
    } finally {
      await srv.close();
    }
    fs.writeFileSync(path.join(dataDir, WORLD_FILE), '{"version": 1, "map": tru');

    const srv2 = await startTestServer({ dataDir });
    try {
      const moved = fs.readdirSync(dataDir).filter((f) => f.startsWith(`${WORLD_FILE}.corrupt-`));
      expect(moved.length).toBe(1);
      expect(fs.readFileSync(path.join(dataDir, moved[0]), 'utf8')).toBe('{"version": 1, "map": tru');
      // The fresh world was written right away.
      expect(readJsonFile(path.join(dataDir, WORLD_FILE)).players).toEqual({});
      const c = await TestClient.connect(srv2.url);
      const auth = await c.login(name, TEST_PASSWORD);
      expect(srv2.ctx.world.players[auth.playerId]?.name).toBe(name);
      expect(firstHero(srv2.ctx, auth.playerId)).toBeTruthy();
      await c.close();
    } finally {
      await srv2.close();
    }
  });

  it('files with an unknown version are moved aside as well; an unusable accounts file too', async () => {
    const dataDir = tempDir();
    fs.writeFileSync(path.join(dataDir, WORLD_FILE), JSON.stringify({ version: 99, map: {} }));
    fs.writeFileSync(path.join(dataDir, ACCOUNTS_FILE), '[]');
    const loaded = await loadState(dataDir);
    expect(loaded.world).toBeNull();
    expect(loaded.accounts).toEqual({});
    expect(loaded.notes.join('\n')).toMatch(/unsupported world version 99/);
    expect(loaded.notes.join('\n')).toMatch(/accounts file unusable/);
    const files = fs.readdirSync(dataDir);
    expect(files.some((f) => f.startsWith(`${WORLD_FILE}.corrupt-`))).toBe(true);
    expect(files.some((f) => f.startsWith(`${ACCOUNTS_FILE}.corrupt-`))).toBe(true);
    expect(files).not.toContain(WORLD_FILE);
  });

  it('a missing data directory means a new world', async () => {
    const loaded = await loadState(path.join(tempDir(), 'does', 'not', 'exist'));
    expect(loaded).toEqual({ world: null, accounts: {}, notes: [] });
  });
});

describe('normalization', () => {
  function baseWorld(): Record<string, unknown> {
    return JSON.parse(JSON.stringify(createWorldState({ seed: 7, mapSize: 64 }, 1000))) as Record<string, unknown>;
  }

  it('repairs damaged entities instead of failing', () => {
    const raw = baseWorld();
    const player = {
      id: 'p-3', accountId: 'a-1', name: 'Ann', faction: 'dominion', color: 0, allianceId: 'a-404',
      resources: { gold: 1.5, wood: -3, ore: 'x', aether: 7 }, explored: 5, score: 0,
      createdAt: 0, lastSeen: 0, homeTownId: null, stats: null,
    };
    const hero = { id: 'h-60', owner: 'p-3', inBattle: 'b-9', army: 'junk', levelUps: null, backpack: 3, artifacts: [] };
    raw.players = { 'p-3': player };
    raw.heroes = { 'h-60': hero, 'h-61': { ...hero, id: 'h-61', owner: 'p-404' }, 'h-62': null };
    raw.battles = { 'b-70': { id: 'b-70' } };
    raw.battleMeta = { 'b-71': { id: 'b-71' } };
    (raw.objects as Record<string, unknown>)['o-bad'] = 42;
    raw.nextId = 1;
    raw.chat = [{ id: 1, text: 'hi' }, 'junk'];
    const notes: string[] = [];
    const w = normalizeWorld(raw, notes);

    expect(w.nextId).toBeGreaterThan(71);
    expect(Object.keys(w.heroes)).toEqual(['h-60']);
    const h = w.heroes['h-60'];
    expect(h.inBattle).toBeNull();
    expect(h.army.length).toBe(ARMY_SLOTS);
    expect(h.army.every((s) => s === null)).toBe(true);
    expect(h.levelUps).toEqual([]);
    expect(h.backpack).toEqual([]);
    expect(h.artifacts).toEqual({});
    expect(w.objects['o-bad']).toBeUndefined();
    expect(w.battles).toEqual({});
    expect(w.battleMeta).toEqual({});
    expect(w.chat.length).toBe(1);
    const p = w.players['p-3'];
    expect(p.resources).toEqual({ gold: 1, wood: 0, ore: 0, aether: 7, moonstone: 0 });
    expect(p.allianceId).toBeNull();
    expect(p.explored).toBe('');
    expect(p.stats).toEqual({ battlesWon: 0, battlesLost: 0, townsCaptured: 0, monstersSlain: 0 });
    const text = notes.join('\n');
    expect(text).toMatch(/orphan hero h-61/);
    expect(text).toMatch(/malformed hero h-62/);
    expect(text).toMatch(/malformed object o-bad/);
    expect(text).toMatch(/dropped battle b-70/);
  });

  it('rejects data that is not a usable world', () => {
    expect(() => normalizeWorld(null)).toThrow(/not a JSON object/);
    expect(() => normalizeWorld([])).toThrow(/not a JSON object/);
    expect(() => normalizeWorld({ ...baseWorld(), version: 2 })).toThrow(/unsupported world version/);
    expect(() => normalizeWorld({ ...baseWorld(), map: null })).toThrow(/no valid map/);
    const raw = baseWorld();
    (raw.map as { terrain: string }).terrain = 'abc';
    expect(() => normalizeWorld(raw)).toThrow(/wrong size/);
  });

  it('accounts: malformed and duplicate entries are skipped, tokens capped, lost players detached', () => {
    const world = normalizeWorld(baseWorld());
    world.players['p-3'] = { id: 'p-3' } as WorldState['players'][string];
    const notes: string[] = [];
    const acc = normalizeAccounts({
      version: 1,
      accounts: {
        'a-1': { name: 'Alice', salt: 'aa', hash: 'bb', tokens: ['1', '2', '3', '4', '5', '6', '7', 8], playerId: 'p-3', createdAt: 5 },
        'a-2': { name: 'ALICE', salt: 'aa', hash: 'bb', tokens: [], playerId: null },
        'a-3': { name: 'Bob' },
        'a-4': { name: 'Carol', salt: 'aa', hash: 'bb', playerId: 'p-404' },
        'a-5': null,
      },
    }, world, notes);
    expect(Object.keys(acc).sort()).toEqual(['a-1', 'a-4']);
    expect(acc['a-1']).toMatchObject({ id: 'a-1', nameLower: 'alice', tokens: ['3', '4', '5', '6', '7'], playerId: 'p-3', createdAt: 5 });
    expect(acc['a-4'].playerId).toBeNull();
    expect(acc['a-4'].tokens).toEqual([]);
    expect(notes.join('\n')).toMatch(/duplicate account name ALICE/);
    expect(() => normalizeAccounts({ version: 3, accounts: {} }, null)).toThrow(/unsupported accounts version/);
  });
});

describe('writing', () => {
  it('Saver skips unchanged content, chains writes and leaves no temporary files', async () => {
    const dir = tempDir();
    const saver = new Saver(dir);
    const world = createWorldState({ seed: 3, mapSize: 64 }, 1);
    expect(await saver.save(world, {})).toBe(true);
    const mtime = fs.statSync(path.join(dir, WORLD_FILE)).mtimeMs;
    expect(await saver.save(world, {})).toBe(false);
    expect(fs.statSync(path.join(dir, WORLD_FILE)).mtimeMs).toBe(mtime);
    world.day = 3;
    const p1 = saver.save(world, {});
    world.day = 4; // the snapshot is taken synchronously: p1 writes day 3, p2 day 4
    const p2 = saver.save(world, {});
    expect(await Promise.all([p1, p2])).toEqual([true, true]);
    expect(readJsonFile(path.join(dir, WORLD_FILE)).day).toBe(4);
    expect(await saver.save(world, {}, true)).toBe(true);
    await saver.idle();
    expect(fs.readdirSync(dir).sort()).toEqual([ACCOUNTS_FILE, WORLD_FILE].sort());
  });

  it('writeFileAtomic creates directories, replaces content and cleans up after a failure', async () => {
    const dir = tempDir();
    const file = path.join(dir, 'sub', 'x.json');
    await writeFileAtomic(file, '{"a":1}');
    await writeFileAtomic(file, '{"a":2}');
    expect(fs.readFileSync(file, 'utf8')).toBe('{"a":2}');
    // Renaming over a directory fails: the error surfaces and no temporary file is left behind.
    const blocker = path.join(dir, 'blocker');
    fs.mkdirSync(path.join(blocker, 'inner'), { recursive: true });
    await expect(writeFileAtomic(blocker, 'x')).rejects.toThrow();
    expect(fs.readdirSync(dir).sort()).toEqual(['blocker', 'sub']);
    expect(fs.readdirSync(path.join(dir, 'sub'))).toEqual(['x.json']);
  });
});
