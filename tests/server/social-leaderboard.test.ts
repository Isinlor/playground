// Leaderboard (SPEC 2.9): scores from computeScore written to PlayerState.score, ordering (score desc,
// ties by name), ranks, entry fields, top LEADERBOARD_SIZE, dirty marking, the 30 s broadcast schedule,
// sendTo caching, and robustness against corrupt world data.
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest';
import { LEADERBOARD_SIZE } from '../../shared/constants';
import { armyValue } from '../../shared/data/creatures';
import { computeScore } from '../../shared/rules';
import type { DwellingObj, LeaderboardEntry } from '../../shared/types';
import {
  LEADERBOARD_FIRST_RUN_MS, LEADERBOARD_INTERVAL_MS, LEADERBOARD_REFRESH_MS, createLeaderboard,
} from '../../server/leaderboard';
import { army, makeTestBed, type TestBed } from './social-fixtures';

let tb: TestBed;

beforeEach(() => {
  tb = makeTestBed();
});

afterEach(() => {
  vi.restoreAllMocks();
});

const objects = (): Parameters<typeof computeScore>[1] => Object.values(tb.world.objects);
const heroes = (): Parameters<typeof computeScore>[2] => Object.values(tb.world.heroes);

describe('compute', () => {
  it('scores every player with computeScore, stores the score and ranks by score', () => {
    const alice = tb.addPlayer('Alice', { faction: 'sylvan' });
    const bob = tb.addPlayer('Bob');
    const carol = tb.addPlayer('Carol', { online: false, faction: 'covenant' });
    // Alice: 2 towns (one garrisoned), 1 mine, heroes of level 5 and 3 with armies.
    tb.addTown(alice, army({ creature: 'thornling', count: 30 }));
    tb.addTown(alice);
    tb.addMine(alice, 'gold');
    tb.addHero(alice, { level: 5, army: army({ creature: 'briar_archer', count: 12 }) });
    tb.addHero(alice, { level: 3, army: army({ creature: 'thornling', count: 8 }) });
    // Bob: 1 empty town and one empty-handed level-10 hero = 1000 + 150 * 10.
    tb.addTown(bob);
    tb.addHero(bob, { level: 10 });
    // Carol has nothing left. Unowned objects count for nobody.
    tb.addTown(null, army({ creature: 'militia', count: 50 }));
    tb.addMine(null);

    const entries = tb.ctx.leaderboard.compute();

    const aliceScore = computeScore(alice.id, objects(), heroes());
    const armyPart = Math.floor((armyValue(army({ creature: 'thornling', count: 38 })) + armyValue(army({ creature: 'briar_archer', count: 12 }))) / 200);
    expect(aliceScore).toBe(2000 + 250 + 150 * 8 + armyPart);
    expect(aliceScore).toBeGreaterThan(2500);
    const expected: LeaderboardEntry[] = [
      { rank: 1, playerId: alice.id, name: 'Alice', faction: 'sylvan', color: alice.color, allianceTag: null, score: aliceScore, towns: 2, heroes: 2, topHeroLevel: 5 },
      { rank: 2, playerId: bob.id, name: 'Bob', faction: 'dominion', color: bob.color, allianceTag: null, score: 2500, towns: 1, heroes: 1, topHeroLevel: 10 },
      { rank: 3, playerId: carol.id, name: 'Carol', faction: 'covenant', color: carol.color, allianceTag: null, score: 0, towns: 0, heroes: 0, topHeroLevel: 0 },
    ];
    expect(entries).toEqual(expected);
    expect([alice.score, bob.score, carol.score]).toEqual([aliceScore, 2500, 0]);
  });

  it('breaks ties by name (case-insensitive) and ranks from 1 without gaps', () => {
    const names = ['carol', 'Bob', 'alice', 'Dave'];
    for (const n of names) {
      const p = tb.addPlayer(n);
      tb.addTown(p);
    }
    const zed = tb.addPlayer('Zed');
    tb.addTown(zed);
    tb.addTown(zed);
    const entries = tb.ctx.leaderboard.compute();
    expect(entries.map((e) => [e.rank, e.name, e.score])).toEqual([
      [1, 'Zed', 2000], [2, 'alice', 1000], [3, 'Bob', 1000], [4, 'carol', 1000], [5, 'Dave', 1000],
    ]);
  });

  it(`lists only the top ${LEADERBOARD_SIZE} players but scores everyone`, () => {
    const players = Array.from({ length: LEADERBOARD_SIZE + 5 }, (_, i) => {
      const p = tb.addPlayer(`Player${String(i).padStart(2, '0')}`);
      tb.addHero(p, { level: i + 1 });
      return p;
    });
    const entries = tb.ctx.leaderboard.compute();
    expect(entries).toHaveLength(LEADERBOARD_SIZE);
    expect(entries.map((e) => e.rank)).toEqual(Array.from({ length: LEADERBOARD_SIZE }, (_, i) => i + 1));
    expect(entries[0].playerId).toBe(players[players.length - 1].id);
    expect(entries.some((e) => e.playerId === players[0].id)).toBe(false);
    expect(players[0].score).toBe(150); // still written for players off the list
  });

  it('shows the alliance tag of members only', () => {
    const alice = tb.addPlayer('Alice');
    const bob = tb.addPlayer('Bob');
    const carl = tb.addPlayer('Carl');
    tb.addAlliance('Iron Crows', 'IRON', [alice, bob]);
    carl.allianceId = 'al-dangling';
    const tags = Object.fromEntries(tb.ctx.leaderboard.compute().map((e) => [e.name, e.allianceTag]));
    expect(tags).toEqual({ Alice: 'IRON', Bob: 'IRON', Carl: null });
  });

  it('counts only owned towns (not dwellings or mines) and the best hero level', () => {
    const alice = tb.addPlayer('Alice');
    tb.addTown(alice);
    tb.addMine(alice);
    const dwelling: DwellingObj = { id: 'o900', kind: 'dwelling', x: 3, y: 3, creature: 'militia', available: 4, owner: alice.id };
    tb.world.objects[dwelling.id] = dwelling;
    tb.addHero(alice, { level: 7 });
    tb.addHero(alice, { level: 12 });
    tb.addHero(alice, { level: 2 });
    const [entry] = tb.ctx.leaderboard.compute();
    expect([entry.towns, entry.heroes, entry.topHeroLevel]).toEqual([1, 3, 12]);
    expect(entry.score).toBe(1000 + 250 + 150 * 21);
  });

  it('marks the world and the players dirty only when a score changed', () => {
    const alice = tb.addPlayer('Alice');
    const bob = tb.addPlayer('Bob');
    tb.addTown(alice);
    tb.ctx.leaderboard.compute();
    expect(tb.markDirty).toHaveBeenCalledTimes(1);
    expect(tb.markPlayerDirty.mock.calls).toEqual([[alice.id]]);

    tb.reset();
    tb.ctx.leaderboard.compute();
    expect(tb.markDirty).not.toHaveBeenCalled();
    expect(tb.markPlayerDirty).not.toHaveBeenCalled();

    tb.addHero(bob, { level: 4 });
    tb.ctx.leaderboard.compute();
    expect(tb.markDirty).toHaveBeenCalledTimes(1);
    expect(tb.markPlayerDirty.mock.calls).toEqual([[bob.id]]);
    expect(bob.score).toBe(600);
  });

  it('returns copies (callers cannot corrupt the cached list)', () => {
    const alice = tb.addPlayer('Alice');
    tb.addTown(alice);
    const entries = tb.ctx.leaderboard.compute();
    entries[0].score = -1;
    entries.length = 0;
    tb.ctx.leaderboard.sendTo(alice.id);
    expect(tb.hub.last(alice.id, 'leaderboard')?.entries.map((e) => e.score)).toEqual([1000]);
  });
});

describe('tick', () => {
  it(`first runs ${LEADERBOARD_FIRST_RUN_MS} ms after start, then every ${LEADERBOARD_INTERVAL_MS} ms`, () => {
    const alice = tb.addPlayer('Alice');
    const bob = tb.addPlayer('Bob', { online: false });
    tb.addTown(alice);
    const t0 = tb.now();

    tb.ctx.leaderboard.tick(t0);
    tb.ctx.leaderboard.tick(t0 + LEADERBOARD_FIRST_RUN_MS - 1);
    expect(tb.hub.broadcasts).toEqual([]);
    expect(alice.score).toBe(0);

    tb.ctx.leaderboard.tick(t0 + LEADERBOARD_FIRST_RUN_MS);
    expect(tb.hub.broadcastsOf('leaderboard')).toHaveLength(1);
    expect(tb.hub.received(alice.id, 'leaderboard')[0].entries.map((e) => [e.name, e.score])).toEqual([['Alice', 1000], ['Bob', 0]]);
    expect(tb.hub.received(bob.id)).toEqual([]);
    expect(alice.score).toBe(1000);
    expect(tb.markDirty).toHaveBeenCalled();

    // Not due again before a full interval has passed.
    tb.addHero(bob, { level: 9 });
    tb.ctx.leaderboard.tick(t0 + LEADERBOARD_FIRST_RUN_MS + LEADERBOARD_INTERVAL_MS - 1);
    expect(tb.hub.broadcastsOf('leaderboard')).toHaveLength(1);
    expect(bob.score).toBe(0);

    tb.ctx.leaderboard.tick(t0 + LEADERBOARD_FIRST_RUN_MS + LEADERBOARD_INTERVAL_MS);
    expect(tb.hub.broadcastsOf('leaderboard')).toHaveLength(2);
    expect(tb.hub.last(alice.id, 'leaderboard')?.entries.map((e) => [e.rank, e.name, e.score])).toEqual([[1, 'Bob', 1350], [2, 'Alice', 1000]]);
    expect(bob.score).toBe(1350);
  });

  it('skips the broadcast when the list did not change', () => {
    const alice = tb.addPlayer('Alice');
    tb.addTown(alice);
    const t0 = tb.now();
    tb.ctx.leaderboard.tick(t0);
    tb.ctx.leaderboard.tick(t0 + LEADERBOARD_FIRST_RUN_MS);
    tb.ctx.leaderboard.tick(t0 + LEADERBOARD_FIRST_RUN_MS + LEADERBOARD_INTERVAL_MS);
    expect(tb.hub.broadcastsOf('leaderboard')).toHaveLength(1);
    tb.addTown(alice);
    tb.ctx.leaderboard.tick(t0 + LEADERBOARD_FIRST_RUN_MS + 2 * LEADERBOARD_INTERVAL_MS);
    expect(tb.hub.broadcastsOf('leaderboard')).toHaveLength(2);
  });

  it('recovers when the clock jumps backwards instead of pausing until it catches up', () => {
    const alice = tb.addPlayer('Alice');
    tb.addTown(alice);
    const t0 = tb.now();
    tb.ctx.leaderboard.tick(t0);
    tb.ctx.leaderboard.tick(t0 + LEADERBOARD_FIRST_RUN_MS);
    expect(tb.hub.broadcastsOf('leaderboard')).toHaveLength(1);
    tb.addTown(alice);
    tb.ctx.leaderboard.tick(t0 - 3_600_000);
    expect(tb.hub.broadcastsOf('leaderboard')).toHaveLength(2);
    expect(alice.score).toBe(2000);
  });

  it('ignores a non-finite time', () => {
    tb.addPlayer('Alice');
    expect(() => tb.ctx.leaderboard.tick(Number.NaN)).not.toThrow();
    tb.ctx.leaderboard.tick(tb.now());
    tb.ctx.leaderboard.tick(tb.now() + LEADERBOARD_FIRST_RUN_MS);
    expect(tb.hub.broadcastsOf('leaderboard')).toHaveLength(1);
  });
});

describe('sendTo', () => {
  it('sends the current list to one player, computing it on first use', () => {
    const alice = tb.addPlayer('Alice');
    const bob = tb.addPlayer('Bob');
    tb.addTown(bob);
    tb.ctx.leaderboard.sendTo(alice.id);
    expect(tb.hub.received(alice.id)).toEqual([{ t: 'leaderboard', entries: tb.ctx.leaderboard.compute() }]);
    expect(tb.hub.received(bob.id)).toEqual([]);
    expect(tb.hub.broadcasts).toEqual([]);
    expect(bob.score).toBe(1000);
  });

  it(`serves the cached list for ${LEADERBOARD_REFRESH_MS} ms, then refreshes it`, () => {
    const alice = tb.addPlayer('Alice');
    tb.ctx.leaderboard.sendTo(alice.id);
    tb.addTown(alice);
    tb.advance(LEADERBOARD_REFRESH_MS - 1);
    tb.ctx.leaderboard.sendTo(alice.id);
    tb.advance(1);
    tb.ctx.leaderboard.sendTo(alice.id);
    expect(tb.hub.received(alice.id, 'leaderboard').map((m) => m.entries[0].score)).toEqual([0, 0, 1000]);
  });
});

describe('robustness', () => {
  it('keeps the previous score of a player whose data is corrupt and scores everyone else', () => {
    const log = vi.spyOn(console, 'error').mockImplementation(() => {});
    const alice = tb.addPlayer('Alice');
    const bob = tb.addPlayer('Bob');
    tb.addTown(alice);
    tb.addTown(bob);
    tb.ctx.leaderboard.compute();
    expect(alice.score).toBe(1000);

    tb.addTown(bob);
    tb.addHero(alice).army[0] = { creature: 'no_such_creature', count: 3 }; // e.g. a creature removed in an update
    let entries: LeaderboardEntry[] = [];
    expect(() => {
      entries = tb.ctx.leaderboard.compute();
    }).not.toThrow();
    expect(entries.map((e) => [e.name, e.score])).toEqual([['Bob', 2000], ['Alice', 1000]]);
    expect(alice.score).toBe(1000);

    tb.ctx.leaderboard.compute();
    expect(log).toHaveBeenCalledTimes(1); // reported once, not every run
  });

  it('treats a corrupt stored score as 0', () => {
    vi.spyOn(console, 'error').mockImplementation(() => {});
    const alice = tb.addPlayer('Alice');
    alice.score = Number.NaN;
    tb.addHero(alice).army[0] = { creature: 'no_such_creature', count: 1 };
    const [entry] = tb.ctx.leaderboard.compute();
    expect(entry.score).toBe(0);
    expect(alice.score).toBe(0);
  });

  it('contains failures of the hub', () => {
    const log = vi.spyOn(console, 'error').mockImplementation(() => {});
    tb.addPlayer('Alice');
    tb.hub.broadcast = () => {
      throw new Error('socket exploded');
    };
    tb.hub.sendTo = () => {
      throw new Error('socket exploded');
    };
    expect(() => tb.ctx.leaderboard.tick(tb.now())).not.toThrow();
    expect(() => tb.ctx.leaderboard.tick(tb.now() + LEADERBOARD_FIRST_RUN_MS)).not.toThrow();
    expect(() => tb.ctx.leaderboard.sendTo('p1')).not.toThrow();
    expect(log).toHaveBeenCalled();
  });

  it('reads ctx.world lazily', () => {
    const board = createLeaderboard(tb.ctx);
    const alice = tb.addPlayer('Alice');
    tb.addTown(alice);
    expect(board.compute().map((e) => e.score)).toEqual([1000]);
  });
});
