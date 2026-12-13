// Level-up picks on their way to the server (client/ui/modals/levelup-picks.ts): a pick keeps the dialog's
// choices disabled until the server applied it, or until the server can no longer apply it.
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest';
import type { Hero, LevelUpChoice } from '../../shared/types';
import { Store } from '../../client/store';
import { ownHero, type ModalContext } from '../../client/ui/modals/context';
import { PICK_GRACE_MS, trackLevelUpPicks } from '../../client/ui/modals/levelup-picks';

const ME = 'p1';
const HERO = 'h1';

/** Applies a sync carrying the hero with pending level-ups `first`..5 (none when first > 5). */
function syncHero(store: Store, first: number, heroId = HERO): void {
  const levelUps: LevelUpChoice[] = [];
  for (let level = first; level <= 5; level++) levelUps.push({ level, stat: 'attack', skillOptions: ['leadership', 'wisdom'] });
  const hero = { id: heroId, owner: ME, x: 1, y: 1, skills: [], levelUps } as unknown as Hero;
  store.apply({ t: 'sync', upserts: [{ key: `h:${heroId}`, type: 'hero', data: hero }], removes: [] });
}

/** A connected store holding the hero at level-up 2, and a tracker wired to it as in levelup.ts. */
function setup() {
  const store = new Store();
  store.playerId = ME;
  store.setConnected(true);
  const ctx = { store } as unknown as ModalContext;
  const dropped: string[] = [];
  const picks = trackLevelUpPicks(store, (id) => ownHero(ctx, id)?.levelUps?.[0]?.level ?? null, (id) => dropped.push(id));
  syncHero(store, 2);
  return { store, picks, dropped };
}

describe('level-up picks on their way to the server', () => {
  beforeEach(() => {
    vi.useFakeTimers();
  });
  afterEach(() => {
    vi.useRealTimers();
  });

  it('keeps a pick while the connection is open, however long the answer takes', () => {
    const { picks, dropped } = setup();
    picks.sent(HERO, 2);
    vi.advanceTimersByTime(60_000);
    expect(picks.pending(HERO)).toBe(2);
    expect(dropped).toEqual([]);
  });

  it('forgets a pick once a sync shows the next level-up, not on a sync at the same level', () => {
    const { store, picks, dropped } = setup();
    picks.sent(HERO, 2);
    syncHero(store, 2); // another change to the hero; the pick is not handled yet
    expect(picks.pending(HERO)).toBe(2);
    syncHero(store, 3);
    expect(picks.pending(HERO)).toBeNull();
    picks.sent(HERO, 3);
    syncHero(store, 6); // the last pending level-up was answered
    expect(picks.pending(HERO)).toBeNull();
    expect(dropped).toEqual([]);
  });

  it('keeps a pick made offline until the reconnect has applied it', () => {
    // Net queues the pick; giving it up while offline would let a second pick answer the next level-up
    const { store, picks, dropped } = setup();
    store.setConnected(false);
    picks.sent(HERO, 2);
    vi.advanceTimersByTime(30_000);
    expect(picks.pending(HERO)).toBe(2);
    // reconnect: init and the full sync (state before the queued pick), then the sync of the queued pick
    store.setConnected(true);
    store.emit('init');
    syncHero(store, 2);
    vi.advanceTimersByTime(100);
    expect(picks.pending(HERO)).toBe(2);
    syncHero(store, 3);
    vi.advanceTimersByTime(PICK_GRACE_MS * 2);
    expect(picks.pending(HERO)).toBeNull();
    expect(dropped).toEqual([]);
  });

  it('gives up a pick lost with the connection once the reconnect shows it was not applied', () => {
    const { store, picks, dropped } = setup();
    picks.sent(HERO, 2);
    store.setConnected(false);
    vi.advanceTimersByTime(30_000);
    store.setConnected(true);
    vi.advanceTimersByTime(30_000); // the resume is not answered yet: no 'init', keep waiting
    expect(picks.pending(HERO)).toBe(2);
    store.emit('init');
    syncHero(store, 2);
    vi.advanceTimersByTime(PICK_GRACE_MS - 1);
    expect(picks.pending(HERO)).toBe(2);
    vi.advanceTimersByTime(1);
    expect(picks.pending(HERO)).toBeNull();
    expect(dropped).toEqual([HERO]);
  });

  it('forgets a pick applied before the connection dropped when the reconnect shows the next level-up', () => {
    const { store, picks, dropped } = setup();
    picks.sent(HERO, 2);
    store.apply({ t: 'error', error: 'Unknown hero' }); // grace period running when the connection drops
    store.setConnected(false);
    vi.advanceTimersByTime(30_000);
    expect(picks.pending(HERO)).toBe(2);
    expect(dropped).toEqual([]);
    store.setConnected(true);
    store.emit('init');
    syncHero(store, 3); // the sync that answered the pick was lost with the old connection
    vi.advanceTimersByTime(PICK_GRACE_MS * 2);
    expect(picks.pending(HERO)).toBeNull();
    expect(dropped).toEqual([]);
  });

  it('gives up a pick after an error when no sync moves the hero on', () => {
    const { store, picks, dropped } = setup();
    picks.sent(HERO, 2);
    store.apply({ t: 'error', error: 'That skill was not offered' });
    vi.advanceTimersByTime(PICK_GRACE_MS - 1);
    expect(picks.pending(HERO)).toBe(2);
    vi.advanceTimersByTime(1);
    expect(picks.pending(HERO)).toBeNull();
    expect(dropped).toEqual([HERO]);
  });

  it('keeps a pick when an unrelated error arrives just before its sync', () => {
    const { store, picks, dropped } = setup();
    picks.sent(HERO, 2);
    store.apply({ t: 'error', error: 'That hero is in battle' });
    vi.advanceTimersByTime(100);
    expect(picks.pending(HERO)).toBe(2);
    syncHero(store, 3);
    vi.advanceTimersByTime(PICK_GRACE_MS * 2);
    expect(picks.pending(HERO)).toBeNull();
    expect(dropped).toEqual([]);
  });

  it('tracks each hero on its own', () => {
    const { store, picks, dropped } = setup();
    syncHero(store, 4, 'h2');
    picks.sent(HERO, 2);
    picks.sent('h2', 4);
    syncHero(store, 3);
    expect(picks.pending(HERO)).toBeNull();
    expect(picks.pending('h2')).toBe(4);
    store.apply({ t: 'error', error: 'x' });
    vi.advanceTimersByTime(PICK_GRACE_MS);
    expect(picks.pending('h2')).toBeNull();
    expect(dropped).toEqual(['h2']);
  });
});
