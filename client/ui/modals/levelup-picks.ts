// Level-up picks on their way to the server (owner: agent "ui-modals"). No DOM; unit tests in
// tests/client/levelup-picks.test.ts.
//
// {t:'levelUp', heroId, skill} names no level: the server applies it to the hero's oldest pending level-up.
// A second pick sent while the first is still on its way would answer the next level-up, which the player
// has not seen. So a pick keeps its level's choices disabled until a sync shows the hero at another
// level-up (the server applied it). The choices come back only if no sync has moved the hero on
// PICK_GRACE_MS after
//  - an 'error', which may be the server refusing the pick, or
//  - an 'init', which the server sends after every (re)connect; from then on the old connection can no
//    longer act for the player, and a pick that Net queued while offline goes out right after the resume.
// The server sends the sync for an applied pick within about 100 ms. The grace period only runs while
// connected: a dropped connection may also have lost the sync that answered the pick, and the next 'init'
// starts it again. There is no other time limit: while the connection that carries a pick is open, the
// server's answer is still on its way.
import type { Store } from '../../store';

/** Time after an 'error' or an 'init' at which a pick still unanswered is given up (ms). */
export const PICK_GRACE_MS = 1500;

interface SentPick {
  /** Level of the level-up the pick answers. */
  level: number;
  timer: ReturnType<typeof setTimeout> | null;
}

export class LevelUpPicks {
  private readonly picks = new Map<string, SentPick>();

  /** `onDrop(heroId)` runs after a pick was given up, so the dialog can enable its choices again. */
  constructor(
    private readonly onDrop: (heroId: string) => void,
    private readonly graceMs = PICK_GRACE_MS,
  ) {}

  /** Level of the hero's level-up answered by a pick that is still on its way, or null. */
  pending(heroId: string): number | null {
    return this.picks.get(heroId)?.level ?? null;
  }

  /** A pick answering the hero's level-up `level` was sent. */
  sent(heroId: string, level: number): void {
    this.forget(heroId);
    this.picks.set(heroId, { level, timer: null });
  }

  /**
   * After a sync: forgets the picks whose hero now shows another oldest level-up, or none (the server
   * applied them). `levelOf` returns a hero's oldest pending level-up, or null.
   */
  synced(levelOf: (heroId: string) => number | null): void {
    for (const [id, p] of this.picks) if (levelOf(id) !== p.level) this.forget(id);
  }

  /** After an 'error' or an 'init': (re)starts the grace period of every pick. */
  startGrace(): void {
    for (const [id, p] of this.picks) {
      if (p.timer) clearTimeout(p.timer);
      p.timer = setTimeout(() => {
        if (this.picks.get(id) !== p) return;
        this.picks.delete(id);
        this.onDrop(id);
      }, this.graceMs);
    }
  }

  /** The connection dropped: stops the grace periods (the next 'init' starts them again). */
  disconnected(): void {
    for (const p of this.picks.values()) {
      if (p.timer) clearTimeout(p.timer);
      p.timer = null;
    }
  }

  private forget(heroId: string): void {
    const p = this.picks.get(heroId);
    if (p?.timer) clearTimeout(p.timer);
    this.picks.delete(heroId);
  }
}

/** A tracker that follows the store's 'sync', 'error', 'init' and 'connection' events. */
export function trackLevelUpPicks(
  store: Pick<Store, 'on'>,
  levelOf: (heroId: string) => number | null,
  onDrop: (heroId: string) => void,
  graceMs = PICK_GRACE_MS,
): LevelUpPicks {
  const picks = new LevelUpPicks(onDrop, graceMs);
  store.on('sync', () => picks.synced(levelOf));
  store.on('error', () => picks.startGrace());
  store.on('init', () => picks.startGrace());
  store.on('connection', (up: boolean) => {
    if (!up) picks.disconnected();
  });
  return picks;
}
