// =============================================================================
// Vision groups and explored bitsets (agent: server-core). SPEC 2.4.
//
// A player's vision group is the player plus every player sharing its allianceId. Explored tiles are
// persisted per player as a base64 bitset (PlayerState.explored); at runtime a Uint8Array per player is
// cached here and written back to the PlayerState before every save (writeBack()).
// =============================================================================
import type { Hero, WorldObject } from '../../shared/types';
import { base64ToBitset, newBitset } from '../../shared/grid';
import { computeVisible, revealDisc, visionSources, type VisionSource } from '../../shared/visibility';
import type { PlayerState, WorldState } from '../types';
import { getOwn } from './util';

/** The player plus all players with the same (non-null) allianceId. */
export function allianceGroup(world: WorldState, playerId: string): Set<string> {
  const group = new Set<string>([playerId]);
  const p = getOwn(world.players, playerId);
  if (p && p.allianceId !== null) {
    for (const q of Object.values(world.players)) if (q.allianceId === p.allianceId) group.add(q.id);
  }
  return group;
}

/** Stable key of a player's vision group (members of one alliance share it). */
export function groupKey(player: PlayerState): string {
  return player.allianceId !== null ? `a:${player.allianceId}` : `p:${player.id}`;
}

/** True when two players are the same or in the same alliance. */
export function areAllied(world: WorldState, a: string | null, b: string | null): boolean {
  if (a === null || b === null) return false;
  if (a === b) return true;
  const pa = getOwn(world.players, a);
  const pb = getOwn(world.players, b);
  return !!pa && !!pb && pa.allianceId !== null && pa.allianceId === pb.allianceId;
}

export function groupSources(group: Set<string>, objects: Iterable<WorldObject>, heroes: Iterable<Hero>): VisionSource[] {
  return visionSources(group, objects, heroes);
}

/** Vision sources of a player's group (player + alliance members). */
export function playerSources(world: WorldState, playerId: string, objects?: WorldObject[], heroes?: Hero[]): VisionSource[] {
  return visionSources(allianceGroup(world, playerId), objects ?? Object.values(world.objects), heroes ?? Object.values(world.heroes));
}

/** True if tile (x,y) lies within any source's vision disc (same rule as computeVisible). */
export function sourcesSee(sources: readonly VisionSource[], x: number, y: number): boolean {
  for (const s of sources) {
    const dx = x - s.x;
    const dy = y - s.y;
    const lim = s.r + 0.5;
    if (s.r >= 0 && dx * dx + dy * dy <= lim * lim) return true;
  }
  return false;
}

/** Currently visible tiles of a group (1 byte per tile). */
export function groupVisible(world: WorldState, group: Set<string>, objects?: WorldObject[], heroes?: Hero[]): Uint8Array {
  const sources = visionSources(group, objects ?? Object.values(world.objects), heroes ?? Object.values(world.heroes));
  return computeVisible(world.map.width, world.map.height, sources);
}

/** Per-player explored bitsets with lazy decoding and write-back to PlayerState.explored. */
export class ExploredStore {
  private readonly cache = new Map<string, Uint8Array>();
  private readonly changed = new Set<string>();

  constructor(private readonly world: WorldState) {}

  private get tiles(): number {
    return this.world.map.width * this.world.map.height;
  }

  /** The explored bitset of a player (created empty when missing or corrupt). */
  get(playerId: string): Uint8Array {
    let bits = this.cache.get(playerId);
    if (bits) return bits;
    const p = getOwn(this.world.players, playerId);
    bits = newBitset(this.tiles);
    if (p && typeof p.explored === 'string' && p.explored.length > 0) {
      try {
        bits = base64ToBitset(p.explored, this.tiles);
      } catch {
        bits = newBitset(this.tiles);
      }
    }
    this.cache.set(playerId, bits);
    return bits;
  }

  /** Reveals a disc for one player; returns the number of newly explored tiles. */
  reveal(playerId: string, x: number, y: number, r: number): number {
    const added = revealDisc(this.get(playerId), this.world.map.width, this.world.map.height, x, y, r);
    if (added.length > 0) this.changed.add(playerId);
    return added.length;
  }

  /** Reveals every source's disc for one player; returns the number of newly explored tiles. */
  revealSources(playerId: string, sources: readonly VisionSource[]): number {
    let n = 0;
    for (const src of sources) n += this.reveal(playerId, src.x, src.y, src.r);
    return n;
  }

  /** Reveals a disc for the player and every alliance member (shared vision). */
  revealForGroup(playerId: string, x: number, y: number, r: number): void {
    for (const id of allianceGroup(this.world, playerId)) this.reveal(id, x, y, r);
  }

  /** Records that a bitset obtained via get() was modified directly. */
  markChanged(playerId: string): void {
    this.changed.add(playerId);
  }

  /** Copies modified bitsets back into PlayerState.explored (call before saving). */
  writeBack(): void {
    for (const id of this.changed) {
      const p = getOwn(this.world.players, id);
      const bits = this.cache.get(id);
      if (p && bits) p.explored = Buffer.from(bits.buffer, bits.byteOffset, bits.byteLength).toString('base64');
    }
    this.changed.clear();
    for (const id of this.cache.keys()) if (!getOwn(this.world.players, id)) this.cache.delete(id);
  }

  /** Base64 form of a player's bitset (current runtime state). */
  toBase64(playerId: string): string {
    const bits = this.get(playerId);
    return Buffer.from(bits.buffer, bits.byteOffset, bits.byteLength).toString('base64');
  }
}
