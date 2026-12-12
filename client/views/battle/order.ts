// Turn-order bar entries (agent: client-battle). Pure, no DOM.
// The current round comes from state.queue (queue[0] is the active unit); the next round is predicted
// with the engine's ordering rule for fresh units: effective speed desc, then side 0 first, lower army
// slot, lower uid. Speed-changing effects that expire at the end of this round are ignored here (the bar
// is corrected when the next round actually starts).
import type { BattleState, BattleUnit } from '../../../shared/types';
import { effectiveStats } from '../../../shared/battle/engine';

export interface OrderEntry {
  uid: number;
  /** 0 = current round, 1 = next round. */
  round: 0 | 1;
  /** First entry of the current round (the unit whose turn it is). */
  active: boolean;
  waited: boolean;
}

/** Fresh-unit order of the engine (see shared/battle/engine.ts pendingOrder). */
export function compareInitiative(state: BattleState, a: BattleUnit, b: BattleUnit): number {
  const sa = effectiveStats(state, a).speed;
  const sb = effectiveStats(state, b).speed;
  return sb - sa || a.side - b.side || a.slot - b.slot || a.uid - b.uid;
}

/** Order of the next round: every living unit, fastest first. */
export function nextRoundOrder(state: BattleState): number[] {
  return state.units
    .filter((u) => u.count > 0)
    .sort((a, b) => compareInitiative(state, a, b))
    .map((u) => u.uid);
}

/** Entries for the bar: the rest of this round, then the next round, up to `max` entries. */
export function turnOrder(state: BattleState, max = 24): OrderEntry[] {
  const out: OrderEntry[] = [];
  if (state.status !== 'active') return out;
  const alive = new Map<number, BattleUnit>();
  for (const u of state.units) if (u.count > 0) alive.set(u.uid, u);
  state.queue.forEach((uid, i) => {
    const u = alive.get(uid);
    if (u && out.length < max) out.push({ uid, round: 0, active: i === 0 && uid === state.active, waited: u.waited });
  });
  for (const uid of nextRoundOrder(state)) {
    if (out.length >= max) break;
    out.push({ uid, round: 1, active: false, waited: false });
  }
  return out;
}

/** Stable key of the bar contents (rebuild the DOM only when it changes). */
export function orderSignature(entries: readonly OrderEntry[], counts: (uid: number) => number): string {
  return entries.map((e) => `${e.uid}:${e.round}:${e.active ? 1 : 0}:${e.waited ? 1 : 0}:${counts(e.uid)}`).join(',');
}
