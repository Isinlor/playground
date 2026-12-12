// Battle display model (agent: client-battle). Pure, no DOM.
//
// The server sends the battle state AFTER a batch of events. To animate the batch, the view needs the
// state BEFORE it: `rewindUnits` walks the events backwards from the final state (moves restore their
// start hex, kills are added back, revives subtracted, deaths undone, effects toggled), and
// `applyEvent` replays one event forwards while the animation runs. Only what the view shows is
// tracked: position, count, alive, effects, defending/waited flags.
import type { BattleEffect, BattleEvent, BattleState, CreatureId } from '../../../shared/types';

export type EffectId = BattleEffect['id'];

export interface UnitInfo {
  uid: number;
  side: 0 | 1;
  creature: CreatureId;
  c: number;
  r: number;
  count: number;
  startCount: number;
  alive: boolean;
  effects: EffectId[];
  defending: boolean;
  waited: boolean;
}

export type UnitMap = Map<number, UnitInfo>;

/** Display records for every unit of a state (dead units included, with alive=false). */
export function snapshotUnits(state: BattleState): UnitMap {
  const out: UnitMap = new Map();
  for (const u of state.units) {
    out.set(u.uid, {
      uid: u.uid,
      side: u.side,
      creature: u.creature,
      c: u.c,
      r: u.r,
      count: Math.max(0, u.count),
      startCount: u.startCount,
      alive: u.count > 0,
      effects: u.effects.map((e) => e.id),
      defending: u.defending,
      waited: u.waited,
    });
  }
  return out;
}

export function cloneUnits(units: UnitMap): UnitMap {
  const out: UnitMap = new Map();
  for (const [k, u] of units) out.set(k, { ...u, effects: [...u.effects] });
  return out;
}

function addEffect(u: UnitInfo, id: EffectId): void {
  if (!u.effects.includes(id)) u.effects.push(id);
}

function removeEffect(u: UnitInfo, id: EffectId): void {
  const i = u.effects.indexOf(id);
  if (i >= 0) u.effects.splice(i, 1);
}

/** Creatures killed (victim uid -> kills) by one event, if it is a damage event. */
export function killsOf(ev: BattleEvent): { uid: number; kills: number } | null {
  switch (ev.type) {
    case 'attack':
    case 'shoot':
    case 'splash':
      return { uid: ev.target, kills: ev.kills };
    case 'spellDamage':
      return { uid: ev.uid, kills: ev.kills };
    default:
      return null;
  }
}

/** Applies one event to the display model (forward). Unknown uids are ignored. */
export function applyEvent(units: UnitMap, ev: BattleEvent): void {
  const k = killsOf(ev);
  if (k) {
    const u = units.get(k.uid);
    if (u) u.count = Math.max(0, u.count - k.kills);
    return;
  }
  switch (ev.type) {
    case 'move': {
      const u = units.get(ev.uid);
      const end = ev.path[ev.path.length - 1];
      if (u && end) {
        u.c = end.c;
        u.r = end.r;
      }
      break;
    }
    case 'death': {
      const u = units.get(ev.uid);
      if (u) {
        u.alive = false;
        u.count = 0;
        u.effects = [];
        u.defending = false;
      }
      break;
    }
    case 'drain':
    case 'heal': {
      const u = units.get(ev.uid);
      if (u) u.count += ev.revived;
      break;
    }
    case 'effect': {
      const u = units.get(ev.uid);
      if (u) addEffect(u, ev.effect);
      break;
    }
    case 'effectEnd': {
      const u = units.get(ev.uid);
      if (u) removeEffect(u, ev.effect);
      break;
    }
    case 'defend': {
      const u = units.get(ev.uid);
      if (u) u.defending = true;
      break;
    }
    case 'wait': {
      const u = units.get(ev.uid);
      if (u) u.waited = true;
      break;
    }
    case 'turn': {
      // Every activation starts undefended (the engine clears the flag on a fresh turn; waited and morale
      // re-activations cannot be defending).
      const u = units.get(ev.uid);
      if (u) u.defending = false;
      break;
    }
    case 'round':
      for (const u of units.values()) u.waited = false;
      break;
    default:
      break;
  }
}

/**
 * The display model before `events`, reconstructed from the model after them. Exact for positions,
 * counts and alive flags. Effects of units that die inside the batch cannot be recovered (a death clears
 * them without 'effectEnd'); `previous` (the model the view showed before, if any) fills those in.
 */
export function rewindUnits(after: UnitMap, events: readonly BattleEvent[], previous?: UnitMap | null): UnitMap {
  const units = cloneUnits(after);
  const diedHere = new Set<number>();
  // Flags whose value before the batch depends on what happened before it.
  const unknownDefend = new Set<number>();
  const unknownWaited = new Set<number>();
  for (let i = events.length - 1; i >= 0; i--) {
    const ev = events[i];
    const k = killsOf(ev);
    if (k) {
      const u = units.get(k.uid);
      if (u) u.count += k.kills;
      continue;
    }
    switch (ev.type) {
      case 'move': {
        const u = units.get(ev.uid);
        const start = ev.path[0];
        if (u && start) {
          u.c = start.c;
          u.r = start.r;
        }
        break;
      }
      case 'death': {
        const u = units.get(ev.uid);
        if (u) {
          u.alive = true;
          diedHere.add(u.uid);
        }
        break;
      }
      case 'drain':
      case 'heal': {
        const u = units.get(ev.uid);
        if (u) u.count = Math.max(0, u.count - ev.revived);
        break;
      }
      case 'effect': {
        const u = units.get(ev.uid);
        if (u) removeEffect(u, ev.effect);
        break;
      }
      case 'effectEnd': {
        const u = units.get(ev.uid);
        if (u) addEffect(u, ev.effect);
        break;
      }
      case 'defend': {
        const u = units.get(ev.uid);
        if (u) {
          u.defending = false; // a unit only defends during its own turn, which cleared the flag
          unknownDefend.delete(u.uid);
        }
        break;
      }
      case 'turn':
        if (units.has(ev.uid)) unknownDefend.add(ev.uid);
        break;
      case 'wait': {
        const u = units.get(ev.uid);
        if (u) {
          u.waited = false;
          unknownWaited.delete(u.uid);
        }
        break;
      }
      case 'round':
        for (const uid of units.keys()) unknownWaited.add(uid);
        break;
      default:
        break;
    }
  }
  for (const uid of unknownDefend) {
    const u = units.get(uid);
    if (u) u.defending = previous?.get(uid)?.defending ?? false;
  }
  for (const uid of unknownWaited) {
    const u = units.get(uid);
    if (u) u.waited = previous?.get(uid)?.waited ?? false;
  }
  if (previous) {
    for (const uid of diedHere) {
      const u = units.get(uid);
      const p = previous.get(uid);
      if (u && p) {
        u.effects = [...p.effects];
        u.defending = p.defending;
      }
    }
  }
  return units;
}

/** True when two models agree on what is drawn (positions, counts, alive flags). */
export function sameLayout(a: UnitMap, b: UnitMap): boolean {
  if (a.size !== b.size) return false;
  for (const [uid, u] of a) {
    const v = b.get(uid);
    if (!v || v.alive !== u.alive || v.count !== u.count || v.c !== u.c || v.r !== u.r) return false;
  }
  return true;
}
