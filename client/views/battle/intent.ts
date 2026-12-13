// Hover intent for the battle view (agent: client-battle). Pure, no DOM.
// Given the battle state, the viewer's side, the hovered hex and the mouse angle inside it, decides what a
// click would do (move / melee from a chosen strike hex / shoot / cast / nothing) and how much damage it
// would deal, using the engine's own helpers so the preview always matches the server's rules.
import type { BattleState, BattleUnit, Hex, SpellId } from '../../../shared/types';
import { RANGED_FAR_DISTANCE } from '../../../shared/constants';
import { SPELLS, spellDuration, spellHealAmount, SPELL_EFFECT_VALUE } from '../../../shared/data/spells';
import { HEX_COUNT, hexDirectionTo, hexDistance, hexIndex, hexNeighbor, sameHex } from '../../../shared/hex';
import {
  STARFALL_RADIUS, activeUnit, canShoot, estimateDamage, getUnit, meleeTargets, movePath, reachableHexes,
  stormChainPlan, unitAt, validTargets,
} from '../../../shared/battle/engine';
import { creatureHp, simulateDamage, spellDamage, strikeDamageRange, unitHas } from '../../../shared/battle/damage';
import { angleDiff, directionAngle, sectorDirection } from './layout';

export interface DamageRange {
  min: number;
  max: number;
  killsMin: number;
  killsMax: number;
}

export interface Retaliation {
  /**
   * Damage range of the strike back: from what the survivors of our strongest hit deal (0 when that hit
   * destroys the stack) up to what the survivors of our weakest hit deal.
   */
  min: number;
  max: number;
  killsMin: number;
  killsMax: number;
  /** Our strongest hit would destroy the stack, so it may never strike back. */
  maybe: boolean;
}

export interface SpellHit {
  uid: number;
  damage: number;
  kills: number;
  friendly: boolean;
}

export type Intent =
  | { kind: 'none' }
  | { kind: 'info'; uid: number }
  | { kind: 'move'; to: Hex; path: Hex[]; fly: boolean; dist: number }
  | {
      kind: 'melee'; target: number; from: Hex; /** direction from the strike hex into the target */ dir: number;
      path: Hex[] | null; est: DamageRange; retaliation: Retaliation | null;
    }
  | { kind: 'shoot'; target: number; far: boolean; est: DamageRange }
  | { kind: 'spell'; spell: SpellId; target: Hex; uid: number | null; hits: SpellHit[]; area: Hex[]; text: string }
  | { kind: 'blocked'; reason: string; uid: number | null };

/** What the active unit can do this turn (computed once per adopted state). */
export interface TurnInfo {
  unit: BattleUnit;
  reach: Map<number, number>;
  /** enemy uid -> hexes it can be struck from (first = engine's auto choice) */
  melee: Map<number, Hex[]>;
  shoot: boolean;
  fly: boolean;
}

export function turnInfo(state: BattleState, side: 0 | 1 | null): TurnInfo | null {
  if (side === null || state.status !== 'active') return null;
  const unit = activeUnit(state);
  if (!unit || unit.side !== side) return null;
  const melee = new Map<number, Hex[]>();
  for (const m of meleeTargets(state, unit.uid)) melee.set(m.target, m.from);
  return {
    unit,
    reach: reachableHexes(state, unit.uid),
    melee,
    shoot: canShoot(state, unit.uid),
    fly: unitHas(unit, 'flying'),
  };
}

function range(est: { min: number; max: number; kills: [number, number] }): DamageRange {
  return { min: est.min, max: est.max, killsMin: est.kills[0], killsMax: est.kills[1] };
}

/**
 * Picks the strike hex for a melee attack on `target`: the neighbor on the hovered side when it is a legal
 * strike hex, otherwise the legal strike hex whose direction is angularly closest to the mouse.
 * Returns the hex and the direction from the target toward it.
 */
export function chooseStrikeHex(target: Hex, options: readonly Hex[], mouseAngle: number): { from: Hex; dirFromTarget: number } | null {
  if (options.length === 0) return null;
  const preferred = sectorDirection(Math.cos(mouseAngle), Math.sin(mouseAngle));
  const pn = hexNeighbor(target, preferred);
  const exact = options.find((h) => sameHex(h, pn));
  if (exact) return { from: exact, dirFromTarget: preferred };
  let best: { from: Hex; dirFromTarget: number } | null = null;
  let bestDiff = Infinity;
  for (const h of options) {
    const d = hexDirectionTo(target, h);
    if (d < 0) continue;
    const diff = angleDiff(directionAngle(d), mouseAngle);
    if (diff < bestDiff - 1e-9) {
      bestDiff = diff;
      best = { from: h, dirFromTarget: d };
    }
  }
  return best;
}

/**
 * Possible retaliation after our strike (null if the target cannot strike back, or even our weakest hit
 * destroys it). The range spans our strongest hit (fewest survivors) to our weakest (most survivors).
 */
export function estimateRetaliation(state: BattleState, attacker: BattleUnit, target: BattleUnit, est: DamageRange): Retaliation | null {
  if (target.retaliations <= 0 || unitHas(attacker, 'noRetaliation')) return null;
  const thp = creatureHp(target);
  const weak = simulateDamage(target.count, target.hpTop, thp, est.min);
  if (weak.count <= 0) return null;
  const strong = simulateDamage(target.count, target.hpTop, thp, est.max);
  const hi = strikeDamageRange(state, target, attacker, { ranged: false, retaliation: true, count: weak.count });
  const lo = strong.count > 0 ? strikeDamageRange(state, target, attacker, { ranged: false, retaliation: true, count: strong.count }) : null;
  const hp = creatureHp(attacker);
  return {
    min: lo ? lo.min : 0,
    max: hi.max,
    killsMin: lo ? simulateDamage(attacker.count, attacker.hpTop, hp, lo.min).kills : 0,
    killsMax: simulateDamage(attacker.count, attacker.hpTop, hp, hi.max).kills,
    maybe: !lo,
  };
}

/** Intent of hovering `hex` (mouse at `angle` around its center) while it is the viewer's unit's turn. */
export function actionIntent(state: BattleState, info: TurnInfo, hex: Hex, angle: number): Intent {
  const unit = info.unit;
  const other = unitAt(state, hex);
  if (other) {
    if (other.uid === unit.uid) return { kind: 'info', uid: other.uid };
    if (other.side === unit.side) return { kind: 'info', uid: other.uid };
    if (info.shoot) {
      const far = hexDistance(unit, other) > RANGED_FAR_DISTANCE;
      return { kind: 'shoot', target: other.uid, far, est: range(estimateDamage(state, unit.uid, other.uid, true)) };
    }
    const options = info.melee.get(other.uid);
    if (!options || options.length === 0) return { kind: 'blocked', reason: 'Out of reach', uid: other.uid };
    const pick = chooseStrikeHex(other, options, angle);
    if (!pick) return { kind: 'blocked', reason: 'Out of reach', uid: other.uid };
    const est = range(estimateDamage(state, unit.uid, other.uid, false, pick.from));
    const moving = !sameHex(pick.from, unit);
    return {
      kind: 'melee',
      target: other.uid,
      from: pick.from,
      dir: (pick.dirFromTarget + 3) % 6,
      path: moving ? movePath(state, unit.uid, pick.from) : null,
      est,
      retaliation: estimateRetaliation(state, unit, other, est),
    };
  }
  if (state.obstacles.includes(hexIndex(hex.c, hex.r))) return { kind: 'blocked', reason: 'Impassable', uid: null };
  const dist = info.reach.get(hexIndex(hex.c, hex.r));
  if (dist === undefined) return { kind: 'blocked', reason: 'Too far', uid: null };
  const path = movePath(state, unit.uid, hex);
  if (!path) return { kind: 'blocked', reason: 'Too far', uid: null };
  return { kind: 'move', to: { c: hex.c, r: hex.r }, path, fly: info.fly, dist };
}

/** Intent while hovering units with no action available (not your turn, animating, spectating). */
export function passiveIntent(state: BattleState, hex: Hex): Intent {
  const u = unitAt(state, hex);
  return u ? { kind: 'info', uid: u.uid } : { kind: 'none' };
}

function hitFor(state: BattleState, uid: number, damage: number, side: 0 | 1): SpellHit | null {
  const u = getUnit(state, uid);
  if (!u || u.count <= 0) return null;
  return { uid, damage, kills: simulateDamage(u.count, u.hpTop, creatureHp(u), damage).kills, friendly: u.side === side };
}

/** One-line effect description for a buff/debuff/heal spell on a stack. */
export function spellEffectText(spell: SpellId, power: number): string {
  const rounds = spellDuration(power);
  switch (spell) {
    case 'valor': return `Always deals maximum damage for ${rounds} rounds`;
    case 'ironhide': return `+${SPELL_EFFECT_VALUE.ironhide} defense for ${rounds} rounds`;
    case 'swiftness': return `+${SPELL_EFFECT_VALUE.swiftness} speed for ${rounds} rounds`;
    case 'fury': return `+${SPELL_EFFECT_VALUE.fury} attack for ${rounds} rounds`;
    case 'mire': return `Half speed for ${rounds} rounds`;
    case 'enfeeble': return `-${SPELL_EFFECT_VALUE.enfeeble} attack for ${rounds} rounds`;
    case 'mending': return `Heals ${spellHealAmount(power)} hp and lifts Mire, Enfeeble and curses`;
    default: return SPELLS[spell]?.description ?? '';
  }
}

/** Intent of hovering `hex` while targeting `spell` for `side`. */
export function spellIntent(state: BattleState, side: 0 | 1, spell: SpellId, hex: Hex): Intent {
  const def = SPELLS[spell];
  const hero = state.sides[side].hero;
  if (!def || !hero) return { kind: 'blocked', reason: 'Cannot cast', uid: null };
  const target = unitAt(state, hex);
  if (def.target === 'hex') {
    const damage = spellDamage(hero, spell);
    const area: Hex[] = [];
    for (let i = 0; i < HEX_COUNT; i++) {
      const h = { c: i % 15, r: Math.floor(i / 15) };
      if (hexDistance(h, hex) <= STARFALL_RADIUS) area.push(h);
    }
    const hits: SpellHit[] = [];
    for (const u of state.units) {
      if (u.count > 0 && hexDistance(u, hex) <= STARFALL_RADIUS) {
        const hit = hitFor(state, u.uid, damage, side);
        if (hit) hits.push(hit);
      }
    }
    return { kind: 'spell', spell, target: { c: hex.c, r: hex.r }, uid: target?.uid ?? null, hits, area, text: `${damage} damage to every stack in the area` };
  }
  const valid = validTargets(state, side, spell).some((h) => sameHex(h, hex));
  if (!target || !valid) {
    const reason = def.target === 'enemy' ? 'Choose an enemy stack' : 'Choose one of your stacks';
    return { kind: 'blocked', reason, uid: target?.uid ?? null };
  }
  if (spell === 'storm_chain') {
    const plan = stormChainPlan(state, side, target, spellDamage(hero, spell));
    const hits = plan.map((p) => hitFor(state, p.unit.uid, p.damage, side)).filter((x): x is SpellHit => !!x);
    return { kind: 'spell', spell, target: { c: hex.c, r: hex.r }, uid: target.uid, hits, area: [], text: `Lightning arcs through ${hits.length} stack${hits.length === 1 ? '' : 's'}` };
  }
  if (spell === 'firebolt' || spell === 'frost_lance') {
    const hit = hitFor(state, target.uid, spellDamage(hero, spell), side);
    return { kind: 'spell', spell, target: { c: hex.c, r: hex.r }, uid: target.uid, hits: hit ? [hit] : [], area: [], text: `${spellDamage(hero, spell)} damage` };
  }
  return { kind: 'spell', spell, target: { c: hex.c, r: hex.r }, uid: target.uid, hits: [], area: [], text: spellEffectText(spell, hero.power) };
}
