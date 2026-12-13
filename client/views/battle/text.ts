// Combat log wording (agent: client-battle). Pure, no DOM.
// Every line is also split into parts: creature names carry their side, so the HUD can colour them with
// the side's colour. When the same creature fights on both sides, names also say whose stack it is
// ("your Longbowmen" / "the enemy Longbowmen", or the hero's name when watching someone else's battle).
import type { BattleEvent, CreatureId, SpellId } from '../../../shared/types';
import { getCreature } from '../../../shared/data/creatures';
import { SPELLS } from '../../../shared/data/spells';

export type LogKind = 'round' | 'normal' | 'good' | 'bad' | 'magic' | 'end';

/** A piece of a log line; names of stacks (and heroes) carry the side they belong to. */
export type LogPart = string | { text: string; side: 0 | 1 };

export interface LogLine {
  /** The whole line as plain text. */
  text: string;
  /** The same text split into plain and side-tagged parts. */
  parts: LogPart[];
  kind: LogKind;
  /** Side the line is about (colors its marker), null for neutral lines. */
  side: 0 | 1 | null;
}

/** What the wording needs to know about the battle at the moment of the event. */
export interface TextContext {
  unit(uid: number): { creature: CreatureId; count: number; side: 0 | 1 } | undefined;
  /** Display name of a side ("Ravenna", "the Dire Wolves", ...). */
  sideName(side: 0 | 1): string;
  /** Hero name of a side, if it has one. */
  heroName(side: 0 | 1): string | null;
  /** Side of the viewer (null when spectating). */
  mySide: 0 | 1 | null;
  /** True when this creature fights on both sides of the battle: its names then say whose stack it is. */
  bothSides?(creature: CreatureId): boolean;
}

type UnitRef = { creature: CreatureId; count: number; side: 0 | 1 };

/** "Militia" / "Dire Wolf" / "Dire Wolves" for a count. */
export function creatureName(id: CreatureId, count: number): string {
  const def = getCreature(id);
  return count === 1 ? def.name : def.plural;
}

/** "15 Militia", "1 Dire Wolf". */
export function stackLabel(id: CreatureId, count: number): string {
  return count === 1 ? `1 ${getCreature(id).name}` : `${count} ${getCreature(id).plural}`;
}

function cap(s: string): string {
  return s.charAt(0).toUpperCase() + s.slice(1);
}

function plural(count: number): boolean {
  return count !== 1;
}

export function spellName(id: SpellId | 'curse'): string {
  return id === 'curse' ? 'Curse' : SPELLS[id]?.name ?? id;
}

/** Possessive owner word for spectators: "Ravenna's", or "the attackers'" for a side without a hero. */
function ownerOf(ctx: TextContext, side: 0 | 1): string {
  const hero = ctx.heroName(side);
  if (hero) return `${hero}'s`;
  return side === 0 ? "the attackers'" : "the defenders'";
}

function qualified(ctx: TextContext, u: UnitRef): boolean {
  return !!ctx.bothSides?.(u.creature);
}

/** The acting stack with its count: "15 Militia", "your 5 Longbowmen", "5 enemy Longbowmen". */
function subject(ctx: TextContext, u: UnitRef): string {
  const name = creatureName(u.creature, u.count);
  if (!qualified(ctx, u)) return `${u.count} ${name}`;
  if (ctx.mySide === null) return `${ownerOf(ctx, u.side)} ${u.count} ${name}`;
  return u.side === ctx.mySide ? `your ${u.count} ${name}` : `${u.count} enemy ${name}`;
}

/** A stack named without its count: "the Brigands", "your Longbowmen", "the enemy Longbowmen". */
function object(ctx: TextContext, u: UnitRef, count = u.count): string {
  const name = creatureName(u.creature, count);
  if (!qualified(ctx, u)) return `the ${name}`;
  if (ctx.mySide === null) return `${ownerOf(ctx, u.side)} ${name}`;
  return u.side === ctx.mySide ? `your ${name}` : `the enemy ${name}`;
}

/** Builds a line from plain strings and side-tagged names; every sentence starts with a capital letter. */
function line(kind: LogKind, side: 0 | 1 | null, ...parts: LogPart[]): LogLine {
  const out: LogPart[] = [];
  let text = '';
  for (const p of parts) {
    const raw = typeof p === 'string' ? p : p.text;
    if (!raw) continue;
    const start = text === '' || /[.!?]\s+$/.test(text);
    const t = start ? cap(raw) : raw;
    out.push(typeof p === 'string' ? t : { text: t, side: p.side });
    text += t;
  }
  return { text, parts: out, kind, side };
}

const tag = (text: string, side: 0 | 1): LogPart => ({ text, side });

function perish(id: CreatureId, kills: number): string {
  if (kills <= 0) return '';
  return kills === 1 ? ` 1 ${getCreature(id).name} perishes.` : ` ${kills} ${getCreature(id).plural} perish.`;
}

/** One combat-log line for an event, or null for events that are not logged (turn starts, moves). */
export function describeEvent(ev: BattleEvent, ctx: TextContext): LogLine | null {
  const U = (uid: number) => ctx.unit(uid);
  const S = (u: UnitRef) => tag(subject(ctx, u), u.side);
  const O = (u: UnitRef, count?: number) => tag(object(ctx, u, count), u.side);
  const caster = (side: 0 | 1) => tag(ctx.heroName(side) ?? ctx.sideName(side), side);
  switch (ev.type) {
    case 'round':
      return line('round', null, `Round ${ev.round}`);
    case 'turn':
    case 'move':
      return null;
    case 'attack':
    case 'shoot': {
      const a = U(ev.uid);
      const t = U(ev.target);
      if (!a || !t) return null;
      const many = plural(a.count);
      const verb = ev.type === 'shoot' ? (many ? 'shoot' : 'shoots') : ev.retaliation ? (many ? 'strike back at' : 'strikes back at') : many ? 'attack' : 'attacks';
      const luck = ev.lucky ? 'Lucky strike! ' : '';
      const first: LogPart = luck ? luck : S(a);
      const rest: LogPart[] = luck ? [S(a)] : [];
      return line('normal', a.side, first, ...rest, ` ${verb} `, O(t), ` for ${ev.damage} damage.${perish(t.creature, ev.kills)}`);
    }
    case 'splash': {
      const a = U(ev.uid);
      const t = U(ev.target);
      if (!a || !t) return null;
      return line('normal', a.side, 'The blast also hits ', O(t), ` for ${ev.damage} damage.${perish(t.creature, ev.kills)}`);
    }
    case 'death': {
      const u = U(ev.uid);
      if (!u) return null;
      return line(u.side === ctx.mySide ? 'bad' : 'good', u.side, O(u, 2), ' are wiped out.');
    }
    case 'wait': {
      const u = U(ev.uid);
      if (!u) return null;
      return line('normal', u.side, S(u), plural(u.count) ? ' wait.' : ' waits.');
    }
    case 'defend': {
      const u = U(ev.uid);
      if (!u) return null;
      return line('normal', u.side, S(u), plural(u.count) ? ' take a defensive stance.' : ' takes a defensive stance.');
    }
    case 'morale': {
      const u = U(ev.uid);
      if (!u) return null;
      return ev.good
        ? line('good', u.side, 'High morale! ', S(u), plural(u.count) ? ' act again.' : ' acts again.')
        : line('bad', u.side, 'Low morale: ', S(u), plural(u.count) ? ' falter and lose the turn.' : ' falters and loses the turn.');
    }
    case 'regen': {
      const u = U(ev.uid);
      if (!u) return null;
      return line('good', u.side, O(u), ` ${plural(u.count) ? 'regenerate' : 'regenerates'} ${ev.amount} hp.`);
    }
    case 'drain': {
      const u = U(ev.uid);
      if (!u) return null;
      const rev = ev.revived > 0 ? `, raising ${ev.revived} fallen` : '';
      return line('magic', u.side, O(u), ` ${plural(u.count) ? 'drain' : 'drains'} ${ev.amount} life${rev}.`);
    }
    case 'cast': {
      const first = ev.targets.length === 1 ? U(ev.targets[0]) : undefined;
      return first
        ? line('magic', ev.side, caster(ev.side), ` casts ${spellName(ev.spell)} on `, O(first), '.')
        : line('magic', ev.side, caster(ev.side), ` casts ${spellName(ev.spell)}.`);
    }
    case 'spellDamage': {
      const u = U(ev.uid);
      if (!u) return null;
      return line('magic', u.side, O(u), ` ${plural(u.count) ? 'take' : 'takes'} ${ev.damage} damage.${perish(u.creature, ev.kills)}`);
    }
    case 'heal': {
      const u = U(ev.uid);
      if (!u) return null;
      const rev = ev.revived > 0 ? ` and ${ev.revived} ${ev.revived === 1 ? 'rises' : 'rise'} again` : '';
      return line('good', u.side, O(u), ` ${plural(u.count) ? 'are' : 'is'} healed for ${ev.amount} hp${rev}.`);
    }
    case 'effect': {
      const u = U(ev.uid);
      if (!u) return null;
      if (ev.effect === 'curse') return line('bad', u.side, O(u), ` ${plural(u.count) ? 'are' : 'is'} cursed for ${ev.rounds} rounds.`);
      return line('magic', u.side, `${spellName(ev.effect)} takes hold of `, O(u), ` (${ev.rounds} rounds).`);
    }
    case 'effectEnd': {
      const u = U(ev.uid);
      if (!u) return null;
      return line('normal', u.side, `${spellName(ev.effect)} fades from `, O(u), '.');
    }
    case 'retreat': {
      const mine = ev.side === ctx.mySide;
      return line(mine ? 'bad' : 'good', ev.side, caster(ev.side), mine ? ' sounds the retreat.' : ' flees the field!');
    }
    case 'end': {
      if (ctx.mySide === null) return line('end', ev.winner, caster(ev.winner), ' wins the battle.');
      return line('end', ev.winner, ev.winner === ctx.mySide ? 'Victory! The field is yours.' : 'Defeat. The day is lost.');
    }
    default:
      return null;
  }
}

/**
 * The server's result line without what the result dialog already shows: a leading "Victory!" / "Defeat!"
 * (the dialog title), the "+N experience." and "N Skeletons rose from the fallen." sentences (reward rows).
 */
export function resultText(text: string, opts: { titled: boolean; xpShown: boolean; raisedShown: boolean }): string {
  let t = text.trim();
  if (opts.titled) t = t.replace(/^(Victory|Defeat)[!.]\s+/, '');
  if (opts.xpShown) t = t.replace(/\s*\+[\d,]+ experience\.(?=\s|$)/, '');
  if (opts.raisedShown) t = t.replace(/\s*[\d,]+ [^.!?]+ rose from the fallen\.(?=\s|$)/, '');
  t = t.trim();
  return t ? t.charAt(0).toUpperCase() + t.slice(1) : t;
}
