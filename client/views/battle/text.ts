// Combat log wording (agent: client-battle). Pure, no DOM.
import type { BattleEvent, CreatureId, SpellId } from '../../../shared/types';
import { getCreature } from '../../../shared/data/creatures';
import { SPELLS } from '../../../shared/data/spells';

export type LogKind = 'round' | 'normal' | 'good' | 'bad' | 'magic' | 'end';

export interface LogLine {
  text: string;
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
}

/** "Militia" / "Dire Wolf" / "Dire Wolves" for a count. */
export function creatureName(id: CreatureId, count: number): string {
  const def = getCreature(id);
  return count === 1 ? def.name : def.plural;
}

/** "15 Militia", "a Dire Wolf". */
export function stackLabel(id: CreatureId, count: number): string {
  return count === 1 ? `1 ${getCreature(id).name}` : `${count} ${getCreature(id).plural}`;
}

function the(id: CreatureId, count: number): string {
  return `the ${creatureName(id, count)}`;
}

function cap(s: string): string {
  return s.charAt(0).toUpperCase() + s.slice(1);
}

function perish(id: CreatureId, kills: number): string {
  if (kills <= 0) return '';
  return kills === 1 ? ` 1 ${getCreature(id).name} perishes.` : ` ${kills} ${getCreature(id).plural} perish.`;
}

function plural(count: number): boolean {
  return count !== 1;
}

export function spellName(id: SpellId | 'curse'): string {
  return id === 'curse' ? 'Curse' : SPELLS[id]?.name ?? id;
}

/** One combat-log line for an event, or null for events that are not logged (turn starts, moves). */
export function describeEvent(ev: BattleEvent, ctx: TextContext): LogLine | null {
  const U = (uid: number) => ctx.unit(uid);
  switch (ev.type) {
    case 'round':
      return { text: `Round ${ev.round}`, kind: 'round', side: null };
    case 'turn':
    case 'move':
      return null;
    case 'attack':
    case 'shoot': {
      const a = U(ev.uid);
      const t = U(ev.target);
      if (!a || !t) return null;
      const verb = ev.type === 'shoot' ? (plural(a.count) ? 'shoot' : 'shoots') : ev.type === 'attack' && ev.retaliation ? (plural(a.count) ? 'strike back at' : 'strikes back at') : plural(a.count) ? 'attack' : 'attacks';
      const luck = ev.lucky ? 'Lucky strike! ' : '';
      const text = `${luck}${cap(stackLabel(a.creature, a.count))} ${verb} ${the(t.creature, t.count)} for ${ev.damage} damage.${perish(t.creature, ev.kills)}`;
      return { text, kind: 'normal', side: a.side };
    }
    case 'splash': {
      const a = U(ev.uid);
      const t = U(ev.target);
      if (!a || !t) return null;
      return { text: `The blast also hits ${the(t.creature, t.count)} for ${ev.damage} damage.${perish(t.creature, ev.kills)}`, kind: 'normal', side: a.side };
    }
    case 'death': {
      const u = U(ev.uid);
      if (!u) return null;
      return { text: `${cap(the(u.creature, 2))} are wiped out.`, kind: u.side === ctx.mySide ? 'bad' : 'good', side: u.side };
    }
    case 'wait': {
      const u = U(ev.uid);
      if (!u) return null;
      return { text: `${cap(the(u.creature, u.count))} ${plural(u.count) ? 'wait' : 'waits'}.`, kind: 'normal', side: u.side };
    }
    case 'defend': {
      const u = U(ev.uid);
      if (!u) return null;
      return { text: `${cap(the(u.creature, u.count))} ${plural(u.count) ? 'take' : 'takes'} a defensive stance.`, kind: 'normal', side: u.side };
    }
    case 'morale': {
      const u = U(ev.uid);
      if (!u) return null;
      return ev.good
        ? { text: `High morale! ${cap(the(u.creature, u.count))} ${plural(u.count) ? 'act' : 'acts'} again.`, kind: 'good', side: u.side }
        : { text: `Low morale: ${the(u.creature, u.count)} ${plural(u.count) ? 'falter' : 'falters'} and lose the turn.`, kind: 'bad', side: u.side };
    }
    case 'regen': {
      const u = U(ev.uid);
      if (!u) return null;
      return { text: `${cap(the(u.creature, u.count))} ${plural(u.count) ? 'regenerate' : 'regenerates'} ${ev.amount} hp.`, kind: 'good', side: u.side };
    }
    case 'drain': {
      const u = U(ev.uid);
      if (!u) return null;
      const rev = ev.revived > 0 ? `, raising ${ev.revived} fallen` : '';
      return { text: `${cap(the(u.creature, u.count))} ${plural(u.count) ? 'drain' : 'drains'} ${ev.amount} life${rev}.`, kind: 'magic', side: u.side };
    }
    case 'cast': {
      const caster = ctx.heroName(ev.side) ?? ctx.sideName(ev.side);
      const first = ev.targets.length === 1 ? U(ev.targets[0]) : undefined;
      const on = first ? ` on ${the(first.creature, first.count)}` : '';
      return { text: `${caster} casts ${spellName(ev.spell)}${on}.`, kind: 'magic', side: ev.side };
    }
    case 'spellDamage': {
      const u = U(ev.uid);
      if (!u) return null;
      return { text: `${cap(the(u.creature, u.count))} ${plural(u.count) ? 'take' : 'takes'} ${ev.damage} damage.${perish(u.creature, ev.kills)}`, kind: 'magic', side: u.side };
    }
    case 'heal': {
      const u = U(ev.uid);
      if (!u) return null;
      const rev = ev.revived > 0 ? ` and ${ev.revived} ${ev.revived === 1 ? 'rises' : 'rise'} again` : '';
      return { text: `${cap(the(u.creature, u.count))} ${plural(u.count) ? 'are' : 'is'} healed for ${ev.amount} hp${rev}.`, kind: 'good', side: u.side };
    }
    case 'effect': {
      const u = U(ev.uid);
      if (!u) return null;
      if (ev.effect === 'curse') return { text: `${cap(the(u.creature, u.count))} ${plural(u.count) ? 'are' : 'is'} cursed for ${ev.rounds} rounds.`, kind: 'bad', side: u.side };
      return { text: `${spellName(ev.effect)} takes hold of ${the(u.creature, u.count)} (${ev.rounds} rounds).`, kind: 'magic', side: u.side };
    }
    case 'effectEnd': {
      const u = U(ev.uid);
      if (!u) return null;
      return { text: `${spellName(ev.effect)} fades from ${the(u.creature, u.count)}.`, kind: 'normal', side: u.side };
    }
    case 'retreat': {
      const who = ctx.heroName(ev.side) ?? ctx.sideName(ev.side);
      return { text: ev.side === ctx.mySide ? `${who} sounds the retreat.` : `${who} flees the field!`, kind: ev.side === ctx.mySide ? 'bad' : 'good', side: ev.side };
    }
    case 'end': {
      if (ctx.mySide === null) return { text: `${cap(ctx.heroName(ev.winner) ?? ctx.sideName(ev.winner))} wins the battle.`, kind: 'end', side: ev.winner };
      return { text: ev.winner === ctx.mySide ? 'Victory! The field is yours.' : 'Defeat. The day is lost.', kind: 'end', side: ev.winner };
    }
    default:
      return null;
  }
}
