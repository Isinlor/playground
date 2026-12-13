// Battle view combat log wording (client/views/battle/text.ts): stacks are named with their side when the
// same creature fights on both sides, and names carry their side so the HUD can colour them.
import { describe, expect, it } from 'vitest';
import type { CreatureId } from '../../shared/types';
import { describeEvent, resultText, type LogPart, type TextContext } from '../../client/views/battle/text';

const units: Record<number, { creature: CreatureId; count: number; side: 0 | 1 }> = {
  1: { creature: 'longbowman', count: 5, side: 0 },
  2: { creature: 'longbowman', count: 7, side: 1 },
  3: { creature: 'militia', count: 1, side: 0 },
  4: { creature: 'brigand', count: 9, side: 1 },
};

function ctx(mySide: 0 | 1 | null, shared: CreatureId[] = ['longbowman']): TextContext {
  return {
    unit: (uid) => units[uid],
    sideName: (side) => (side === 0 ? 'Ravenna' : 'Brigands'),
    heroName: (side) => (side === 0 ? 'Ravenna' : null),
    mySide,
    bothSides: (c) => shared.includes(c),
  };
}

const named = (parts: LogPart[]) => parts.filter((p): p is { text: string; side: 0 | 1 } => typeof p !== 'string');

describe('combat log sides', () => {
  it('names both stacks when the same creature fights on both sides', () => {
    const line = describeEvent({ type: 'shoot', uid: 1, target: 2, damage: 12, kills: 2, lucky: false }, ctx(0))!;
    expect(line.text).toBe('Your 5 Longbowmen shoot the enemy Longbowmen for 12 damage. 2 Longbowmen perish.');
    expect(named(line.parts)).toEqual([{ text: 'Your 5 Longbowmen', side: 0 }, { text: 'the enemy Longbowmen', side: 1 }]);
  });

  it('words the enemy as the subject', () => {
    const line = describeEvent({ type: 'shoot', uid: 2, target: 1, damage: 9, kills: 1, lucky: false }, ctx(0))!;
    expect(line.text).toBe('7 enemy Longbowmen shoot your Longbowmen for 9 damage. 1 Longbowman perishes.');
  });

  it('keeps short names when the creatures differ', () => {
    const line = describeEvent({ type: 'attack', uid: 3, target: 4, damage: 4, kills: 0, lucky: false, retaliation: false }, ctx(0))!;
    expect(line.text).toBe('1 Militia attacks the Brigands for 4 damage.');
    expect(named(line.parts).map((p) => p.side)).toEqual([0, 1]);
  });

  it('uses the hero name for spectators', () => {
    const line = describeEvent({ type: 'wait', uid: 1 }, ctx(null))!;
    expect(line.text).toBe("Ravenna's 5 Longbowmen wait.");
    const other = describeEvent({ type: 'defend', uid: 2 }, ctx(null))!;
    expect(other.text).toBe("The defenders' 7 Longbowmen take a defensive stance.");
  });

  it('counts the acting stack, so several stacks of one creature stay apart', () => {
    expect(describeEvent({ type: 'wait', uid: 4 }, ctx(0))!.text).toBe('9 Brigands wait.');
    expect(describeEvent({ type: 'defend', uid: 3 }, ctx(0))!.text).toBe('1 Militia takes a defensive stance.');
    expect(describeEvent({ type: 'morale', uid: 1, good: true }, ctx(0))!.text).toBe('High morale! Your 5 Longbowmen act again.');
  });

  it('capitalizes a qualified name at the start and after a lucky strike', () => {
    const death = describeEvent({ type: 'death', uid: 2 }, ctx(0))!;
    expect(death.text).toBe('The enemy Longbowmen are wiped out.');
    const lucky = describeEvent({ type: 'attack', uid: 1, target: 2, damage: 30, kills: 3, lucky: true, retaliation: false }, ctx(0))!;
    expect(lucky.text).toBe('Lucky strike! Your 5 Longbowmen attack the enemy Longbowmen for 30 damage. 3 Longbowmen perish.');
  });

  it('tags the caster with its side', () => {
    const line = describeEvent({ type: 'cast', side: 0, spell: 'firebolt', targets: [4], target: null } as never, ctx(0))!;
    expect(line.text).toBe('Ravenna casts Firebolt on the Brigands.');
    expect(named(line.parts)).toEqual([{ text: 'Ravenna', side: 0 }, { text: 'the Brigands', side: 1 }]);
  });
});

describe('result dialog text', () => {
  const all = { titled: true, xpShown: true, raisedShown: true };
  it('drops what the title and the reward rows already say', () => {
    expect(resultText('Victory! Ravenna defeated the Brigands. +120 experience.', all)).toBe('Ravenna defeated the Brigands.');
    expect(resultText('Victory! Ravenna defeated the Brigands. +1,200 experience. 14 Skeletons rose from the fallen. Captured artifacts: Ember Ring.', all))
      .toBe('Ravenna defeated the Brigands. Captured artifacts: Ember Ring.');
    expect(resultText('Defeat! Ravenna was defeated by Ilsa. Ravenna returns home without an army.', all)).toBe('Ravenna was defeated by Ilsa. Ravenna returns home without an army.');
    expect(resultText('Defeat. Ravenna was defeated by the Wolves.', all)).toBe('Ravenna was defeated by the Wolves.');
  });
  it('keeps the text when nothing else shows it', () => {
    expect(resultText('Victory! Ravenna defeated the Brigands. +120 experience.', { titled: false, xpShown: false, raisedShown: false }))
      .toBe('Victory! Ravenna defeated the Brigands. +120 experience.');
    expect(resultText('Ravenna retreated from the Cave Trolls.', all)).toBe('Ravenna retreated from the Cave Trolls.');
  });
});
