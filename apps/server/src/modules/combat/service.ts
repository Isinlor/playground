/**
 * Publiczne API walki dla innych modułów (wędrówki, zadań, portalu, zdarzeń). Opis i przykłady
 * są w rozdziale „Walka” w `docs/ARCHITECTURE.md`.
 */

export { type DuelResult, duel } from './duel.ts'
export { type FightRules, type MonsterSpec, staffDice } from './engine.ts'
export { drinkPotion, healingCost, pricePerHp, resurrect } from './healing.ts'
export { findMonster, type MonsterFilter, monsterSpec, type PickOptions, pickMonsters } from './monsters.ts'
export {
  escapeBeforeFight,
  type FightResult,
  type Outcome,
  type QuickFightOptions,
  quickFight,
} from './quick-fight.ts'
export {
  type FightEnd,
  type FightEndHandler,
  isBusyFighting,
  onFightEnd,
  startTurnFight,
  type TurnFightOptions,
} from './turn-fight.ts'
