/** Publiczne funkcje ekwipunku dla innych modułów. */
export { addArrows, QUIVER } from './arrows.ts'
export {
  type DrinkResult,
  drinkPotion,
  maxMana,
  poisonItem,
  potionPrice,
  restoreMana,
} from './potions.ts'
export { chanceLabel } from './theft.ts'
export { sellPrice } from './trade.ts'
export { equipItem, fillQuiver, HERO_ARTIFACTS, takeOffItem } from './wear.ts'
