/** Publiczne funkcje ekwipunku dla innych modułów. */
export { addArrows, QUIVER, spareArrows, takeQuiver } from './arrows.ts'
export {
  type DrinkResult,
  drinkPotion,
  poisonItem,
  potionPrice,
} from './potions.ts'
export { sellPrice } from './trade.ts'
export { equipItem, fillQuiver, takeOffItem } from './wear.ts'
