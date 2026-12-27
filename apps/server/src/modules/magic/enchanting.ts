import type { ItemType } from '@orodlin/shared'
import type { NewItem } from '../../core/inventory.ts'
import { rng } from '../../core/rng.ts'

/** Czary rzemieślnicze maga: utwardzenie, ulepszenie i umagicznienie przedmiotu. */

export type Enchantment = 'harden' | 'improve' | 'enchant'
/** Numery czarów z `content/spells.json`. */
export const ENCHANTMENTS: Record<number, Enchantment> = { 6: 'harden', 7: 'improve', 8: 'enchant' }
export const ENCHANTMENT_EFFECTS: Record<Enchantment, string> = {
  harden: 'Zwiększa wytrzymałość przedmiotu',
  improve: 'Zwiększa siłę przedmiotu',
  enchant: 'Zwiększa premię szybkości lub zręczności przedmiotu',
}

/** Suma umiejętności i rzutu musi przekroczyć tę wartość, by czar się udał. */
const DIFFICULTY = 100
/** Premia nie przekroczy pięciokrotności zwykłej wartości przedmiotu. */
const MAX_BONUS_FACTOR = 5

const PREFIXES: Partial<Record<ItemType, string>> = {
  weapon: 'Magiczny',
  helmet: 'Magiczny',
  bow: 'Magiczny',
  armor: 'Magiczna',
  shield: 'Magiczna',
  legs: 'Magiczne',
  arrows: 'Magiczne',
}
/** Dlaczego tego przedmiotu nie da się zaczarować; null = można próbować. */
export function refusal(kind: Enchantment, item: Pick<NewItem, 'type' | 'minLevel'>): string | null {
  const { type } = item
  if (!PREFIXES[type]) return 'Nie możesz umagiczniać tego przedmiotu!'
  if (kind === 'harden' && type === 'arrows') return 'Nie można zwiększyć wytrzymałości strzał!'
  if (kind === 'improve' && type === 'bow') return 'Nie można zwiększyć siły łuków!'
  if (kind === 'enchant') {
    if (type !== 'bow' && type !== 'armor' && type !== 'legs') return 'Nie możesz umagicznić tego przedmiotu!'
    if (baseValue(kind, item) === 0) return 'Ten przedmiot jest zbyt prosty, by dało się go umagicznić!'
  }
  return null
}

/** Zwykła wartość ulepszanej cechy dla przedmiotu danego rodzaju i poziomu. */
function baseValue(kind: Enchantment, { type, minLevel = 1 }: Pick<NewItem, 'type' | 'minLevel'>): number {
  if (kind === 'harden') return type === 'weapon' || type === 'bow' || type === 'armor' ? 40 : 20
  if (kind === 'improve') return type === 'armor' ? 3 * minLevel : minLevel
  if (type === 'bow') return minLevel
  return Math.floor(minLevel / (type === 'armor' ? 2 : 5))
}

export const succeeds = (magic: number, spellLevel: number, itemLevel: number): boolean =>
  magic - itemLevel - spellLevel + rng.int(1, 100) > DIFFICULTY

export const enchantmentBonus = (
  kind: Enchantment,
  item: Pick<NewItem, 'type' | 'minLevel'>,
  magic: number,
  spellLevel: number,
): number => Math.min(Math.ceil(magic / spellLevel), MAX_BONUS_FACTOR * baseValue(kind, item))

/** Zaczarowany przedmiot oraz nazwa cechy, która się zmieniła. */
export function enchanted(
  kind: Enchantment,
  item: NewItem,
  bonus: number,
): { item: NewItem; changed: string } {
  const name = `${PREFIXES[item.type]} ${item.name.charAt(0).toLowerCase()}${item.name.slice(1)}`
  const magical = { ...item, name, magic: true }
  if (kind === 'harden') {
    const durability = (item.durability ?? 0) + bonus
    const maxDurability = (item.maxDurability ?? 0) + bonus
    return { item: { ...magical, durability, maxDurability }, changed: 'wytrzymałość' }
  }
  if (kind === 'improve') return { item: { ...magical, power: (item.power ?? 0) + bonus }, changed: 'siłę' }
  if (item.type === 'bow') {
    return {
      item: { ...magical, speedBonus: (item.speedBonus ?? 0) + bonus },
      changed: 'premię do szybkości',
    }
  }
  // Mniejsza kara do zręczności; poniżej zera staje się premią.
  return {
    item: { ...magical, agilityPenalty: (item.agilityPenalty ?? 0) - bonus },
    changed: 'premię do zręczności',
  }
}
