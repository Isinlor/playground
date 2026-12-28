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
export function refusal(kind: Enchantment, type: ItemType): string | null {
  if (!PREFIXES[type]) return 'Nie możesz umagiczniać tego przedmiotu!'
  if (kind === 'harden' && type === 'arrows') return 'Nie można zwiększyć wytrzymałości strzał!'
  if (kind === 'improve' && type === 'bow') return 'Nie można zwiększyć siły łuków!'
  return null
}
/** Szybkość albo zręczność poprawia się tylko w łukach, zbrojach i nagolennikach. */
export const canEnchant = (type: ItemType): boolean => type === 'bow' || type === 'armor' || type === 'legs'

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
  // Zaklęcie zdejmuje z przedmiotu wzmocnienie.
  const magical = { ...item, name: `${PREFIXES[item.type]} ${item.name}`, magic: true, reinforced: false }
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
  // Zaklęcie pogłębia to, co zastało: rośnie i premia (poniżej zera), i ograniczenie zręczności.
  const penalty = item.agilityPenalty ?? 0
  return penalty < 0
    ? { item: { ...magical, agilityPenalty: penalty - bonus }, changed: 'premię do zręczności' }
    : { item: { ...magical, agilityPenalty: penalty + bonus }, changed: 'ograniczenie zręczności' }
}

const EXP_PER_SPELL_LEVEL = 25
/** Umagicznienie uczy tyle, ile dało przedmiotowi; pozostałe czary według swojego poziomu. */
export const enchantmentExp = (kind: Enchantment, spellLevel: number, bonus: number): number =>
  kind === 'enchant' ? bonus : EXP_PER_SPELL_LEVEL * spellLevel
