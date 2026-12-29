import { existsSync, readFileSync, writeFileSync } from 'node:fs'
import type { ItemState, State } from './state.ts'

/**
 * Postacie, które stanęły przed Strażnikiem w ostatniej pełnej rozgrywce (`pnpm playthrough`), dokładnie takie, jakie
 * były w tej chwili. `pnpm parity rozgrywki` daje każdej z nich stoczyć tę samą walkę w PHP i w nowej grze.
 */
const FILE = new URL('winners.json', import.meta.url)

export interface Winner {
  name: string
  era: number
  /** Czar, którym walczy mag. */
  spell: string | null
  state: Pick<State, 'player' | 'items' | 'potions' | 'spells'>
}
export const readWinners = (): Winner[] =>
  existsSync(FILE) ? (JSON.parse(readFileSync(FILE, 'utf8')) as Winner[]) : []

const ITEM_FIELDS = [
  'name',
  'type',
  'power',
  'minLevel',
  'agilityPenalty',
  'speedBonus',
  'durability',
  'maxDurability',
  'value',
  'repairCost',
  'magic',
  'twoHanded',
  'reinforced',
  'poison',
  'poisonKind',
  'amount',
  'place',
] as const satisfies (keyof ItemState)[]
/** W walce liczy się to, co postać nosi, i strzały w plecaku. */
const matters = ({ type, place }: ItemState) =>
  place === 'equipped' || (type === 'arrows' && place === 'backpack')

/** Zapisuje postać; ta sama w tej samej erze zastępuje swój poprzedni zapis, a pierwsza era zaczyna listę od nowa. */
export function saveWinner({ state, ...winner }: Winner): void {
  const others = readWinners().filter(
    ({ name, era }) => era <= winner.era && !(name === winner.name && era === winner.era),
  )
  const items = state.items
    .filter(matters)
    .map(
      (item) => Object.fromEntries(ITEM_FIELDS.map((field) => [field, item[field]])) as unknown as ItemState,
    )
  const { player, potions, spells } = state
  const list = [...others, { ...winner, state: { player, items, potions, spells } }]
  writeFileSync(FILE, `${JSON.stringify(list, null, 2)}\n`)
}
