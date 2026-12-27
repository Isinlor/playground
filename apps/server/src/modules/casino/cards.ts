import { rng } from '../../core/rng.ts'

/** Zasady oczka. Karta to „wartość_kolor”, tak samo nazywają się jej obrazki. */

const RANKS = {
  two: 2,
  three: 3,
  four: 4,
  five: 5,
  six: 6,
  seven: 7,
  eight: 8,
  nine: 9,
  ten: 10,
  jack: 10,
  queen: 10,
  king: 10,
  ace: 11,
}
const SUITS = ['clubs', 'diamonds', 'hearts', 'spades']
export const DECK: readonly string[] = Object.keys(RANKS).flatMap((rank) =>
  SUITS.map((suit) => `${rank}_${suit}`),
)
export const TWENTY_ONE = 21
const DEALER_STANDS_AT = 17

/** As liczy się za 11 punktów, a za 1, gdy inaczej suma przekroczyłaby 21. */
export function pointsOf(cards: readonly string[]): number {
  const ranks = cards.map((card) => card.split('_')[0] as keyof typeof RANKS)
  let points = ranks.reduce((sum, rank) => sum + RANKS[rank], 0)
  for (const rank of ranks) if (rank === 'ace' && points > TWENTY_ONE) points -= 10
  return points
}

/** Losuje kartę, której nie ma jeszcze na stole. */
export function drawCard(onTable: readonly string[]): string {
  return rng.pick(DECK.filter((card) => !onTable.includes(card)))
}

export interface Table {
  playerCards: string[]
  dealerCards: string[]
}
/** Karta dla gracza; krupier dobiera razem z nim, dopóki nie ma dwóch kart. */
export function dealCard(table: Table): Table {
  const playerCards = [...table.playerCards, drawCard([...table.playerCards, ...table.dealerCards])]
  const dealerCards =
    table.dealerCards.length < 2
      ? [...table.dealerCards, drawCard([...playerCards, ...table.dealerCards])]
      : table.dealerCards
  return { playerCards, dealerCards }
}

/** Oczko gracza wygrywa od razu; przekroczenie 21 lub oczko krupiera od razu przegrywa. */
export function instantOutcome(table: Table): 'twentyOne' | 'lost' | null {
  if (pointsOf(table.playerCards) === TWENTY_ONE) return 'twentyOne'
  if (pointsOf(table.playerCards) > TWENTY_ONE || pointsOf(table.dealerCards) === TWENTY_ONE) return 'lost'
  return null
}

/**
 * Gracz wstał od stołu: krupier dobiera, dopóki ma mniej punktów niż gracz i mniej niż 17.
 * Przy remisie wygrywa ten, kto uzbierał punkty z nie większej liczby kart.
 */
export function playDealer(table: Table): Table & { won: boolean } {
  const target = pointsOf(table.playerCards)
  const dealerCards = [...table.dealerCards]
  while (pointsOf(dealerCards) < DEALER_STANDS_AT && pointsOf(dealerCards) < target) {
    dealerCards.push(drawCard([...table.playerCards, ...dealerCards]))
  }
  const dealer = pointsOf(dealerCards)
  const won =
    dealer > TWENTY_ONE ||
    target > dealer ||
    (target === dealer && dealerCards.length >= table.playerCards.length)
  return { playerCards: table.playerCards, dealerCards, won }
}
