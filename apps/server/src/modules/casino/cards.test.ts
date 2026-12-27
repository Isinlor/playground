import { expect, test } from 'vitest'
import { forceRolls, pendingRolls, withRngScope } from '../../core/rng.ts'
import { DECK, dealCard, drawCard, instantOutcome, playDealer, pointsOf, type Table } from './cards.ts'

/** Ustala kolejne karty: numery rzutów liczą się wśród kart, których nie ma jeszcze na stole. */
function withCards<T>(onTable: string[], cards: string[], play: () => T): T {
  const taken = [...onTable]
  const rolls = cards.map((card) => {
    const index = DECK.filter((candidate) => !taken.includes(candidate)).indexOf(card)
    taken.push(card)
    return index
  })
  forceRolls('test', rolls)
  const result = withRngScope('test', play)
  expect(pendingRolls('test')).toEqual([])
  return result
}
const stand = (table: Table, ...dealt: string[]) =>
  withCards([...table.playerCards, ...table.dealerCards], dealt, () => playDealer(table))

test('talia ma 52 różne karty, a dobrana karta nigdy się nie powtarza', () => {
  expect(new Set(DECK).size).toBe(52)
  const last = DECK.at(-1)!
  expect(drawCard(DECK.filter((card) => card !== last))).toBe(last)
})

test('as liczy się za 11 albo za 1', () => {
  expect(pointsOf(['ace_clubs', 'king_clubs'])).toBe(21)
  expect(pointsOf(['ace_clubs', 'ace_hearts'])).toBe(12)
  expect(pointsOf(['ace_clubs', 'king_clubs', 'nine_clubs'])).toBe(20)
  expect(pointsOf(['two_clubs', 'jack_clubs', 'queen_clubs'])).toBe(22)
})

test('krupier dobiera razem z graczem tylko dwie karty', () => {
  const table = withCards([], ['two_clubs', 'three_clubs', 'four_clubs', 'five_clubs', 'six_clubs'], () =>
    dealCard(dealCard(dealCard({ playerCards: [], dealerCards: [] }))),
  )
  expect(table).toEqual({
    playerCards: ['two_clubs', 'four_clubs', 'six_clubs'],
    dealerCards: ['three_clubs', 'five_clubs'],
  })
})

test('oczko gracza wygrywa od razu, a oczko krupiera lub przekroczenie 21 przegrywa', () => {
  const twentyOne = ['ace_clubs', 'king_clubs']
  const low = ['two_clubs', 'three_clubs']
  expect(instantOutcome({ playerCards: twentyOne, dealerCards: low })).toBe('twentyOne')
  expect(instantOutcome({ playerCards: twentyOne, dealerCards: ['ace_hearts', 'ten_hearts'] })).toBe(
    'twentyOne',
  )
  expect(instantOutcome({ playerCards: low, dealerCards: twentyOne })).toBe('lost')
  expect(
    instantOutcome({ playerCards: ['ten_hearts', 'nine_hearts', 'three_hearts'], dealerCards: low }),
  ).toBe('lost')
  expect(instantOutcome({ playerCards: low, dealerCards: low })).toBeNull()
})

test('krupier dobiera, dopóki ma mniej niż gracz i mniej niż 17', () => {
  const player = ['ten_clubs', 'nine_clubs']
  const over = stand({ playerCards: player, dealerCards: ['ten_hearts', 'six_hearts'] }, 'king_hearts')
  expect(over).toMatchObject({ won: true, dealerCards: ['ten_hearts', 'six_hearts', 'king_hearts'] })
  expect(stand({ playerCards: player, dealerCards: ['ten_hearts', 'seven_hearts'] }).won).toBe(true)
  expect(stand({ playerCards: player, dealerCards: ['ten_hearts', 'king_hearts'] }).won).toBe(false)
  const modest = { playerCards: ['two_clubs', 'three_clubs'], dealerCards: ['two_hearts', 'four_hearts'] }
  expect(stand(modest)).toMatchObject({ won: false, dealerCards: modest.dealerCards })
})

test('remis wygrywa ten, kto nie dobrał więcej kart', () => {
  const two = ['ten_clubs', 'eight_clubs']
  const three = ['ten_clubs', 'five_clubs', 'three_clubs']
  const dealerCards = ['ten_hearts', 'eight_hearts']
  expect(stand({ playerCards: two, dealerCards }).won).toBe(true)
  expect(stand({ playerCards: three, dealerCards }).won).toBe(false)
})
