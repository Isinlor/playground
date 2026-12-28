import type { Stat } from '@orodlin/shared'
import { expect, test } from 'vitest'
import type { Player } from '../../core/schema.ts'
import { outpostEspionageChance, outpostEspionageEnergy, outpostEspionageExp } from './outposts.ts'
import { tribeEspionageChance, tribeEspionageEnergy } from './tribe-espionage.ts'
import { guardedEnergy, guardsOf, type TribeScene } from './tribe-scene.ts'
import { canChooseStore, storeChance, treasuryChance, tribeTheftEnergy } from './tribe-theft.ts'

const stats = (value: number): Record<Stat, number> => ({
  strength: value,
  agility: value,
  intelligence: value,
  willpower: value,
  speed: value,
  endurance: value,
})
const CALM = { patrols: 1, eclipse: 1 }
type Setup = Partial<Omit<TribeScene, 'rogue'>> & { rogue?: Partial<Player> }
/** Łotrzyk o cechach 32 i umiejętnościach 60 naprzeciw jednoosobowego klanu. */
const scene = ({ rogue, ...rest }: Setup = {}): TribeScene => ({
  rogue: { level: 10, robbery: 60, espionage: 60, ...rogue } as Player,
  rogueStats: stats(32),
  tribe: { id: 1, name: 'Klan', ownerId: 1 },
  isOwn: false,
  members: 1,
  watchmen: { level: 10, intelligence: 3, speed: 3, agility: 3 },
  confidants: { level: 10, intelligence: 5, willpower: 5 },
  safeLevel: 0,
  weather: CALM,
  thefts: 0,
  espionages: 0,
  ...rest,
})

const member = (level: number, sense: number, willpower = 0) => ({
  level,
  intelligence: sense,
  speed: sense,
  agility: sense,
  willpower,
})

test('klanu pilnuje pięciu najbystrzejszych, innych przy skarbcu, a innych przy sekretach', () => {
  const members = [member(1, 1, 500), ...[2, 3, 4, 5, 6].map((sense) => member(10, sense))]
  expect(guardsOf(members, ['intelligence', 'speed', 'agility'])).toEqual({
    level: 50,
    intelligence: 20,
    speed: 20,
    agility: 20,
  })
  expect(guardsOf(members, ['intelligence', 'willpower'])).toMatchObject({ level: 41, willpower: 500 })
})

test('z kilku równie bystrych klanowiczów na warcie staje tylko pierwszy', () => {
  const members = [member(7, 4), member(30, 4), member(2, 9)]
  expect(guardsOf(members, ['intelligence', 'speed', 'agility'])).toMatchObject({ level: 9, agility: 13 })
})

test('energia rośnie o setną za każde rozpoczęte dwa poziomy strażników', () => {
  const energies = [1, 2, 3, 11].map((level) => guardedEnergy(1, { level }))
  expect(energies).toEqual([1.01, 1.01, 1.02, 1.06])
})

test('włamanie do skarbca: strażnicy, liczba klanowiczów i powtórki', () => {
  // (10 + 3 * 16) / 2 - 15 + 60 = 74
  expect(treasuryChance(scene())).toBe(74)
  expect(treasuryChance(scene({ thefts: 1 }))).toBe(37)
  expect(treasuryChance(scene({ rogue: { robbery: 500 }, members: 100 }))).toBe(80)
  expect(
    treasuryChance(scene({ rogue: { robbery: 0 }, watchmen: { ...scene().watchmen, agility: 50 } })),
  ).toBe(5)
  expect(treasuryChance(scene({ weather: { patrols: 0.5, eclipse: 1 } }))).toBe(37)
  expect(tribeTheftEnergy(scene())).toBe(1.05)
})

test('włamanie do magazynów: każdy poziom sejfu chroni lepiej', () => {
  // (10 + 10,08 + 60) / 1 = 80,08
  const chances = [0, 1, 2, 3].map((safeLevel) => storeChance(scene({ rogue: { level: 1 }, safeLevel })))
  expect(chances).toEqual([80, 48, 32, 16])
  expect(storeChance(scene({ rogue: { level: 1 }, thefts: 1 }))).toBe(40)
  expect(canChooseStore(scene({ rogue: { robbery: 50 } }))).toBe(false)
  expect(canChooseStore(scene({ rogue: { robbery: 51 } }))).toBe(true)
})

test('wywiad w klanie i w strażnicy', () => {
  // (10 + 2 * 13,45) / 10 - 2 + 60 = 61,69
  expect(tribeEspionageChance(scene())).toBe(62)
  expect(tribeEspionageChance(scene({ rogue: { espionage: 500 }, members: 100 }))).toBe(75)
  expect(tribeEspionageChance(scene({ rogue: { espionage: 0 } }))).toBe(5)
  expect(tribeEspionageEnergy(scene())).toBe(0.05)
  // Nawet najsłabszy klan kosztuje szpiega choć odrobinę energii.
  expect(tribeEspionageEnergy({ confidants: { level: 1, intelligence: 1, willpower: 1 } })).toBe(0.01)
  // 100 * 36,91 / 200 + 60 = 78,45
  expect(outpostEspionageChance(scene(), 200)).toBe(78)
  expect(outpostEspionageChance(scene(), 0)).toBe(90)
  expect(outpostEspionageChance(scene({ rogue: { espionage: 0 } }), 10_000)).toBe(5)
  expect([outpostEspionageEnergy(40), outpostEspionageExp(400, 40)]).toEqual([2, 120])
})
