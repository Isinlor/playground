import { expect, test } from 'vitest'
import { forceRolls, withRngScope } from '../../core/rng.ts'
import {
  chanceLabel,
  coreCrimeChance,
  coreCrimeEnergy,
  coreFactsLearned,
  haulShare,
  stallTheftBail,
  stallTheftChance,
  stallTheftEnergy,
  stolenItem,
} from './service.ts'

const stats = { strength: 10, agility: 50, intelligence: 16, speed: 34, endurance: 10, willpower: 16 }
const rogue = { stats, level: 1, espionage: 5 }
const core = { speciesId: 5, attack: 10, defence: 5, speed: 2 }

test('szansa szpiegowania rośnie z umiejętnością, a maleje z czujnością właściciela', () => {
  // (10 + 2 * 8) / (1 + 2) + 5 - 0 - 2 = 11,67
  expect(coreCrimeChance('espionage', rogue, core)).toBe(12)
  expect(coreCrimeChance('espionage', rogue, { ...core, ownerEspionage: 100 })).toBe(5)
  expect(coreCrimeChance('espionage', { ...rogue, espionage: 500 }, core)).toBe(90)
})

test('szansa skrytobójstwa zależy od cech łotrzyka i siły chowańca', () => {
  // (16 + 34 + 50) / 6 - 17 < 5
  expect(coreCrimeChance('assassination', rogue, core)).toBe(5)
  const master = { ...rogue, stats: { ...stats, agility: 400 } }
  expect(coreCrimeChance('assassination', master, core)).toBe(58)
  expect(coreCrimeChance('assassination', master, core, 0.5)).toBe(29)
  const legend = { ...rogue, stats: { ...stats, agility: 4000 } }
  expect(coreCrimeChance('assassination', legend, core)).toBe(80)
})

test('energia i zdobyte informacje', () => {
  expect(coreCrimeEnergy('espionage', 5)).toBe(2.5)
  expect(coreCrimeEnergy('assassination', 5)).toBe(15)
  expect([1, 60, 101].map((espionage) => coreFactsLearned(espionage, 5))).toEqual([1, 3, 5])
})

test('opis szansy', () => {
  expect([5, 20, 40, 60, 80, 89, 90].map(chanceLabel)).toEqual([
    'wręcz niemożliwa',
    'nikła szansa',
    'nie będzie łatwo',
    'na dwoje babka wróżyła',
    'całkiem prawdopodobna',
    'dość łatwa',
    'bułka z masłem',
  ])
})

const thief = {
  stats: { ...stats, intelligence: 10, speed: 10, agility: 100 },
  level: 2,
  robbery: 70,
}
const keeper = { level: 1, hp: 10, immune: false, asleep: false }

test('szansa okradzenia kramu zależy od złodzieja i czujności sprzedawcy', () => {
  // (10 + 3 * 10000^(1/4) + 70) / (3 * 2) = 18,33
  expect(stallTheftChance(thief, keeper)).toBe(18)
  expect(stallTheftChance(thief, { ...keeper, asleep: true })).toBe(37)
  expect(stallTheftChance(thief, { ...keeper, hp: 0 })).toBe(23)
  expect(stallTheftChance(thief, { ...keeper, immune: true })).toBe(5)
  expect(stallTheftChance({ ...thief, robbery: 5000 }, keeper)).toBe(50)
})

test('każda kolejna próba u tego samego sprzedawcy jest trudniejsza', () => {
  const master = { ...thief, robbery: 5000 }
  expect([0, 1, 2, 3, 4, 9].map((times) => stallTheftChance(master, keeper, times))).toEqual([
    50, 33, 22, 15, 10, 0,
  ])
  expect([0, 1, 4, 5, 6].map((times) => stallTheftChance({ ...thief, robbery: 0 }, keeper, times))).toEqual([
    7, 4, 1, 0, 0,
  ])
})

test('patrole i zaćmienie zmieniają szansę', () => {
  expect(stallTheftChance(thief, keeper, 0, { patrols: 0.5, eclipse: 1 })).toBe(9)
  expect(stallTheftChance(thief, keeper, 0, { patrols: 1, eclipse: 2 })).toBe(36)
  expect(stallTheftChance({ ...thief, robbery: 5000 }, keeper, 0, { patrols: 1, eclipse: 2 })).toBe(100)
})

test('koszt i kara za kradzież z kramu', () => {
  expect(stallTheftEnergy(7)).toBeCloseTo(1.4)
  expect(stallTheftBail(10)).toBe(30_000)
})

test('łup: część zapasu i wartość u pasera', () => {
  const share = (robbery: number, roll: number) => {
    forceRolls('test', [roll])
    return withRngScope('test', () => haulShare(robbery))
  }
  expect(share(0, 1)).toBe(0.01)
  expect(share(20, 4)).toBe(0.04)
  expect(share(400, 80)).toBe(0.1)
  expect(stolenItem({ name: 'Miecz', type: 'weapon', value: 500 })).toEqual({
    name: 'Miecz',
    type: 'weapon',
    value: 1,
  })
})
