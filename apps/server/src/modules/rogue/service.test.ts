import { expect, test } from 'vitest'
import { chanceLabel, coreCrimeChance, coreCrimeEnergy, coreFactsLearned } from './service.ts'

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
