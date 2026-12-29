import { expect, test } from 'vitest'
import { forceRolls, pendingRolls, withRngScope } from '../../core/rng.ts'
import {
  arenaFee,
  breed,
  breedingCost,
  fight,
  fightReward,
  healCost,
  resurrectionCost,
  summon,
  train,
  wildCore,
} from './formulas.ts'
import type { CoreSpecies } from './schema.ts'

/** Wykonuje wzór z ustalonymi rzutami i pilnuje, że zużył je wszystkie. */
function rolled<T>(values: number[], formula: () => T): T {
  forceRolls('test', values)
  const result = withRngScope('test', formula)
  expect(pendingRolls('test')).toEqual([])
  return result
}
const repeat = (value: number, times: number) => Array.from({ length: times }, () => value)
const wolf = { attack: 100, defence: 50, speed: 50, arena: 'normal' as const, tier: 4, talents: [] }

test('koszty zależą od gatunku i areny', () => {
  expect(arenaFee({ id: 8, arena: 'normal' })).toEqual({ gold: 800, minerals: { mithril: 8 } })
  expect(arenaFee({ id: 20, arena: 'magic' })).toEqual({
    gold: 10_000,
    minerals: { mithril: 40, adamantium: 20, crystal: 20 },
  })
  expect(healCost(wolf)).toEqual({ gold: 400, minerals: {} })
  // 200 * (1 + ln 4) = 477,26
  expect(resurrectionCost(wolf)).toEqual({
    gold: 239,
    minerals: { mithril: 7, adamantium: 3, crystal: 3 },
  })
  expect(breedingCost(wolf, 400).minerals).toEqual({ mithril: 4, adamantium: 2, crystal: 2 })
  expect(breedingCost({ ...wolf, arena: 'magic' }, 400).minerals).toMatchObject({ meteor: 1 })
})

test('przywołanie wybiera gatunek według jego szansy', () => {
  const species = [{ summonChance: 100 }, { summonChance: 20 }]
  expect(rolled([100], () => summon(species))).toBe(species[0])
  expect(rolled([101], () => summon(species))).toBe(species[1])
  expect(rolled([121], () => summon(species))).toBeNull()
})

test('dziki chowaniec odbiega od gatunku najwyżej o 5%', () => {
  const species = { id: 8, attack: 100, defence: 50, speed: 40, maxHp: 200, maturity: 6 } as CoreSpecies
  expect(rolled([950, 1050, 1000, 1050, 12, 2], () => wildCore(species))).toEqual({
    speciesId: 8,
    attack: 95,
    defence: 53,
    speed: 40,
    hp: 210,
    maxHp: 210,
    age: 12,
    gender: 'female',
  })
})

test('trening: udane próby, porażki i atuty', () => {
  // Szansa: 2000 * 10 / (200 + 100) - 20 = 46,67%.
  const lost = rolled(repeat(100, 10), () => train(wolf, 'attack', 10, 1))
  expect(lost).toEqual({ gain: 0, breeding: 0.04, exp: 0 })
  const won = rolled([46, ...repeat(100, 9)], () => train(wolf, 'attack', 10, 1))
  expect(won).toEqual({ gain: 4.01, breeding: 0.04, exp: 8 })
  const talented = rolled([1, ...repeat(100, 9)], () =>
    train({ ...wolf, talents: ['attack'] }, 'attack', 10, 1),
  )
  expect(talented.gain).toBe(6.015)
  // Bez umiejętności hodowcy szansa jest ujemna: nie pomoże żaden rzut.
  expect(rolled(repeat(1, 10), () => train(wolf, 'speed', 0, 1)).gain).toBe(0)
})

test('rozmnażanie: młode dziedziczy cechy po obojgu rodzicach', () => {
  const male = { attack: 100, defence: 50, speed: 50, maxHp: 300 }
  const female = { attack: 120, defence: 60, speed: 40, maxHp: 200 }
  // Szansa: 1000 * 20 / 420 - 20 = 27,6%.
  expect(rolled([28], () => breed(male, female, 4, 20))).toEqual({ child: null, breeding: 0.04, exp: 0 })
  expect(rolled([27, 110, 90, 55, 100, 45, 75, 250, 80, 1], () => breed(male, female, 4, 20))).toEqual({
    child: { attack: 99, defence: 55, speed: 33.75, hp: 200, maxHp: 200, age: 0, gender: 'male' },
    breeding: 0.12,
    exp: 160,
  })
})

test('rozmnażanie: słabsza matka nie obniża cech młodego do swojego poziomu', () => {
  const male = { attack: 100, defence: 50, speed: 50, maxHp: 300 }
  const female = { attack: 90, defence: 49, speed: 50, maxHp: 200 }
  const lowest = [1, 92, 100, 50, 100, 50, 100, 202, 100, 1]
  expect(rolled(lowest, () => breed(male, female, 4, 20)).child).toMatchObject({
    attack: 92,
    defence: 50,
    speed: 50,
    maxHp: 202,
  })
})

test('walka: szybszy uderza pierwszy i tyle razy, ile razy jest szybszy', () => {
  const quick = { attack: 60, defence: 0, speed: 30, hp: 100 }
  const slow = { attack: 40, defence: 10, speed: 10, hp: 90 }
  const { blows, winner, hp } = rolled([100, 100], () => fight(slow, quick))
  expect(blows).toEqual([
    { by: 'defender', damage: 50, left: 40 },
    { by: 'defender', damage: 50, left: 0 },
  ])
  expect(winner).toBe('defender')
  expect(hp).toEqual({ attacker: 0, defender: 100 })
})

test('walka: pancerz nie do przebicia kończy się remisem po 24 rundach', () => {
  const wall = { attack: 1, defence: 1000, speed: 1, hp: 10 }
  const { blows, winner } = rolled(repeat(110, 48), () => fight(wall, wall))
  expect(blows).toHaveLength(48)
  expect(winner).toBeNull()
})

test('nagroda zależy od siły pokonanego', () => {
  expect(fightReward(wolf)).toEqual({ gold: 287, mithril: 8 })
})
