import { exchangeValars } from '@orodlin/shared'
import { describe, expect, it } from 'vitest'
import { forceRolls, pendingRolls, withRngScope } from '../../core/rng.ts'
import { brewEnergy, brewPotion } from './brewing.ts'
import { exchangeRates } from './exchange.ts'
import { arrowBlueprint, bowBlueprint, carveArrows, carveBow } from './fletching.ts'
import { canReforge, reforgeRing, shapeArtefact } from './jewelling.ts'
import {
  energyPerBar,
  meltOre,
  meltScrap,
  metalOf,
  reinforceChance,
  reinforceSucceeds,
  scrapCosts,
  scrapExp,
} from './metallurgy.ts'
import type { CraftPlan } from './schema.ts'
import { forgeItem, smithBlueprint } from './smithing.ts'
import type { Maker } from './special.ts'

/** Wykonuje `run` z ustalonymi rzutami i sprawdza, że zużyto je wszystkie. */
function rolled<T>(rolls: number[], run: () => T): T {
  forceRolls('test', rolls)
  const result = withRngScope('test', run)
  expect(pendingRolls('test')).toEqual([])
  return result
}

const plan = (fields: Partial<CraftPlan>): CraftPlan => ({
  id: 1,
  craft: 'smithy',
  name: 'Bastard',
  price: 1000,
  level: 10,
  type: 'weapon',
  twoHanded: false,
  materials: 15,
  maxBonus: 0,
  herbs: {},
  ...fields,
})
const stats = {
  strength: 100,
  agility: 200,
  intelligence: 300,
  willpower: 50,
  speed: 20,
  endurance: 10,
}
const artisan: Maker = { artisan: true, skill: 100, stats }
const amateur: Maker = { ...artisan, artisan: false }

describe('kuźnia', () => {
  const armor = plan({ type: 'armor', name: 'Bajdana', materials: 30 })
  const legs = plan({ type: 'legs', name: 'Nagolennice' })

  it('liczy cechy zwykłych przedmiotów', () => {
    expect(smithBlueprint(plan({}), 'copper')).toMatchObject({
      name: 'Bastard z miedzi',
      power: 10,
      durability: 40,
      agilityPenalty: 0,
      value: 15 * 6 * 3,
      repairCost: 10,
    })
    expect(smithBlueprint(armor, 'steel')).toMatchObject({
      name: 'Bajdana ze stali',
      power: 30,
      durability: 260,
      agilityPenalty: 5,
    })
    expect(smithBlueprint(legs, 'iron')).toMatchObject({ durability: 80, agilityPenalty: 2 })
  })

  it('przedmiot robiony na raty z lepszego metalu jest trwalszy', () => {
    expect(smithBlueprint(armor, 'copper', true).durability).toBe(40)
    expect(smithBlueprint(armor, 'steel', true).durability).toBe(640)
    expect(smithBlueprint(legs, 'iron', true).durability).toBe(160)
    expect(rolled([1, 52, 50], () => forgeItem(plan({}), 'bronze', artisan, true)).item.maxDurability).toBe(
      80 + 56 + 15,
    )
  })

  it('smocza broń ma więcej siły, a rzemieślnik dodaje jej jeszcze więcej', () => {
    const roll = () => [21, 50, 60]
    expect(rolled(roll(), () => forgeItem(plan({}), 'copper', amateur))).toMatchObject({
      special: true,
      item: { name: 'Smoczy Bastard z miedzi', power: 10 + 60 },
    })
    expect(rolled(roll(), () => forgeItem(plan({}), 'steel', artisan)).item.power).toBe(10 + 62 + 5)
  })

  it('rzut 51 łączy smoczą siłę z krasnoludzką wytrzymałością', () => {
    const { item } = rolled([1, 51, 50], () => forgeItem(plan({}), 'copper', artisan))
    expect(item).toMatchObject({
      name: 'Smoczy Bastard z miedzi',
      power: 10 + 52 + 5,
      maxDurability: 40 + 56 + 15,
    })
    expect(item.durability).toBe(item.maxDurability)
  })

  it('krasnoludzkie i elfie przedmioty robi tylko rzemieślnik', () => {
    expect(rolled([1, 52, 50], () => forgeItem(plan({}), 'copper', amateur)).special).toBe(false)
    expect(rolled([1, 52, 50], () => forgeItem(plan({}), 'copper', artisan)).item).toMatchObject({
      name: 'Krasnoludzki Bastard z miedzi',
      power: 10,
      maxDurability: 111,
    })
    expect(rolled([1, 35, 50], () => forgeItem(armor, 'copper', artisan)).item.name).toBe(
      'Krasnoludzka Bajdana z miedzi',
    )
  })

  it('zbroje i nagolenniki mogą być elfie, a rzut 68 dodaje im wytrzymałości', () => {
    expect(rolled([1, 69, 50], () => forgeItem(armor, 'copper', artisan)).item).toMatchObject({
      name: 'Elfia Bajdana z miedzi',
      agilityPenalty: 5 - 30 - 10,
      maxDurability: 40,
    })
    expect(rolled([1, 68, 51], () => forgeItem(legs, 'steel', artisan)).item).toMatchObject({
      name: 'Elfie Nagolennice ze stali',
      agilityPenalty: 2 - 30 - 10,
      maxDurability: 130 + 57 + 15,
    })
  })

  it('smocza zbroja podwaja premię; rzut 34 dodaje wytrzymałość', () => {
    expect(rolled([1, 33, 50], () => forgeItem(armor, 'steel', amateur))).toMatchObject({
      item: { name: 'Smocza Bajdana ze stali', power: 30 + 102 },
      special: false,
    })
    expect(rolled([1, 34, 50], () => forgeItem(armor, 'steel', artisan)).item).toMatchObject({
      power: 30 + 102 + 5,
      maxDurability: 260 + 106 + 15,
    })
    expect(rolled([1, 34, 50], () => forgeItem(armor, 'steel', amateur)).special).toBe(false)
  })
})

describe('tartak', () => {
  const bow = plan({ craft: 'sawmill', type: 'bow', name: 'Łuk krótki' })
  const arrows = plan({ craft: 'sawmill', type: 'arrows', name: 'Strzały krótkie' })

  it('liczy cechy łuków i strzał', () => {
    expect(bowBlueprint(bow, 'composite')).toMatchObject({
      name: 'Łuk krótki kompozytowy',
      speedBonus: 10,
      durability: 640,
      repairCost: 10,
      value: 900,
      twoHanded: true,
    })
    expect(arrowBlueprint(arrows)).toMatchObject({ power: 10, value: 50, durability: 35 })
  })

  it('robi elfie i krasnoludzkie łuki', () => {
    expect(rolled([22], () => carveBow(bow, 'yew', artisan)).special).toBe(false)
    expect(rolled([1, 33, 50], () => carveBow(bow, 'yew', artisan)).special).toBe(false)
    expect(rolled([1, 34, 50], () => carveBow(bow, 'yew', artisan)).item).toMatchObject({
      name: 'Elfi Łuk krótki z cisu',
      speedBonus: 10 + 54 + 10,
    })
    expect(rolled([1, 67, 50], () => carveBow(bow, 'yew', artisan)).item).toMatchObject({
      name: 'Krasnoludzki Łuk krótki z cisu',
      maxDurability: 80 + 56 + 15,
    })
    expect(rolled([1, 67, 50], () => carveBow(bow, 'yew', amateur)).special).toBe(false)
  })

  it('robi smocze strzały albo więcej zwykłych', () => {
    expect(rolled([1, 33, 50], () => carveArrows(arrows, amateur))).toMatchObject({
      arrows: 100,
      item: { name: 'Smocze Strzały krótkie', power: 62 },
    })
    expect(rolled([1, 67, 50], () => carveArrows(arrows, amateur)).arrows).toBe(100)
    expect(rolled([1, 50, 50], () => carveArrows(arrows, artisan)).special).toBe(false)
    expect(rolled([1, 67, 50, 7], () => carveArrows(arrows, artisan))).toMatchObject({
      arrows: 107,
      special: true,
      item: { name: 'Strzały krótkie' },
    })
  })
})

describe('jubiler', () => {
  const ring = plan({
    craft: 'jeweller',
    type: 'ring',
    name: 'pierścień adepta',
    level: 10,
    maxBonus: 17,
    price: 2500,
  })

  it('ogranicza premię artefaktu planem i dodaje 1/50 cechy', () => {
    expect(rolled([60], () => shapeArtefact(ring, 'strength', 100, 120))).toMatchObject({
      name: 'pierścień adepta siły',
      power: 17 + 2,
      value: 13,
      minLevel: 10,
    })
    expect(rolled([0], () => shapeArtefact(ring, 'speed', 1, 3)).power).toBe(1)
  })

  it('przekuwa każdy pierścień oprócz zwykłego i reliktu', () => {
    expect(canReforge('pierścień adepta siły woli')).toBe(true)
    expect(canReforge('Pierścień z podróży')).toBe(true)
    expect(canReforge('pierścień')).toBe(false)
    expect(canReforge('Elfi pierścień adepta zręczności')).toBe(false)
    expect(canReforge('Boski pierścień adepta siły')).toBe(false)
  })

  it('relikt podwaja premię, a boski ją czterokrotnie zwiększa', () => {
    const base = { name: 'pierścień adepta wytrzymałości', power: 5, minLevel: 10, value: 13 }
    expect(rolled([1, 1], () => reforgeRing(base, 0))).toMatchObject({
      item: { name: 'Boski pierścień adepta wytrzymałości', power: 20, value: 2 },
      exp: 7500,
      skill: 15 * 0.28,
    })
    expect(rolled([1, 2], () => reforgeRing(base, 0)).item?.power).toBe(10)
    expect(rolled([5], () => reforgeRing(base, 0)).item?.name).toBe(
      'Krasnoludzki pierścień adepta wytrzymałości',
    )
    expect(rolled([6], () => reforgeRing(base, 0))).toEqual({ item: null, exp: 0, skill: 0.15 })
    expect(rolled([15], () => reforgeRing(base, 5000)).item).not.toBeNull()
    expect(rolled([16], () => reforgeRing(base, 5000)).item).toBeNull()
  })
})

describe('alchemia', () => {
  const healing = { name: 'mikstura', type: 'healing', effect: 'leczy rany', power: 100 } as const
  const alchemist = { artisan: true, level: 10, skill: 60, stats }

  it('energia rośnie z poziomem mikstury', () => {
    expect([1, 5, 15].map(brewEnergy)).toEqual([1, 2, 4])
  })
  it('nadmiar szansy daje kolejne mikstury', () => {
    // Szansa: 5 × 9 poziomów + 60/3 + 300/10 = 95.
    const recipe = { level: 1, potion: healing }
    expect(rolled([44, 1], () => brewPotion(recipe, alchemist))).toMatchObject({
      amount: 2,
      potion: { name: 'mikstura', power: 100 },
      exp: 1.1,
    })
    expect(rolled([94, 90], () => brewPotion(recipe, alchemist))).toMatchObject({
      amount: 1,
      potion: { name: 'mikstura (S)', power: 160 },
      exp: 10,
    })
    expect(rolled([95], () => brewPotion(recipe, alchemist))).toMatchObject({
      amount: 1,
      potion: { name: 'mikstura (K)', power: 60 },
      exp: 1,
    })
  })
  it('siła trucizny zależy od umiejętności i poziomu', () => {
    const recipe = { level: 5, potion: { ...healing, type: 'poison' } } as const
    expect(rolled([1, 90], () => brewPotion(recipe, alchemist)).potion.power).toBe(20)
    expect(rolled([1, 1], () => brewPotion(recipe, alchemist)).potion.power).toBe(10)
    expect(rolled([100], () => brewPotion(recipe, alchemist)).potion.power).toBe(5)
  })
  it('odtrutka nigdy nie jest mocniejsza', () => {
    const recipe = { level: 5, potion: { ...healing, type: 'antidote' } } as const
    expect(rolled([1], () => brewPotion(recipe, alchemist)).potion.name).toBe('mikstura')
  })
  it('mana korzysta z siły woli', () => {
    const recipe = { level: 10, potion: { ...healing, type: 'mana' } } as const
    expect(rolled([24, 1], () => brewPotion(recipe, alchemist)).potion.name).toBe('mikstura')
    expect(rolled([25], () => brewPotion(recipe, alchemist)).potion.name).toBe('mikstura (K)')
  })
})

describe('huta', () => {
  const stack = { name: 'Szabla z miedzi', type: 'weapon', minLevel: 10, amount: 3 } as const

  it('rozpoznaje metal po nazwie, także nadanej przez gracza', () => {
    expect(metalOf('Smoczy Bastard ze stali')).toBe('steel')
    expect(metalOf('Kieł z brązu i smoczej kości')).toBe('bronze')
    expect(metalOf('Miecz z brązu ze stali')).toBe('steel')
    expect(metalOf('Zgaga')).toBe('copper')
  })
  it('zużycie energii zależy od szansy na sztabkę', () => {
    expect(energyPerBar('copper', 52)).toBe(0.05)
    expect(energyPerBar('steel', 1)).toBe(0.32)
    // Tuż powyżej progu opłacalności sztabka mosiądzu pochłania najwięcej, na progu i niżej najmniej.
    expect(energyPerBar('brass', -9)).toBe(2)
    expect(energyPerBar('brass', -10)).toBe(0.05)
    expect(energyPerBar('brass', -12)).toBe(0.05)
  })
  it('wytapia, dopóki starcza energii', () => {
    // Szansa na brąz przy umiejętności 40 wynosi 60.
    const melt = rolled([59, 61, 1], () => meltOre('bronze', 10, 40, 0.16))
    expect(melt).toMatchObject({ attempts: 3, bars: 2, exp: 6 })
    expect(melt.energy).toBeCloseTo(0.15)
    expect(melt.skill).toBeCloseTo(0.0015)
    expect(meltOre('steel', 5, 61, 0.3).attempts).toBe(0)
  })
  it('odzyskuje najwyżej 80% sztabek, liczonych według poziomu przedmiotu', () => {
    expect(rolled([1, 1, 100], () => meltScrap(stack, 200))).toEqual({ recovered: 32, maxBars: 60 })
    const armor = { ...stack, type: 'armor', amount: 1 } as const
    expect(rolled([1], () => meltScrap(armor, 200))).toEqual({ recovered: 32, maxBars: 40 })
    const steel = { ...stack, name: 'Szabla ze stali', amount: 1 }
    expect(rolled([1], () => meltScrap(steel, 10)).recovered).toBe(4)
    // Sprzęt o nietypowym poziomie jest wart jedną sztabkę, a ta wraca tylko w połowie przypadków.
    const loot = { ...stack, minLevel: 12, amount: 1 }
    expect(rolled([1, 0], () => meltScrap(loot, 100)).recovered).toBe(0)
    expect(rolled([1, 1], () => meltScrap(loot, 100)).recovered).toBe(1)
  })
  it('koszt i PD przetapiania rosną z jakością metalu', () => {
    expect(scrapCosts(stack)).toEqual({ coal: 3, energy: 6 })
    expect(scrapCosts({ ...stack, name: 'Bajdana ze stali', type: 'armor' })).toEqual({
      coal: 15,
      energy: 60,
    })
    expect(scrapExp('steel', 10, 0, 100)).toBe(20)
    expect(scrapExp('steel', 10, 80, 100)).toBe(400)
  })
  it('losuje szansę wzmocnienia, najwyżej 80', () => {
    expect(rolled([200], () => reinforceChance('copper', 'adamantium', 5000))).toBe(80)
    expect(rolled([5, 4], () => reinforceSucceeds('copper', 'crystal', 100))).toBe(true)
    expect(rolled([5, 5], () => reinforceSucceeds('copper', 'crystal', 100))).toBe(false)
  })
  it('stal ma odwrócone granice szansy i nie trafia w dwie najniższe', () => {
    // Umiejętność 1500: od 30 do 20, czyli w praktyce od 22 do 30.
    expect(() => rolled([21], () => reinforceChance('steel', 'crystal', 1500))).toThrow()
    expect(rolled([22], () => reinforceChance('steel', 'crystal', 1500))).toBe(22)
    expect(rolled([30], () => reinforceChance('steel', 'crystal', 1500))).toBe(30)
    expect(rolled([1], () => reinforceChance('steel', 'crystal', 74))).toBe(1)
  })
})

describe('wymiana Valarów', () => {
  it('kursy zależą od poziomu i dnia ery', () => {
    expect(exchangeRates(10, 22)).toEqual({
      gold: 1100,
      mithril: 4,
      faith: 1,
      buildPoints: 0.1,
      reputation: 0.01,
      energy: expect.closeTo(0.3),
    })
  })
  it('zaokrągla cenę do całych Valarów, a do niej ilość towaru', () => {
    expect(exchangeValars(2, 0.1)).toEqual({ price: 20, spent: 20, gained: 2 })
    expect(exchangeValars(3300, 1100)).toEqual({ price: 3, spent: 3, gained: 3300 })
    expect(exchangeValars(1700, 1100)).toMatchObject({ spent: 2, gained: 2200 })
    expect(exchangeValars(1500, 1100)).toMatchObject({ spent: 1, gained: 1100 })
    expect(exchangeValars(500, 1100)).toMatchObject({ spent: 0, gained: 0 })
  })
})
