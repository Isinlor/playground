import type { ItemType, Resource } from '@orodlin/shared'
import { eq } from 'drizzle-orm'
import { legacyId, legacyItem, modernId, modernItem } from '../ids.ts'
import { legacyRows, legacyRun } from '../legacy.ts'
import { modernDb, schema } from '../modern.ts'
import { partnerOf, partnerState, withPartner } from '../partner.ts'
import { type Scenario, scenario } from '../scenario.ts'
import { EMPTY, type HouseState, type ItemState } from '../state.ts'

/** Domy: ziemia, warsztat budowlany, sypialnia, szafy, współlokatorzy i sprzedaż. */

const HOUSE: HouseState = {
  town: 'altara',
  lands: 10,
  rooms: 6,
  bedroom: true,
  wardrobes: 2,
  value: 30,
  buildPoints: 200,
}
const RICH = { gold: 10_000_000 }
const MATERIALS = {
  mithril: 100_000,
  pine: 50_000,
  elm: 5000,
  yew: 5000,
  meteor: 5000,
  crystal: 5000,
  adamantium: 5000,
} satisfies Partial<Record<Resource, number>>

// --- ziemia ----------------------------------------------------------------------------------------
scenario({
  name: 'dom: pierwsza działka',
  state: { player: { gold: 0 }, resources: { mithril: 20 } },
  legacy: (player) => player.open('house.php?action=land&step=buy'),
  modern: (player) => player.act('houses.buyPlot'),
})
scenario({
  name: 'dom: na działkę brakuje mithrilu',
  state: { player: RICH, resources: { mithril: 19 } },
  legacy: (player) => player.open('house.php?action=land&step=buy'),
  modern: (player) => player.act('houses.buyPlot'),
  refused: true,
})
for (const [count, gold] of [
  [1, 50_000],
  [3, 165_000],
  [3, 164_999],
] as const) {
  scenario({
    name: `dom: dokupienie ${count} obszarów ziemi za ${gold}`,
    state: { player: { gold }, resources: MATERIALS, houses: [HOUSE] },
    legacy: (player) => player.open('house.php?action=land&step=buy', { amount: count - 1 }),
    modern: (player) => player.act('houses.buyLand', { amount: count }),
    refused: gold === 164_999,
  })
}

// --- warsztat ----------------------------------------------------------------------------------------
const PLOT = { ...HOUSE, rooms: 0, bedroom: false, wardrobes: 0, value: 1, buildPoints: 50 }
for (const [label, plot, resources, refused] of [
  ['', PLOT, { mithril: 50, pine: 200 }, false],
  [', brak punktów', { ...PLOT, buildPoints: 49 }, { mithril: 50, pine: 200 }, true],
  [', brak drewna', PLOT, { mithril: 50, pine: 199 }, true],
] as const) {
  scenario({
    name: `dom: budowa${label}`,
    state: { player: { gold: 10_000 }, resources, houses: [plot] },
    legacy: (player) => player.open('house.php?action=build&step=new&step2=make', { name: 'Zacisze' }),
    modern: (player) => player.act('houses.build', { name: 'Zacisze' }),
    refused,
  })
}
for (const [label, house, count, refused] of [
  ['jeden pokój', HOUSE, 1, false],
  ['cztery pokoje', HOUSE, 4, false],
  ['więcej pokoi niż ziemi', HOUSE, 5, true],
  ['pokój w brzydkim domu', { ...HOUSE, value: 1 }, 1, false],
  ['pokoje za ostatnie punkty', { ...HOUSE, buildPoints: 40 }, 2, false],
  ['pokoje bez punktów', { ...HOUSE, buildPoints: 39 }, 2, true],
] as const) {
  scenario({
    name: `dom: ${label}`,
    state: { player: RICH, resources: MATERIALS, houses: [house] },
    legacy: (player) => player.open('house.php?action=build&step=add', { amount2: count - 1 }),
    modern: (player) => player.act('houses.addRooms', { amount: count }),
    refused,
  })
}
for (const [label, house, refused] of [
  ['', { ...HOUSE, bedroom: false }, false],
  [', druga', HOUSE, true],
  [', nie ma gdzie', { ...HOUSE, bedroom: false, wardrobes: 6 }, true],
] as const) {
  scenario({
    name: `dom: sypialnia${label}`,
    state: { player: { gold: 25_000 }, resources: { mithril: 50, pine: 100 }, houses: [house] },
    legacy: (player) => player.open('house.php?action=build&step=bedroom'),
    modern: (player) => player.act('houses.addBedroom'),
    refused,
  })
}
for (const [label, wardrobes, count, refused] of [
  ['pierwsza szafa', 0, 1, false],
  ['trzy pierwsze szafy', 0, 3, false],
  ['trzy następne szafy', 2, 3, false],
  ['szafa bez miejsca', 5, 1, true],
] as const) {
  scenario({
    name: `dom: ${label}`,
    state: { player: RICH, resources: MATERIALS, houses: [{ ...HOUSE, wardrobes }] },
    legacy: (player) => player.open('house.php?action=build&step=wardrobe', { waramount: count - 1 }),
    modern: (player) => player.act('houses.addWardrobes', { amount: count }),
    refused,
  })
}
for (const [label, count, elm, refused] of [
  ['raz', 1, 5000, false],
  ['dwadzieścia razy', 20, 200, false],
  ['bez wiązu', 20, 199, true],
  ['bez punktów', 21, 5000, true],
] as const) {
  scenario({
    name: `dom: upiększanie ${label}`,
    state: { player: RICH, resources: { ...MATERIALS, elm }, houses: [HOUSE] },
    legacy: (player) => player.open('house.php?action=build&step=upgrade&step2=make', { points: count }),
    modern: (player) => player.act('houses.beautify', { amount: count }),
    refused,
  })
}

// --- sypialnia ---------------------------------------------------------------------------------------
const TIRED = { hp: 40, maxHp: 333, mana: 3, energy: 12.34, maxEnergy: 70, intelligence: 40, willpower: 25.5 }
const cape: ItemState = { name: 'szata', type: 'cape', power: 15, place: 'equipped' }
const mindRing: ItemState = {
  name: 'pierścień ucznia inteligencji',
  type: 'ring',
  power: 30,
  place: 'equipped',
}
for (const [label, player, house, items, refused] of [
  ['', TIRED, HOUSE, [], false],
  [' w pięknym domu', TIRED, { ...HOUSE, value: 130 }, [], false],
  [' w ruderze', TIRED, { ...HOUSE, value: 1, rooms: 1, wardrobes: 0 }, [], false],
  [' maga w szacie i z pierścieniem', { ...TIRED, class: 'mage' }, HOUSE, [cape, mindRing], false],
  [' maga w szacie do pełna', { ...TIRED, class: 'mage', mana: 70 }, HOUSE, [cape, mindRing], false],
  [' wojownika w szacie', { ...TIRED, mana: 60 }, HOUSE, [cape], false],
  [' z nadmiarem many i życia', { ...TIRED, mana: 90, hp: 400 }, HOUSE, [], false],
  [' z niemal pełną energią', { ...TIRED, energy: 5380 }, HOUSE, [], false],
  [' z nadmiarem energii', { ...TIRED, energy: 50, maxEnergy: 0 }, HOUSE, [], false],
  [', martwy', { ...TIRED, hp: 0 }, HOUSE, [], true],
  [' drugi raz tego dnia', { ...TIRED, restedAtHome: true }, HOUSE, [], true],
  [' bez sypialni', TIRED, { ...HOUSE, bedroom: false }, [], true],
] as const) {
  scenario({
    name: `odpoczynek w domu${label}`,
    state: { player, houses: [house], items: [...items] },
    trials: refused ? 1 : 300,
    legacy: (someone) => someone.open('house.php?action=my&step=bedroom&step2=rest'),
    modern: (someone) => someone.act('houses.rest'),
    refused,
  })
}

// --- szafy -------------------------------------------------------------------------------------------
const thing = (type: ItemType, extra: Partial<ItemState> = {}): ItemState => ({
  name: 'próbny przedmiot',
  type,
  power: 12,
  minLevel: 3,
  agilityPenalty: 4,
  speedBonus: 2,
  durability: 30,
  maxDurability: 40,
  value: 321,
  repairCost: 25,
  amount: 5,
  ...extra,
})
const inWardrobe = { place: 'house', town: 'altara' } as const
for (const [label, items, amount, refused] of [
  ['część stosu', [thing('armor')], 2, false],
  ['cały stos', [thing('weapon', { twoHanded: true })], 5, false],
  ['wzmocniony przedmiot', [thing('helmet', { reinforced: true, amount: 1 })], 1, false],
  ['do takiego samego', [thing('legs'), thing('legs', { ...inWardrobe, amount: 7 })], 3, false],
  ['za dużo', [thing('shield')], 6, true],
  ['do pełnej szafy', [thing('shield'), thing('armor', { ...inWardrobe, amount: 198 })], 3, true],
] as const) {
  scenario({
    name: `szafa: chowanie, ${label}`,
    state: { houses: [HOUSE], items: [...items] },
    legacy: async (player) =>
      player.open('house.php?action=my&step=wardrobe&step2=add&step3=add', {
        przedmiot: await legacyItem(player.id),
        amount,
      }),
    modern: async (player) => player.act('houses.storeItem', { id: await modernItem(player.id), amount }),
    refused,
  })
}
for (const [label, items, amount, refused] of [
  ['część stosu', [thing('armor', inWardrobe)], 2, false],
  ['do takiego samego', [thing('ring', inWardrobe), thing('ring')], 5, false],
  ['za dużo', [thing('shield', inWardrobe)], 6, true],
] as const) {
  scenario({
    name: `szafa: wyjmowanie, ${label}`,
    state: { houses: [HOUSE], items: [...items] },
    legacy: async (player) =>
      player.open(
        `house.php?action=my&step=wardrobe&take=${await legacyItem(player.id, 'house')}&step3=add`,
        {
          amount,
        },
      ),
    modern: async (player) =>
      player.act('houses.takeItem', { id: await modernItem(player.id, 'house'), amount }),
    refused,
  })
}

// --- współlokatorzy i sprzedaż --------------------------------------------------------------------------
type Before = NonNullable<Scenario['before']>
const myHouse = (id: number) => `owner=${id} OR (owner=0 AND seller=${id})`
/** Kto mieszka u gracza; zwykły stan gracza tego nie pokazuje. */
const lodger: NonNullable<Scenario['extra']> = async ({ legacy, modern }) => {
  const [old] = await legacyRows<{ locator: number }>(
    `SELECT locator FROM houses WHERE ${myHouse(legacy.id)}`,
  )
  const [home] = await modernDb.select().from(schema.houses).where(eq(schema.houses.ownerId, modern.id))
  return {
    legacy: { współlokator: old?.locator === partnerOf(legacy).id ? 1 : 0 },
    modern: { współlokator: home?.lodgerId === partnerOf(modern).id ? 1 : 0 },
  }
}
/** Drugi gracz mieszka u pierwszego. */
const withLodger: Before = async (pair) => {
  await withPartner({})(pair)
  const { legacy, modern } = pair
  await legacyRun(`UPDATE houses SET locator=${partnerOf(legacy).id} WHERE owner=${legacy.id}`)
  await modernDb
    .update(schema.houses)
    .set({ lodgerId: partnerOf(modern).id })
    .where(eq(schema.houses.ownerId, modern.id))
}
const SMALL_HOUSE = { ...HOUSE, rooms: 4, wardrobes: 0 }
for (const [label, house, guestHouses, refused] of [
  ['', SMALL_HOUSE, [], false],
  [' do małego domu', { ...SMALL_HOUSE, rooms: 3 }, [], true],
  [' w dniu wyprowadzki poprzedniego', { ...SMALL_HOUSE, lodgerMovedOut: true }, [], true],
  [', który ma swój dom', SMALL_HOUSE, [HOUSE], true],
  [', który ma dom w innym mieście', SMALL_HOUSE, [{ ...HOUSE, town: 'ardulith' }], false],
  [', który swój dom sprzedaje', SMALL_HOUSE, [{ ...HOUSE, salePrice: 500 }], false],
] as const) {
  scenario({
    name: `dom: zaproszenie współlokatora${label}`,
    state: { houses: [house] },
    before: withPartner({ houses: [...guestHouses] }),
    legacy: (player) =>
      player.open('house.php?action=my&step=locator&step2=change', { loc: 'add', lid: partnerOf(player).id }),
    modern: (player) => player.act('houses.addLodger', { playerId: partnerOf(player).id }),
    extra: lodger,
    refused,
  })
}
scenario({
  name: 'dom: wyrzucenie współlokatora',
  state: { houses: [SMALL_HOUSE] },
  before: withLodger,
  legacy: (player) =>
    player.open('house.php?action=my&step=locator&step2=change', {
      loc: 'delete',
      lid: partnerOf(player).id,
    }),
  modern: (player) => player.act('houses.removeLodger'),
  extra: lodger,
})
scenario({
  name: 'dom: współlokator się wyprowadza',
  state: { houses: [SMALL_HOUSE] },
  before: withLodger,
  legacy: (player) => partnerOf(player).open('house.php?action=my&step=leave&step2=confirm'),
  modern: (player) => partnerOf(player).act('houses.leave'),
  extra: lodger,
})
scenario({
  name: 'dom: współlokator dobudowuje pokój za swoje',
  state: { houses: [HOUSE] },
  before: async (pair) => {
    await withLodger(pair)
    await partnerOf(pair.legacy).put({ ...EMPTY, player: RICH, resources: MATERIALS })
    await partnerOf(pair.modern).put({ ...EMPTY, player: RICH, resources: MATERIALS })
  },
  legacy: (player) => partnerOf(player).open('house.php?action=build&step=add', { amount2: 1 }),
  modern: (player) => partnerOf(player).act('houses.addRooms', { amount: 2 }),
  extra: partnerState,
})
scenario({
  name: 'dom: wystawienie na sprzedaż ze współlokatorem',
  state: { houses: [HOUSE] },
  before: withLodger,
  legacy: (player) => player.open('house.php?action=my&step=sell&step2=sell', { cost: 12_345 }),
  modern: (player) => player.act('houses.offerHouse', { price: 12_345 }),
  extra: lodger,
})
const OFFER = { ...HOUSE, salePrice: 5000 }
const offers: [string, number, HouseState[], boolean][] = [
  ['', 5000, [], false],
  [', brak złota', 4999, [], true],
  [' przez właściciela innego domu', 5000, [SMALL_HOUSE], true],
]
for (const [label, gold, houses, refused] of offers) {
  scenario({
    name: `dom: kupno${label}`,
    state: { player: { gold }, houses },
    before: withPartner({ houses: [OFFER] }),
    legacy: async (player) =>
      player.open(`house.php?action=rent&buy=${await legacyId('houses', `seller=${partnerOf(player).id}`)}`),
    modern: async (player) =>
      player.act('houses.buyHouse', {
        id: await modernId(schema.houses, eq(schema.houses.ownerId, partnerOf(player).id)),
      }),
    extra: partnerState,
    refused,
  })
}
scenario({
  name: 'dom: wycofanie oferty',
  state: { houses: [OFFER] },
  legacy: async (player) =>
    player.open(`house.php?action=rent&back=${await legacyId('houses', `seller=${player.id}`)}`),
  modern: async (player) =>
    player.act('houses.withdrawOffer', {
      id: await modernId(schema.houses, eq(schema.houses.ownerId, player.id)),
    }),
})
