import type { Resource } from '@orodlin/shared'
import { eq, isNotNull, isNull } from 'drizzle-orm'
import { legacyId, legacyItem, modernId, modernItem } from '../ids.ts'
import { legacyOfferName, legacyResource, legacyRows, legacyRun } from '../legacy.ts'
import { modernDb, schema } from '../modern.ts'
import { partnerOf, partnerState, withPartner } from '../partner.ts'
import { legacyReset, modernReset } from '../resets.ts'
import { type Scenario, scenario } from '../scenario.ts'
import { FULL_QUIVER, type FullPlayer, type ItemState, type PotionState, type State } from '../state.ts'

/** Handel: bank, lokaty, Królewski Skład i targowiska. */

const { GOODS } = await import('@orodlin/server/modules/warehouse/prices')
const { setSetting } = await import('@orodlin/server/core/settings')

// --- bank ----------------------------------------------------------------------------------------------
for (const [action, amount, refused] of [
  ['withdraw', 400, false],
  ['withdraw', 500, false],
  ['withdraw', 501, true],
  ['deposit', 1, false],
  ['deposit', 300, false],
  ['deposit', 301, true],
] as const) {
  scenario({
    name: `bank: ${action} ${amount}`,
    state: { player: { gold: 300, bank: 500 } },
    legacy: (player) => player.open(`bank.php?action=${action}`, { gold: amount }),
    modern: (player) => player.act(`bank.${action}`, { amount }),
    refused,
  })
}
const receiver = withPartner({ player: { gold: 10, bank: 20 }, resources: { copper_ore: 3 } })
for (const [amount, note, refused] of [
  [200, '', false],
  [500, 'na szczęście', false],
  [501, '', true],
] as const) {
  scenario({
    name: `bank: darowizna ${amount} sztuk złota${note && ' z dopiskiem'}`,
    state: { player: { gold: 1000, bank: 500 } },
    before: receiver,
    legacy: (player) =>
      player.open('bank.php?action=donation', { pid: partnerOf(player).id, with: amount, postscript: note }),
    modern: (player) => player.act('bank.sendGold', { playerId: partnerOf(player).id, amount, note }),
    extra: partnerState,
    refused,
  })
}
for (const [resource, amount, refused] of [
  ['copper_ore', 40, false],
  ['copper_ore', 100, false],
  ['copper_ore', 101, true],
  ['mithril', 7, false],
  ['dynallca_seeds', 7, false],
  ['illani', 1, true],
] as const) {
  scenario({
    name: `bank: przekazanie ${amount} × ${resource}`,
    state: { resources: { copper_ore: 100, mithril: 20, dynallca_seeds: 9 } },
    before: receiver,
    legacy: (player) =>
      player.open('bank.php?action=resources', {
        pid: partnerOf(player).id,
        resource: legacyResource(resource),
        amount,
        postscript: '',
      }),
    modern: (player) => player.act('bank.sendResource', { playerId: partnerOf(player).id, resource, amount }),
    extra: partnerState,
    refused,
  })
}
scenario({
  name: 'bank: darowizna dla samego siebie',
  state: { player: { bank: 500 } },
  legacy: (player) => player.open('bank.php?action=donation', { pid: player.id, with: 100, postscript: '' }),
  modern: (player) => player.act('bank.sendGold', { playerId: player.id, amount: 100 }),
  refused: true,
})

const sword: ItemState = {
  name: 'miecz handlowy',
  type: 'weapon',
  power: 12,
  minLevel: 5,
  speedBonus: 2,
  durability: 30,
  maxDurability: 40,
  repairCost: 30,
  value: 101,
  amount: 3,
}
const arrows = (amount: number, last = FULL_QUIVER): ItemState => ({
  name: 'strzały handlowe',
  type: 'arrows',
  power: 8,
  minLevel: 5,
  amount,
  durability: last,
  maxDurability: FULL_QUIVER,
  value: 70,
})
const potion: PotionState = {
  name: 'mikstura z Nutari',
  type: 'mana',
  effect: 'mana',
  power: 60,
  amount: 5,
}
for (const [label, item, theirs, amount, refused] of [
  ['całego stosu', sword, [], 3, false],
  ['części stosu', sword, [], 2, false],
  ['części stosu do takiego samego', sword, [{ ...sword, amount: 1 }], 1, false],
  ['do stosu o innym koszcie naprawy', sword, [{ ...sword, repairCost: 5 }], 3, false],
  ['zbyt wielu sztuk', sword, [], 4, true],
  ['wzmocnionego', { ...sword, reinforced: true }, [], 2, false],
  ['kołczanu', arrows(3, 12), [], 1, false],
  ['kołczanu do napoczętego', arrows(3, 12), [arrows(1, 20)], 2, false],
  ['wszystkich pełnych kołczanów', arrows(2), [arrows(1, 20)], 2, false],
  ['napoczętego kołczanu', arrows(1, 12), [], 1, true],
] as const) {
  scenario({
    name: `bank: przekazanie ${label}`,
    state: { items: [item] },
    before: withPartner({ items: [...theirs] }),
    legacy: async (player) =>
      player.open('bank.php?action=items', {
        pid: partnerOf(player).id,
        item: await legacyItem(player.id),
        amount,
        postscript: '',
      }),
    modern: async (player) =>
      player.act('bank.sendItem', {
        playerId: partnerOf(player).id,
        itemId: await modernItem(player.id),
        amount,
      }),
    extra: partnerState,
    refused,
  })
}
const legacyFlask = (owner: number, status = 'K') =>
  legacyId('potions', `owner=${owner} AND status='${status}'`)
const modernFlask = (owner: number, onMarket = false) =>
  modernId(
    schema.potions,
    eq(schema.potions.ownerId, owner),
    (onMarket ? isNotNull : isNull)(schema.potions.marketPrice),
  )
for (const [theirs, amount, refused] of [
  [[], 5, false],
  [[potion], 2, false],
  [[{ ...potion, power: 70 }], 2, false],
  [[], 6, true],
] as const) {
  scenario({
    name: `bank: przekazanie ${amount} mikstur${theirs.length ? ` do flakonu o mocy ${theirs[0].power}` : ''}`,
    state: { potions: [potion] },
    before: withPartner({ potions: [...theirs] }),
    legacy: async (player) =>
      player.open('bank.php?action=potions', {
        pid: partnerOf(player).id,
        item: await legacyFlask(player.id),
        amount,
        postscript: '',
      }),
    modern: async (player) =>
      player.act('bank.sendPotion', {
        playerId: partnerOf(player).id,
        potionId: await modernFlask(player.id),
        amount,
      }),
    extra: partnerState,
    refused,
  })
}

const SAFE_COSTS = [
  [100_000, 1500, 1000, 500],
  [500_000, 7500, 5000, 2500],
  [5_000_000, 50_000, 50_000, 25_000],
  [15_000_000, 100_000, 75_000, 40_000],
  [30_000_000, 150_000, 100_000, 60_000],
  [60_000_000, 250_000, 150_000, 120_000],
  [60_000_000, 250_000, 150_000, 120_000],
] as const
const upgradeSafe = (name: string, bankSafe: number, cost: readonly number[], refused = false) =>
  scenario({
    name: `skrytka: ${name}`,
    state: {
      bankSafe,
      player: { gold: cost[0]! },
      resources: { mithril: cost[1]!, adamantium: cost[2]!, crystal: cost[3]! },
    },
    legacy: (player) => player.open('bank.php?action=safe&step=make'),
    modern: (player) => player.act('bank.upgradeSafe'),
    refused,
  })
for (const [level, cost] of SAFE_COSTS.entries()) {
  upgradeSafe(`poziom ${level + 1}`, level, cost, level === 6)
}
for (const [index, name] of ['złota', 'mithrilu', 'adamantium', 'kryształów'].entries()) {
  upgradeSafe(
    `za mało ${name}`,
    0,
    SAFE_COSTS[0].map((amount, i) => (i === index ? amount - 1 : amount)),
    true,
  )
}

const mapPieces = (amounts: number[]) =>
  amounts.map((amount, piece) => ({ kind: 'M' as const, tier: 1, piece, amount })).filter((p) => p.amount)
for (const [label, amounts, refused] of [
  ['po jednym fragmencie', [1, 1, 1, 1, 1], false],
  ['nadmiar fragmentów', [3, 1, 2, 5, 1], false],
  ['brak fragmentu', [3, 1, 0, 5, 1], true],
] as const) {
  scenario({
    name: `skrytka: składanie planu, ${label}`,
    state: { pieces: mapPieces([...amounts]), astralPlans: [{ kind: 'M', tier: 1, amount: 2 }] },
    legacy: (player) => player.open('bank.php?action=astral&type=p&step=M&number=1'),
    modern: (player) => player.act('bank.mergeAstral', { kind: 'M', tier: 1 }),
    refused,
  })
}
for (const [label, amount, refused] of [
  ['części', 2, false],
  ['wszystkich', 3, false],
  ['zbyt wielu', 4, true],
] as const) {
  scenario({
    name: `skrytka: przekazanie ${label} fragmentów`,
    state: { pieces: [{ kind: 'P', tier: 2, piece: 3, amount: 3 }] },
    before: withPartner({ pieces: [{ kind: 'P', tier: 2, piece: 3, amount: 1 }] }),
    legacy: (player) =>
      player.open('bank.php?action=astral&type=p&step=piece', {
        name: 9,
        number: 4,
        amount,
        pid: partnerOf(player).id,
      }),
    modern: (player) =>
      player.act('bank.sendAstral', {
        playerId: partnerOf(player).id,
        kind: 'P',
        tier: 2,
        piece: 3,
        amount,
      }),
    extra: partnerState,
    refused,
  })
}
scenario({
  name: 'skrytka: przekazanie komponentu',
  state: { pieces: [{ kind: 'T', tier: 1, piece: 0, amount: 3 }] },
  before: withPartner({}),
  legacy: (player) =>
    player.open('bank.php?action=astral&type=c&step=component', {
      name: 13,
      number: 1,
      amount: 1,
      pid: partnerOf(player).id,
    }),
  modern: (player) =>
    player.act('bank.sendAstral', { playerId: partnerOf(player).id, kind: 'T', tier: 1, amount: 1 }),
  extra: partnerState,
})

// --- lokaty krasnoludów ------------------------------------------------------------------------------------
const dwarf = { location: 'ardulith' } as const
for (const [term, count, amount, gold, refused] of [
  ['day', 1, 1000, 1000, false],
  ['week', 3, 1500, 4500, false],
  ['week', 10, 1000, 20_000, false],
  ['week', 3, 1500, 4499, true],
  ['day', 1, 999, 5000, true],
] as const) {
  scenario({
    name: `lokaty: ${count} × ${amount} na ${term === 'day' ? 'dzień' : 'tydzień'} za ${gold}`,
    state: { player: { ...dwarf, gold } },
    legacy: (player) => player.open('skarbiec.php', { action: `add${term}`, amount, howMany: count - 1 }),
    modern: (player) => player.act('bank.openDeposit', { term, count, amount }),
    refused,
  })
}
for (const amount of [1000, 1010, 1011, 1019]) {
  scenario({
    name: `lokaty: zerwanie lokaty ${amount}`,
    state: { player: dwarf, bankDeposits: [{ amount, interest: 1, resetsLeft: 5 }] },
    legacy: async (player) =>
      player.open(`skarbiec.php?vid=${await legacyId('vault', `owner=${player.id}`)}`),
    modern: async (player) =>
      player.act('bank.closeDeposit', {
        id: await modernId(schema.bankDeposits, eq(schema.bankDeposits.playerId, player.id)),
      }),
  })
}

// --- Królewski Skład -----------------------------------------------------------------------------------------
interface Day {
  price: number
  sold?: number
  bought?: number
  stock: number
}
/** Numer dnia handlu, który na pewno nie jest pierwszym dniem ery. */
const LATER_DAY = 30
/** Ustawia historię towarów od dzisiaj wstecz; bez niej skład jest taki jak pierwszego dnia ery. */
const warehouse =
  (histories: Partial<Record<Resource, Day[]>> = {}, day = 20): NonNullable<Scenario['before']> =>
  async () => {
    await legacyRun('DELETE FROM warehouse')
    await modernDb.delete(schema.warehouseDays)
    await legacyRun(`UPDATE settings SET value=${day} WHERE setting='day'`)
    await setSetting(modernDb, 'day', day)
    for (const { resource, price, stock } of GOODS) {
      const history: Day[] = histories[resource] ?? []
      const lastDay = Object.keys(histories).length ? LATER_DAY : 1
      if (!history.length) {
        await modernDb.insert(schema.warehouseDays).values({ day: lastDay, resource, price, stock })
        // PHP zakłada wiersz towaru dopiero przy pierwszej transakcji albo resecie.
        if (lastDay > 1) {
          await legacyRun(
            `INSERT INTO warehouse (reset, mineral, cost, amount) VALUES (1, '${legacyResource(resource)}', ${price}, ${stock})`,
          )
        }
      }
      for (const [age, { price, sold = 0, bought = 0, stock }] of history.entries()) {
        await modernDb
          .insert(schema.warehouseDays)
          .values({ day: lastDay - age, resource, price, sold, bought, stock })
        await legacyRun(
          `INSERT INTO warehouse (reset, mineral, sell, buy, cost, amount)
           VALUES (${age + 1}, '${legacyResource(resource)}', ${sold}, ${bought}, ${price}, ${stock})`,
        )
      }
    }
  }
/** Dzisiejsze ceny i zapasy; towary, których PHP jeszcze nie zapisał, mają wartości początkowe. */
const warehouseState = async () => {
  const old = await legacyRows<Record<string, number>>('SELECT * FROM warehouse WHERE reset=1')
  const fresh = await modernDb.select().from(schema.warehouseDays)
  const legacy: Record<string, number> = {}
  const modern: Record<string, number> = {}
  for (const { resource, price, stock } of GOODS) {
    const row = old.find(({ mineral }) => String(mineral) === legacyResource(resource))
    const rows = fresh.filter((entry) => entry.resource === resource).sort((a, b) => b.day - a.day)
    legacy[`${resource} cena`] = row?.cost ?? price
    legacy[`${resource} zapas`] = row?.amount ?? stock
    legacy[`${resource} sprzedano`] = row?.sell ?? 0
    legacy[`${resource} kupiono`] = row?.buy ?? 0
    modern[`${resource} cena`] = rows[0]!.price
    modern[`${resource} zapas`] = rows[0]!.stock
    modern[`${resource} sprzedano`] = rows[0]!.sold
    modern[`${resource} kupiono`] = rows[0]!.bought
  }
  return { legacy, modern }
}
const goodNumber = (resource: Resource) => GOODS.findIndex((good) => good.resource === resource)
const trading: {
  label: string
  resource: Resource
  action: 'buy' | 'sell'
  amount: number
  gold?: number
  today?: Day
}[] = [
  { label: 'zakup', resource: 'coal', action: 'buy', amount: 100, today: { price: 1.4, stock: 500 } },
  {
    label: 'zakup ponad zapas',
    resource: 'coal',
    action: 'buy',
    amount: 600,
    today: { price: 1.4, stock: 100 },
  },
  {
    label: 'zakup ponad zasobność',
    resource: 'steel',
    action: 'buy',
    amount: 50,
    today: { price: 50.25, stock: 100 },
  },
  {
    label: 'zakup mithrilu',
    resource: 'mithril',
    action: 'buy',
    amount: 3,
    today: { price: 20.5, stock: 100 },
  },
  {
    label: 'zakup nasion',
    resource: 'illani_seeds',
    action: 'buy',
    amount: 3,
    today: { price: 49.9, stock: 3 },
  },
  { label: 'sprzedaż', resource: 'coal', action: 'sell', amount: 20, today: { price: 1.5, stock: 0 } },
  {
    label: 'sprzedaż ponad stan',
    resource: 'coal',
    action: 'sell',
    amount: 900,
    today: { price: 1.49, stock: 7 },
  },
  {
    label: 'sprzedaż mithrilu',
    resource: 'mithril',
    action: 'sell',
    amount: 5,
    today: { price: 20.5, stock: 1 },
  },
  { label: 'sprzedaż ziół', resource: 'nutari', action: 'sell', amount: 5, today: { price: 39.7, stock: 1 } },
  { label: 'pierwszy dzień ery, zakup', resource: 'copper_ore', action: 'buy', amount: 10 },
  { label: 'pierwszy dzień ery, sprzedaż', resource: 'copper_ore', action: 'sell', amount: 10 },
]
const POCKETS: Partial<State> = {
  resources: { coal: 50, copper_ore: 40, mithril: 30, nutari: 20 },
}
for (const { label, resource, action, amount, gold = 1000, today } of trading) {
  scenario({
    name: `skład: ${label}`,
    state: { ...POCKETS, player: { gold } },
    serial: true,
    before: warehouse(today && { [resource]: [today] }),
    legacy: (player) =>
      player.open(`warehouse.php?action=${action}&item=${goodNumber(resource)}`, { amount }),
    modern: (player) => player.act(`warehouse.${action}`, { resource, amount }),
    extra: warehouseState,
  })
}
scenario({
  name: 'skład: dwie sprzedaże i zakup w pierwszym dniu ery',
  state: { ...POCKETS, player: { gold: 1000 } },
  serial: true,
  before: warehouse(),
  legacy: async (player) => {
    const url = (action: string) => `warehouse.php?action=${action}&item=${goodNumber('coal')}`
    await player.open(url('sell'), { amount: 20 })
    await player.open(url('sell'), { amount: 5 })
    return player.open(url('buy'), { amount: 10 })
  },
  modern: async (player) => {
    await player.act('warehouse.sell', { resource: 'coal', amount: 20 })
    await player.act('warehouse.sell', { resource: 'coal', amount: 5 })
    return player.act('warehouse.buy', { resource: 'coal', amount: 10 })
  },
  extra: warehouseState,
})
const tenDays = (today: Day, earlier: Partial<Day> = {}): Day[] => [
  today,
  ...Array.from({ length: 9 }, (_, i) => ({
    price: 40 + i,
    sold: i * 3,
    bought: 20,
    stock: 100,
    ...earlier,
  })),
]
const HISTORY: Partial<Record<Resource, Day[]>> = {
  copper_ore: tenDays({ price: 41.5, sold: 30, bought: 12, stock: 77 }),
  zinc_ore: tenDays({ price: 41.5, sold: 30, bought: 200, stock: 0 }),
  tin_ore: tenDays({ price: 41.5, stock: 0 }),
  iron_ore: tenDays({ price: 41.5, stock: 9 }, { sold: 0, bought: 0 }),
  copper: tenDays({ price: 0.5, stock: 9 }, { price: 0.5, sold: 0, bought: 0 }),
  coal: tenDays({ price: 41.5, sold: 20, bought: 20, stock: 0 }),
}
for (const [label, histories, day] of [
  ['pierwszy dzień ery', {}, 1],
  ['krótka historia', { coal: [{ price: 5, sold: 10, stock: 30 }], mithril: [{ price: 20, stock: 9 }] }, 3],
  [
    'pełna historia',
    {
      ...Object.fromEntries(GOODS.map(({ resource }) => [resource, tenDays({ price: 7, stock: 3 })])),
      ...HISTORY,
    },
    21,
  ],
  [
    'historia bez pierwszego dnia ery',
    {
      ...Object.fromEntries(GOODS.map(({ resource }) => [resource, tenDays({ price: 7, stock: 3 })])),
      pine: tenDays({ price: 7, sold: 4, stock: 3 }).slice(0, 9),
    },
    11,
  ],
] as const) {
  scenario({
    name: `skład: główny reset, ${label}`,
    state: {},
    serial: true,
    before: warehouse(histories as Partial<Record<Resource, Day[]>>, day),
    legacy: () => legacyReset('main'),
    modern: () => modernReset('main'),
    extra: warehouseState,
  })
}

scenario({
  name: 'skład: karawana wykupuje towar co dziesiąty dzień',
  state: {},
  serial: true,
  trials: 200,
  before: warehouse(
    Object.fromEntries(GOODS.map(({ resource }) => [resource, tenDays({ price: 7, stock: 51 })])),
    20,
  ),
  legacy: () => legacyReset('main'),
  modern: () => modernReset('main'),
  extra: async () => {
    const { legacy, modern } = await warehouseState()
    const coal = (state: Record<string, number>) => ({
      zapas: state['coal zapas']!,
      cena: state['coal cena']!,
    })
    return { legacy: coal(legacy), modern: coal(modern) }
  },
})

// --- targowiska ----------------------------------------------------------------------------------------------------
interface Stand {
  label: string
  page: string
  router: string
  /** Zapasy, z których się wystawia, i oferta z trzema sztukami tego towaru w podanej cenie. */
  stock: Partial<State>
  offer: (price: number, amount?: number) => Partial<State>
  legacyThing: (owner: number) => Promise<number | string> | string
  modernThing: (owner: number) => Promise<number | string> | string
  legacyOffer: (owner: number, price?: number) => Promise<number>
  modernOffer: (owner: number, price?: number) => Promise<number>
}
const resourceStand = (label: string, page: string, router: string, resource: Resource): Stand => ({
  label,
  page,
  router,
  stock: { resources: { [resource]: 5 } },
  offer: (marketPrice, amount = 3) => ({ resourceOffers: [{ resource, amount, marketPrice }] }),
  legacyThing: () => encodeURIComponent(legacyOfferName(resource)),
  modernThing: () => resource,
  legacyOffer: (owner, price) => legacyId(page, `seller=${owner}${price ? ` AND cost=${price}` : ''}`),
  modernOffer: (owner, price) =>
    modernId(
      schema.resourceOffers,
      eq(schema.resourceOffers.ownerId, owner),
      ...(price ? [eq(schema.resourceOffers.marketPrice, price)] : []),
    ),
})
const itemStand = (label: string, router: string, item: ItemState, stock = item): Stand => ({
  label,
  page: 'imarket',
  router,
  stock: { items: [{ ...stock, amount: 5 }] },
  offer: (marketPrice, amount = 3) => ({
    items: [{ ...item, value: 1, amount, place: 'market', marketPrice }],
  }),
  legacyThing: (owner) => legacyItem(owner),
  modernThing: (owner) => modernItem(owner),
  legacyOffer: (owner, price) =>
    legacyId('equipment', `owner=${owner} AND status='R'${price ? ` AND cost=${price}` : ''}`),
  modernOffer: (owner, price) =>
    modernId(
      schema.items,
      eq(schema.items.ownerId, owner),
      price ? eq(schema.items.marketPrice, price) : isNotNull(schema.items.marketPrice),
    ),
})
const ring: ItemState = { name: 'pierścień ucznia siły', type: 'ring', power: 7, value: 50 }
const stands: Stand[] = [
  resourceStand('rudy', 'pmarket', 'minerals', 'copper_ore'),
  resourceStand('mithril', 'pmarket', 'minerals', 'mithril'),
  resourceStand('drewno', 'pmarket', 'minerals', 'elm'),
  resourceStand('zioła', 'hmarket', 'herbs', 'nutari'),
  resourceStand('nasiona', 'hmarket', 'herbs', 'dynallca_seeds'),
  itemStand('miecze', 'items', sword),
  itemStand('wzmocnione miecze', 'items', { ...sword, reinforced: true, repairCost: 7 }),
  itemStand('strzały', 'items', arrows(1)),
  itemStand('strzały z napoczętym kołczanem', 'items', arrows(1), arrows(1, 12)),
  itemStand('pierścienie', 'rings', ring),
  {
    label: 'mikstury',
    page: 'mmarket',
    router: 'potions',
    stock: { potions: [potion] },
    offer: (marketPrice, amount = 3) => ({ potions: [{ ...potion, amount, marketPrice }] }),
    legacyThing: (owner) => legacyFlask(owner),
    modernThing: (owner) => modernFlask(owner),
    legacyOffer: (owner, price) =>
      legacyId('potions', `owner=${owner} AND status='R'${price ? ` AND cost=${price}` : ''}`),
    modernOffer: (owner, price) =>
      modernId(
        schema.potions,
        eq(schema.potions.ownerId, owner),
        price ? eq(schema.potions.marketPrice, price) : isNotNull(schema.potions.marketPrice),
      ),
  },
  {
    label: 'elementy astralne',
    page: 'amarket',
    router: 'astral',
    stock: { pieces: [{ kind: 'M', tier: 3, piece: 2, amount: 5 }] },
    offer: (marketPrice, amount = 3) => ({
      astralOffers: [{ kind: 'M', tier: 3, piece: 2, amount, marketPrice }],
    }),
    legacyThing: () => 'M3:3',
    modernThing: (owner) => modernId(schema.astralPieces, eq(schema.astralPieces.ownerId, owner)),
    legacyOffer: (owner, price) => legacyId('amarket', `seller=${owner}${price ? ` AND cost=${price}` : ''}`),
    modernOffer: (owner, price) =>
      modernId(
        schema.astralOffers,
        eq(schema.astralOffers.ownerId, owner),
        ...(price ? [eq(schema.astralOffers.marketPrice, price)] : []),
      ),
  },
]
/** Łączy częściowe stany: listy się sklejają, a słowniki sumują klucze. */
const merge = (...states: Partial<State>[]): Partial<State> => {
  const all: Record<string, unknown> = {}
  for (const [key, value] of states.flatMap((state) => Object.entries(state))) {
    const before = all[key]
    if (Array.isArray(value)) all[key] = [...((before as unknown[]) ?? []), ...value]
    else all[key] = typeof value === 'object' && value ? { ...(before as object), ...value } : value
  }
  return all as Partial<State>
}
const town = { location: 'ardulith' } as const
const buyer: Partial<FullPlayer> = { gold: 1000 }

for (const stand of stands) {
  const { label, page, router, stock, offer } = stand
  const market = `targ, ${label}`
  for (const [what, state, amount, price, refused] of [
    ['wystawienie części', stock, 2, 40, false],
    ['wystawienie całości', stock, 5, 40, label.includes('napoczętym')],
    ['wystawienie zbyt wielu', stock, 6, 40, true],
    ['dostawa w tej samej cenie', merge(stock, offer(40)), 2, 40, false],
    ['ta sama rzecz w innej cenie', merge(stock, offer(41)), 2, 40, false],
  ] as const) {
    scenario({
      name: `${market}: ${what}`,
      state,
      legacy: async (player) =>
        player.open(
          `${page}.ajax.php?add=${await stand.legacyThing(player.id)}&cost=${price}&amount=${amount}`,
        ),
      modern: async (player) =>
        player.act(`market.${router}.offer`, { thing: await stand.modernThing(player.id), amount, price }),
      refused,
    })
  }
  for (const [what, state, price, refused] of [
    ['zmiana ceny', offer(40), 55, false],
    ['zmiana ceny łączy oferty', merge(offer(40), offer(55, 1)), 55, false],
    ['ta sama cena', offer(40), 40, true],
  ] as const) {
    scenario({
      name: `${market}: ${what}`,
      state,
      legacy: async (player) =>
        player.open(`${page}.ajax.php?changePrize=${await stand.legacyOffer(player.id, 40)}&cost=${price}`),
      modern: async (player) =>
        player.act(`market.${router}.changePrice`, {
          offerId: await stand.modernOffer(player.id, 40),
          price,
        }),
      refused,
    })
  }
  for (const [what, state] of [
    ['wycofanie oferty', offer(40)],
    ['wycofanie oferty do zapasów', merge(stock, offer(40))],
  ] as const) {
    scenario({
      name: `${market}: ${what}`,
      state: merge(state, { player: town }),
      legacy: async (player) => player.open(`${page}.ajax.php?back=${await stand.legacyOffer(player.id)}`),
      modern: async (player) =>
        player.act(`market.${router}.withdraw`, { offerId: await stand.modernOffer(player.id) }),
    })
  }
  scenario({
    name: `${market}: wycofanie wszystkich ofert`,
    state: merge(stock, offer(40), offer(77, 1)),
    legacy: (player) => player.open(`${page}.ajax.php?backall=1`),
    modern: (player) => player.act(`market.${router}.withdrawAll`),
  })
  for (const [what, mine, gold, amount, refused] of [
    ['zakup części', {}, 80, 2, false],
    ['zakup całości', {}, 1000, 3, false],
    ['zakup do własnych zapasów', stock, 1000, 3, false],
    ['zakup bez złota', {}, 79, 2, true],
    ['zakup zbyt wielu', {}, 1000, 4, true],
  ] as const) {
    scenario({
      name: `${market}: ${what}`,
      state: merge(mine, { player: { ...buyer, gold } }),
      before: withPartner(offer(40)),
      legacy: async (player) =>
        player.open(`${page}.ajax.php?buy=${await stand.legacyOffer(partnerOf(player).id)}&amount=${amount}`),
      modern: async (player) =>
        player.act(`market.${router}.buy`, {
          offerId: await stand.modernOffer(partnerOf(player).id),
          amount,
          price: 40,
        }),
      extra: partnerState,
      refused,
    })
  }
}
/**
 * Nasion w PHP dołożyć się nie da: strona ofert szuka „nasiona…” zamiast „Nasiona…” i sięga po zioło illani,
 * które można tak zamienić w dużo droższe nasiona. Napoczętego kołczanu nie wystawia żadna z gier.
 */
const NOT_RESTOCKED = ['nasiona', 'strzały z napoczętym kołczanem']
const restocks: [Stand, string, Partial<State>, number, boolean][] = stands
  .filter(({ label }) => !NOT_RESTOCKED.includes(label))
  .flatMap((stand): [Stand, string, Partial<State>, number, boolean][] => [
    [stand, 'część zapasu', merge(stand.stock, stand.offer(40)), 2, false],
    [stand, 'cały zapas', merge(stand.stock, stand.offer(40)), 5, false],
    [stand, 'za dużo', merge(stand.stock, stand.offer(40)), 6, true],
  ])
const flasks = stands.find(({ label }) => label === 'mikstury')!
restocks.push([
  flasks,
  'słabsze mikstury',
  merge({ potions: [{ ...potion, power: 10 }] }, flasks.offer(40)),
  2,
  false,
])
for (const [stand, what, state, amount, refused] of restocks) {
  // Pierścienie mają na stronie ofert własną zakładkę, choć leżą w tej samej tabeli co reszta rzeczy.
  const tab = stand.router === 'rings' ? 'rmarket' : stand.page
  scenario({
    name: `targ, ${stand.label}: dokładanie do oferty, ${what}`,
    state,
    serial: true,
    // Bez warunku na miejsce mikstury PHP bierze pierwszą z brzegu; zapas gracza leży tu przed ofertą.
    before: () => legacyRun('ALTER TABLE potions ORDER BY id'),
    legacy: async (player) =>
      player.open(
        `market.php?view=myoferts&type=${tab}&add=${await stand.legacyOffer(player.id)}&confirm=yes`,
        { amount },
      ),
    modern: async (player) =>
      player.act(`market.${stand.router}.restock`, {
        offerId: await stand.modernOffer(player.id),
        amount,
      }),
    refused,
  })
}

// --- kradzież z targu --------------------------------------------------------------------------------------------------
const THIEF: Partial<FullPlayer> = {
  class: 'rogue',
  level: 25,
  exp: 100,
  energy: 40,
  intelligence: 60,
  speed: 60,
  agility: 60,
  robbery: 60,
}
for (const stand of stands.filter(({ label }) =>
  ['rudy', 'zioła', 'mikstury', 'miecze', 'elementy astralne'].includes(label),
)) {
  scenario({
    name: `targ, ${stand.label}: kradzież`,
    state: { player: THIEF },
    trials: 300,
    before: async (pair) => {
      await withPartner(stand.offer(40, 95))(pair)
      await legacyRun('TRUNCATE rogue_data')
      await modernDb.delete(schema.rogueOffences)
    },
    legacy: async (player) =>
      player.open(`${stand.page}.ajax.php?steal=${await stand.legacyOffer(partnerOf(player).id)}`),
    modern: async (player) =>
      player.act(`market.${stand.router}.steal`, {
        offerId: await stand.modernOffer(partnerOf(player).id),
      }),
    extra: partnerState,
  })
}
