import type { CharacterClass, ItemType } from '@orodlin/shared'
import { eq } from 'drizzle-orm'
import { legacyId, legacyItem, modernId, modernItem } from '../ids.ts'
import { legacyRows, legacyRun } from '../legacy.ts'
import { modernDb, schema } from '../modern.ts'
import { type Scenario, scenario } from '../scenario.ts'
import { FULL_QUIVER, type FullPlayer, type ItemState, type PotionState } from '../state.ts'

/** Ekwipunek: zakupy, zakładanie, naprawa, sprzedaż, mikstury, trucizny i odpoczynek. */

const thing = (type: ItemType, extra: Partial<ItemState> = {}): ItemState => ({
  name: `${type} próbny`,
  type,
  power: 12,
  minLevel: 5,
  speedBonus: 2,
  durability: 40,
  maxDurability: 40,
  repairCost: 30,
  value: 101,
  ...extra,
})
const arrows = (amount: number, last: number, extra: Partial<ItemState> = {}): ItemState => ({
  name: 'strzały próbne',
  type: 'arrows',
  power: 8,
  minLevel: 5,
  amount,
  durability: last,
  maxDurability: FULL_QUIVER,
  value: 70,
  ...extra,
})
const ring = (name: string, extra: Partial<ItemState> = {}): ItemState => ({
  name: `pierścień ${name}`,
  type: 'ring',
  power: 7,
  value: 50,
  ...extra,
})
const worn = { place: 'equipped' } as const
/** PHP bierze przedmioty w kolejności, w jakiej leżą na dysku; układa je od najstarszego. */
const inOrder = () => legacyRun('ALTER TABLE equipment ORDER BY id')

// --- sklepy ------------------------------------------------------------------------------------------
type Shop = 'weapons' | 'armor' | 'bows'
const legacyWare = (shop: Shop, name: string) =>
  shop === 'bows'
    ? legacyId('bows', `name='${name}'`)
    : legacyId('equipment', `status='S' AND name='${name}'`)
const modernWare = (name: string) => modernId(schema.itemCatalog, eq(schema.itemCatalog.name, name))

const purchases: [Shop, string, number, number, boolean][] = [
  ['weapons', 'Krótki miecz z miedzi', 1, 100, false],
  ['weapons', 'Krótki miecz z miedzi', 3, 300, false],
  ['weapons', 'Krótki miecz z miedzi', 3, 299, true],
  ['armor', 'Anima z miedzi', 2, 5000, false],
  ['armor', 'Mały puklerz z miedzi', 1, 5000, false],
  ['bows', 'Łuk ćwiczebny z leszczyny', 1, 5000, false],
  ['bows', 'Łuk ćwiczebny z leszczyny', 1, 10, true],
]
for (const [shop, name, amount, gold, refused] of purchases) {
  scenario({
    name: `sklep: ${name} × ${amount} za ${gold}`,
    state: { player: { gold } },
    legacy: async (player) => player.open(`${shop}.php?buy=${await legacyWare(shop, name)}`, { amount }),
    modern: async (player) => player.act('equipment.buy', { id: await modernWare(name), amount }),
    refused,
  })
}
scenario({
  name: 'sklep: drugi taki sam miecz trafia do stosu',
  state: { player: { gold: 5000 } },
  legacy: async (player) => {
    const url = `weapons.php?buy=${await legacyWare('weapons', 'Krótki miecz z miedzi')}`
    await player.open(url, { amount: 1 })
    return player.open(url, { amount: 2 })
  },
  modern: async (player) => {
    const id = await modernWare('Krótki miecz z miedzi')
    await player.act('equipment.buy', { id, amount: 1 })
    return player.act('equipment.buy', { id, amount: 2 })
  },
})
const PRACTICE_ARROWS = 'Strzały ćwiczebne'
for (const [unit, amount, gold, refused] of [
  ['quiver', 2, 260, false],
  ['quiver', 2, 259, true],
  ['arrow', 40, 160, false],
  ['arrow', 35, 1000, false],
  ['arrow', 40, 159, true],
] as const) {
  for (const spare of [[], [arrows(1, 12, { name: PRACTICE_ARROWS, power: 1, minLevel: 1, value: 98 })]]) {
    scenario({
      name: `strzały: ${amount} × ${unit} za ${gold}${spare.length ? ', dołożone do napoczętych' : ''}`,
      state: { player: { gold }, items: spare },
      legacy: async (player) =>
        player.open(`bows.php?arrows=${await legacyWare('bows', PRACTICE_ARROWS)}&step=buy`, {
          [unit === 'quiver' ? 'arrows1' : 'arrows2']: amount,
        }),
      modern: async (player) =>
        player.act('equipment.buyArrows', { id: await modernWare(PRACTICE_ARROWS), unit, amount }),
      refused,
    })
  }
}

const potion = (name: string, type: PotionState['type'], power: number, amount = 1): PotionState => ({
  name,
  type,
  effect: 'działa',
  power,
  amount,
})
const HEALING = 'bardzo słaba mikstura z Illani'
const MANA = 'mikstura z Nutari'
const stock =
  (amount: number): NonNullable<Scenario['before']> =>
  async () => {
    await legacyRun(`UPDATE potions SET amount=${amount} WHERE owner=0 AND status='S'`)
    await modernDb
      .update(schema.potionCatalog)
      .set({ stock: amount })
      .where(eq(schema.potionCatalog.sold, true))
  }
const potionsInShop: NonNullable<Scenario['extra']> = async () => {
  const [old] = await legacyRows<{ n: number }>(
    `SELECT amount AS n FROM potions WHERE owner=0 AND status='S' AND name='${MANA}'`,
  )
  const [ware] = await modernDb.select().from(schema.potionCatalog).where(eq(schema.potionCatalog.name, MANA))
  return { legacy: { zapas: old!.n }, modern: { zapas: ware!.stock } }
}
for (const [name, amount, gold, owned, refused] of [
  [HEALING, 1, 60, [], false],
  [HEALING, 3, 179, [], true],
  [MANA, 4, 1200, [], false],
  [MANA, 11, 100_000, [], true],
  [MANA, 2, 1200, [potion(MANA, 'mana', 100, 3)], false],
  [MANA, 2, 1200, [potion(MANA, 'mana', 130, 3)], false],
] as const) {
  scenario({
    name: `apteka: ${name} × ${amount} za ${gold}${owned.length ? `, do flakonu o mocy ${owned[0].power}` : ''}`,
    state: { player: { gold }, potions: [...owned] },
    serial: true,
    before: stock(10),
    legacy: async (player) =>
      player.open(
        `msklep.php?buy=${await legacyId('potions', `owner=0 AND status='S' AND name='${name}'`)}&step=buy`,
        { amount },
      ),
    modern: async (player) =>
      player.act('equipment.buyPotion', {
        id: await modernId(
          schema.potionCatalog,
          eq(schema.potionCatalog.name, name),
          eq(schema.potionCatalog.sold, true),
        ),
        amount,
      }),
    extra: potionsInShop,
    refused,
  })
}
const RING = 'pierścień nowicjusza szybkości'
for (const [left, gold, refused] of [
  [28, 500, false],
  [1, 1000, false],
  [0, 1000, true],
  [5, 499, true],
] as const) {
  scenario({
    name: `jubiler: pierścień za ${gold}, zapas ${left}`,
    state: { player: { gold } },
    serial: true,
    before: async () => {
      await legacyRun(`UPDATE rings SET amount=${left}`)
      await modernDb.update(schema.ringStock).set({ amount: left })
    },
    legacy: async (player) =>
      player.open(`jewellershop.php?buy=${await legacyId('rings', `name='${RING}'`)}`),
    modern: (player) => player.act('equipment.buyRing', { name: RING }),
    extra: async () => {
      const [old] = await legacyRows<{ n: number }>(`SELECT amount AS n FROM rings WHERE name='${RING}'`)
      const [ware] = await modernDb.select().from(schema.ringStock).where(eq(schema.ringStock.name, RING))
      return { legacy: { zapas: old!.n }, modern: { zapas: ware!.amount } }
    },
    refused,
  })
}

// --- kradzież ze sklepu --------------------------------------------------------------------------------
const THIEF: Partial<FullPlayer> = {
  class: 'rogue',
  level: 25,
  exp: 100,
  energy: 40,
  intelligence: 30,
  speed: 25.5,
  agility: 41.25,
  robbery: 12.5,
}
const armor = thing('armor', { agilityPenalty: 25, ...worn })
const legs = thing('legs', { agilityPenalty: -6, ...worn })
const thefts: [string, Shop, string, Partial<FullPlayer>, ItemState[]][] = [
  ['', 'weapons', 'Krótki miecz z miedzi', {}, []],
  ['w zbroi i nagolennikach', 'weapons', 'Krótki miecz z miedzi', {}, [armor, legs]],
  ['z pierścieniami', 'armor', 'Anima z miedzi', {}, [ring('siły', worn), ring('szybkości', worn)]],
  [
    'z tarczą i szybką bronią',
    'armor',
    'Anima z miedzi',
    {},
    [thing('shield', { agilityPenalty: 40, ...worn }), thing('weapon', { speedBonus: 60, ...worn })],
  ],
  ['z błogosławieństwem zręczności', 'bows', PRACTICE_ARROWS, { blessing: 'agility', blessingValue: 30 }, []],
  ['z błogosławieństwem życia', 'bows', PRACTICE_ARROWS, { blessing: 'hp', blessingValue: 30 }, []],
  ['przez martwego u płatnerza', 'armor', 'Anima z miedzi', { hp: 0 }, []],
]
for (const [label, shop, name, player, items] of thefts) {
  scenario({
    name: `kradzież ze sklepu ${label}`.trim(),
    state: { player: { ...THIEF, ...player }, items },
    trials: 400,
    legacy: async (thief) => thief.open(`${shop}.php?steal=${await legacyWare(shop, name)}`),
    modern: async (thief) => thief.act('equipment.steal', { id: await modernWare(name) }),
  })
}
for (const [label, player] of [
  ['bez energii', { energy: 1.4 }],
  ['martwy', { hp: 0 }],
] as const) {
  scenario({
    name: `kradzież ze sklepu, ${label}`,
    state: { player: { ...THIEF, ...player } },
    legacy: async (thief) =>
      thief.open(`weapons.php?steal=${await legacyWare('weapons', 'Krótki miecz z miedzi')}`),
    modern: async (thief) => thief.act('equipment.steal', { id: await modernWare('Krótki miecz z miedzi') }),
    refused: true,
  })
}

// --- zakładanie i zdejmowanie ------------------------------------------------------------------------------
interface Wearing {
  label: string
  items: ItemState[]
  player?: Partial<FullPlayer>
  spells?: string[]
  refused?: boolean
}
const wearing: Wearing[] = [
  { label: 'jedyny miecz', items: [thing('weapon')] },
  { label: 'miecz ze stosu', items: [thing('weapon', { amount: 3 })] },
  {
    label: 'miecz zamiast łuku; strzały zostają',
    items: [thing('weapon'), thing('bow', { twoHanded: true, ...worn }), arrows(1, 20, worn)],
  },
  {
    label: 'różdżka zamiast miecza, wojownik',
    items: [thing('staff', { durability: 1, maxDurability: 1 }), thing('weapon', worn)],
  },
  { label: 'szata zamiast zbroi, wojownik', items: [thing('cape'), thing('armor', worn)] },
  {
    label: 'tarcza do broni dwuręcznej',
    items: [thing('shield'), thing('weapon', { twoHanded: true, ...worn })],
  },
  {
    label: 'broń dwuręczna do tarczy',
    items: [thing('weapon', { twoHanded: true }), thing('shield', worn)],
  },
  { label: 'tarcza zamiast strzał', items: [thing('shield'), arrows(1, 20, worn), arrows(2, 10)] },
  { label: 'strzały bez łuku', items: [arrows(1, 35)] },
  { label: 'strzały z większego zapasu', items: [arrows(3, 12)] },
  { label: 'napoczęty kołczan', items: [arrows(1, 12)] },
  {
    label: 'inne strzały zamiast noszonych',
    items: [arrows(2, 12), arrows(1, 30, { name: 'strzały ogniste', ...worn })],
  },
  { label: 'takie same strzały zamiast noszonych', items: [arrows(2, 12), arrows(1, 5, worn)] },
  {
    label: 'miecz, a zdjęty wraca do stosu',
    items: [
      thing('weapon', { name: 'miecz stary', amount: 2 }),
      thing('weapon', { name: 'miecz stary', ...worn }),
    ],
  },
  { label: 'pierwszy pierścień', items: [ring('siły', { amount: 2 })] },
  { label: 'drugi pierścień', items: [ring('siły'), ring('szybkości', worn)] },
  { label: 'trzeci pierścień', items: [ring('siły'), ring('szybkości', worn), ring('siły woli', worn)] },
  { label: 'miecz zabójcy bogów bez bycia bohaterem', items: [thing('weapon', { name: 'Miecz Orodlinu' })] },
  { label: 'miecz na za wysoki poziom', items: [thing('weapon', { minLevel: 6 })], refused: true },
  {
    label: 'magiczny miecz, barbarzyńca',
    items: [thing('weapon', { magic: true })],
    player: { class: 'barbarian' },
    refused: true,
  },
  {
    label: 'pierścień, barbarzyńca',
    items: [ring('siły')],
    player: { class: 'barbarian' },
    refused: true,
  },
  {
    label: 'miecz przy czarze bojowym, mag',
    items: [thing('weapon')],
    player: { class: 'mage' },
    spells: ['Magiczny pocisk'],
    refused: true,
  },
  {
    label: 'miecz przy czarze bojowym, wojownik',
    items: [thing('weapon')],
    spells: ['Magiczny pocisk'],
  },
  { label: 'miecz, martwy', items: [thing('weapon')], player: { hp: 0 } },
]
for (const { label, items, player, spells = [], refused } of wearing) {
  scenario({
    name: `zakładanie: ${label}`,
    state: {
      player: { level: 5, ...player },
      items,
      spells: spells.map((name) => ({ name, equipped: true })),
    },
    serial: true,
    before: inOrder,
    legacy: async (someone) => someone.open(`equip.php?equip=${await legacyItem(someone.id)}`),
    modern: async (someone) => someone.act('equipment.equip', { id: await modernItem(someone.id) }),
    refused,
  })
}
for (const [label, items] of [
  ['miecz', [thing('weapon', worn)]],
  ['miecz do takiego samego', [thing('weapon', { repairCost: 10, ...worn }), thing('weapon')]],
  ['uszkodzony miecz', [thing('weapon', { durability: 3, ...worn }), thing('weapon')]],
  ['łuk, a kołczan zostaje', [thing('bow', { twoHanded: true, ...worn }), arrows(1, 20, worn)]],
  ['kołczan', [arrows(1, 20, worn), arrows(1, 20)]],
] as const) {
  scenario({
    name: `zdejmowanie: ${label}`,
    state: { items: [...items] },
    legacy: async (player) => player.open(`equip.php?schowaj=${await legacyItem(player.id, 'equipped')}`),
    modern: async (player) =>
      player.act('equipment.takeOff', { id: await modernItem(player.id, 'equipped') }),
  })
}
for (const [label, items, refused] of [
  ['z dużego zapasu', [arrows(1, 20, worn), arrows(3, 12)], false],
  ['z resztki', [arrows(1, 20, worn), arrows(1, 4)], false],
  ['do pełna z resztki', [arrows(1, 20, worn), arrows(1, 15)], false],
  ['pełny kołczan', [arrows(1, 35, worn), arrows(1, 15)], true],
  ['nie takie strzały', [arrows(1, 20, worn), arrows(1, 15, { power: 9 })], true],
  ['strzały innej wartości', [arrows(1, 20, worn), arrows(1, 15, { value: 1 })], true],
] as const) {
  scenario({
    name: `kołczan: ${label}`,
    state: { items: [...items] },
    legacy: async (player) => player.open(`equip.php?fill=${await legacyItem(player.id, 'equipped')}`),
    modern: (player) => player.act('equipment.fillQuiver'),
    refused,
  })
}

// --- naprawa ---------------------------------------------------------------------------------------------
const damaged = { durability: 7 }
for (const [label, items, gold, place, refused] of [
  ['noszonej broni', [thing('weapon', { ...damaged, ...worn })], 30, 'equipped', false],
  ['jednej sztuki z plecaka', [thing('weapon', { ...damaged, amount: 3 })], 100, 'backpack', false],
  ['do sprawnych', [thing('armor', damaged), thing('armor', { amount: 2 })], 100, 'backpack', false],
  [
    'do sprawnych o innym koszcie naprawy',
    [thing('armor', { ...damaged, repairCost: 10 }), thing('armor', { amount: 2 })],
    100,
    'backpack',
    false,
  ],
  ['wzmocnionej z plecaka', [thing('legs', { ...damaged, reinforced: true })], 100, 'backpack', false],
  [
    'wzmocnionej noszonej',
    [thing('legs', { ...damaged, reinforced: true, ...worn })],
    100,
    'equipped',
    false,
  ],
  ['bez złota', [thing('weapon', damaged)], 29, 'backpack', true],
  ['sprawnej broni', [thing('weapon')], 100, 'backpack', true],
  ['strzał', [arrows(1, 3)], 100, 'backpack', true],
] as const) {
  scenario({
    name: `naprawa ${label}`,
    state: { player: { gold }, items: [...items] },
    legacy: async (player) => player.open(`equip.php?napraw=${await legacyItem(player.id, place)}`),
    modern: async (player) => player.act('equipment.repair', { id: await modernItem(player.id, place) }),
    refused,
  })
}
const OUTFIT = [
  thing('weapon', { ...damaged, ...worn, repairCost: 30 }),
  thing('armor', { ...damaged, ...worn, repairCost: 50 }),
  thing('helmet', { ...worn, repairCost: 70 }),
  thing('legs', { ...damaged, ...worn, repairCost: 5 }),
  ring('siły', worn),
]
for (const [gold, refused] of [
  [85, false],
  [84, false],
  [80, false],
  [40, false],
  [29, true],
] as const) {
  scenario({
    name: `naprawa całego rynsztunku za ${gold}`,
    state: { player: { gold }, items: OUTFIT },
    serial: true,
    before: inOrder,
    legacy: (player) => player.open('equip.php?napraw_uzywane'),
    modern: (player) => player.act('equipment.repairWorn'),
    refused,
  })
}

// --- sprzedaż ----------------------------------------------------------------------------------------------
for (const [label, item] of [
  ['stos broni', thing('weapon', { amount: 3 })],
  ['uszkodzona zbroja', thing('armor', damaged)],
  ['strzały', arrows(3, 12)],
  ['garść tanich strzał', arrows(1, 1, { value: 1 })],
  ['pierścienie', ring('siły', { amount: 4 })],
] as const) {
  scenario({
    name: `sprzedaż: ${label}`,
    state: { items: [item] },
    legacy: async (player) => player.open(`equip.php?sell=${await legacyItem(player.id)}`),
    modern: async (player) => player.act('equipment.sell', { id: await modernItem(player.id) }),
  })
}
const JUNK = [
  thing('weapon', { amount: 3 }),
  thing('weapon', { name: 'miecz zepsuty', ...damaged }),
  thing('weapon', { name: 'miecz noszony', ...worn }),
  thing('bow', { value: 77 }),
  thing('armor'),
  arrows(3, 12),
  arrows(1, 3, { name: 'strzały ogniste', value: 9 }),
  ring('siły', { amount: 2 }),
  ring('szybkości'),
]
for (const [letter, group, refused] of [
  ['W', 'weapons', false],
  ['R', 'arrows', false],
  ['A', 'armors', false],
  ['I', 'rings', false],
  ['H', 'helmets', true],
] as const) {
  scenario({
    name: `sprzedaż wszystkiego: ${group}`,
    state: { items: JUNK },
    legacy: (player) => player.open(`equip.php?sprzedaj=${letter}`),
    modern: (player) => player.act('equipment.sellGroup', { group }),
    refused,
  })
}

// --- mikstury ------------------------------------------------------------------------------------------------
const legacyPotion = (owner: number) => legacyId('potions', `owner=${owner} AND status='K'`)
const modernPotion = (owner: number) => modernId(schema.potions, eq(schema.potions.ownerId, owner))
const FLASKS = [
  potion('silna mikstura z Nutari (S)', 'mana', 260, 3),
  potion('bardzo silna trucizna z Dynallca (K)', 'poison', 40, 2),
  potion('mikstura wskrzeszenia', 'antidote', 100, 1),
  potion('nalewka babuni', 'healing', 100, 2),
]
scenario({
  name: 'sprzedaż wszystkich mikstur',
  state: { potions: FLASKS },
  legacy: (player) => player.open('equip.php?sell_allpotion'),
  modern: (player) => player.act('equipment.sellAllPotions'),
})
scenario({
  name: 'sprzedaż wszystkich mikstur, gdy żadnej nie ma',
  state: {},
  legacy: (player) => player.open('equip.php?sell_allpotion'),
  modern: (player) => player.act('equipment.sellAllPotions'),
  refused: true,
})
for (const flask of FLASKS) {
  scenario({
    name: `sprzedaż jednej: ${flask.name}`,
    state: { potions: [flask] },
    legacy: async (player) => player.open(`equip.php?sell_potion=${await legacyPotion(player.id)}`),
    modern: async (player) => player.act('equipment.sellPotion', { id: await modernPotion(player.id) }),
  })
}

const HURT: Partial<FullPlayer> = { hp: 10, maxHp: 100, mana: 3, intelligence: 40, willpower: 25.5 }
const cape = thing('cape', { power: 15, ...worn })
const mindRing = ring('ucznia inteligencji', { power: 30, ...worn })
interface Drinking {
  label: string
  flask: PotionState
  times?: number
  player?: Partial<FullPlayer>
  items?: ItemState[]
  refused?: boolean
}
const drinking: Drinking[] = [
  { label: 'lecznicza', flask: potion('mikstura z Illani', 'healing', 50, 2) },
  { label: 'lecznicza do pełna', flask: potion('mikstura z Illani', 'healing', 200) },
  {
    label: 'lecznicza na zdrowego',
    flask: potion('mikstura z Illani', 'healing', 50, 2),
    player: { hp: 100 },
  },
  {
    label: 'lecznicza przy życiu ponad miarę',
    flask: potion('mikstura z Illani', 'healing', 50),
    player: { hp: 130 },
  },
  {
    label: 'lecznicza, martwy',
    flask: potion('mikstura z Illani', 'healing', 50),
    player: { hp: 0 },
    refused: true,
  },
  {
    label: 'pięć leczniczych, choć starczą dwie',
    flask: potion('mikstura z Illani', 'healing', 50, 7),
    times: 5,
  },
  { label: 'za dużo naraz', flask: potion('mikstura z Illani', 'healing', 50, 2), times: 3, refused: true },
  { label: 'many', flask: potion('mikstura z Nutari', 'mana', 20, 2) },
  { label: 'many do pełna', flask: potion('mikstura z Nutari', 'mana', 100, 2) },
  {
    label: 'many na pełną',
    flask: potion('mikstura z Nutari', 'mana', 100),
    player: { mana: 66 },
    refused: true,
  },
  { label: 'many przy nadmiarze', flask: potion('mikstura z Nutari', 'mana', 100), player: { mana: 90 } },
  { label: 'pięć many, ułamkowa pełnia', flask: potion('mikstura z Nutari', 'mana', 30, 7), times: 5 },
  {
    label: 'pięć many, pełnia okrągła',
    flask: potion('mikstura z Nutari', 'mana', 30, 7),
    times: 5,
    player: { willpower: 25 },
  },
  { label: 'many, wojownik w szacie', flask: potion('mikstura z Nutari', 'mana', 100), items: [cape] },
  {
    label: 'many, mag w szacie i z pierścieniem',
    flask: potion('mikstura z Nutari', 'mana', 500),
    player: { class: 'mage' },
    items: [cape, mindRing],
  },
  { label: 'antidotum', flask: potion('antidotum na truciznę z Nutari', 'antidote', 100, 2) },
  { label: 'antidotum bez mocy', flask: potion('antidotum na truciznę z Dynallca', 'antidote', 0) },
  { label: 'wskrzeszenie', flask: potion('mikstura wskrzeszenia', 'antidote', 100) },
]
for (const { label, flask, times = 1, player, items = [], refused } of drinking) {
  scenario({
    name: `picie: ${label}`,
    state: { player: { ...HURT, ...player }, items, potions: [flask] },
    legacy: async (someone) => {
      const id = await legacyPotion(someone.id)
      return times === 1
        ? someone.open(`equip.php?wypij=${id}`)
        : someone.open('equip.php?wypijwiele', { potion: id, ile: times })
    },
    modern: async (someone) =>
      someone.act('equipment.drink', { id: await modernPotion(someone.id), amount: times }),
    refused,
  })
}
for (const [label, flask, times] of [
  ['jedna lecznicza', potion('mikstura z Illani (K)', 'healing', 50, 2), 1],
  ['trzydzieści leczniczych', potion('mikstura z Illani (K)', 'healing', 7, 40), 30],
  ['dziesięć many', potion('mikstura z Nutari (K)', 'mana', 15, 40), 10],
  ['antidotum', potion('antidotum na truciznę z Illani (K)', 'antidote', 60, 2), 1],
] as const) {
  scenario({
    name: `picie wadliwych: ${label}`,
    state: { player: HURT, potions: [flask] },
    trials: 400,
    legacy: async (player) => {
      const id = await legacyPotion(player.id)
      return times === 1
        ? player.open(`equip.php?wypij=${id}`)
        : player.open('equip.php?wypijwiele', { potion: id, ile: times })
    },
    modern: async (player) =>
      player.act('equipment.drink', { id: await modernPotion(player.id), amount: times }),
  })
}

// --- trucizny --------------------------------------------------------------------------------------------------
const sword = (minLevel: number, extra: Partial<ItemState> = {}) => thing('weapon', { minLevel, ...extra })
const poisoned = { name: 'Zatruty weapon próbny', poison: 80, poisonKind: 'dynallca' } as const
const poisonings: [string, string, number, ItemState[], boolean][] = [
  ['miecz', 'słaba trucizna z Dynallca', 80, [sword(15)], false],
  ['miecz, moc ponad miarę poziomu', 'słaba trucizna z Dynallca', 200, [sword(15)], false],
  [
    'jeden z kilku wzmocnionych mieczy dwuręcznych',
    'słaba trucizna z Dynallca',
    80,
    [sword(15, { amount: 3, twoHanded: true, reinforced: true })],
    false,
  ],
  [
    'miecz, dołożony do zatrutych o innej wartości',
    'słaba trucizna z Dynallca',
    80,
    [sword(15), sword(15, { ...poisoned, value: 1 })],
    false,
  ],
  ['kołczan z zapasu', 'trucizna z Illani', 41, [arrows(3, 12, { minLevel: 25 })], false],
  ['napoczęty kołczan', 'trucizna z Illani', 41, [arrows(1, 12, { minLevel: 25 })], false],
  [
    'kołczan, dołożony do zatrutych',
    'trucizna z Illani',
    41,
    [
      arrows(2, 12, { minLevel: 25 }),
      arrows(1, 5, {
        minLevel: 25,
        name: 'Zatruty strzały próbne',
        poison: 10,
        poisonKind: 'illani',
        value: 1,
      }),
    ],
    false,
  ],
  ['strzały słabą trucizną', 'bardzo słaba trucizna z Nutari', 2, [arrows(1, 35)], false],
  ['za słaby miecz', 'słaba trucizna z Dynallca', 80, [sword(14)], true],
  ['tarcza', 'słaba trucizna z Dynallca', 80, [thing('shield', { minLevel: 15 })], true],
]
for (const [name, level] of [
  ['bardzo słaba trucizna z Nutari', 5],
  ['trucizna z Dynallca', 30],
  ['silna trucizna z Dynallca', 50],
  ['bardzo silna trucizna z Dynallca', 70],
  ['trucizna z Nutari', 25],
  ['silna trucizna z Illani', 40],
  ['bardzo silna trucizna z Illani', 40],
] as const) {
  poisonings.push([`miecz poziomu ${level} (${name})`, name, 60, [sword(level)], false])
  poisonings.push([`miecz poziomu ${level - 1} (${name})`, name, 60, [sword(level - 1)], true])
}
for (const [label, name, power, items, refused] of poisonings) {
  scenario({
    name: `zatruwanie: ${label}`,
    state: { items, potions: [potion(name, 'poison', power, 2)] },
    legacy: async (player) =>
      player.open(`equip.php?poison=${await legacyPotion(player.id)}&step=poison`, {
        weapon: await legacyItem(player.id),
      }),
    modern: async (player) =>
      player.act('equipment.poison', {
        potionId: await modernPotion(player.id),
        itemId: await modernItem(player.id),
      }),
    refused,
  })
}
for (const [label, item] of [
  ['miecze', sword(15, { amount: 2 })],
  ['strzały', arrows(2, 12, { minLevel: 15 })],
] as const) {
  scenario({
    name: `zatruwanie wadliwą trucizną: ${label}`,
    state: { items: [item], potions: [potion('słaba trucizna z Nutari (K)', 'poison', 60, 2)] },
    trials: 400,
    legacy: async (player) =>
      player.open(`equip.php?poison=${await legacyPotion(player.id)}&step=poison`, {
        weapon: await legacyItem(player.id),
      }),
    modern: async (player) =>
      player.act('equipment.poison', {
        potionId: await modernPotion(player.id),
        itemId: await modernItem(player.id),
      }),
  })
}

// --- odpoczynek --------------------------------------------------------------------------------------------------
const mage: CharacterClass = 'mage'
const WEARY: Partial<FullPlayer> = { level: 3, mana: 10, energy: 5, intelligence: 40, willpower: 25.5 }
for (const [label, player, items, times, refused] of [
  ['raz', {}, [], 1, false],
  ['trzy razy', {}, [], 3, false],
  ['do pełna', {}, [], 4, false],
  ['ponad potrzebę', {}, [], 20, false],
  ['przy pełnej manie', { mana: 66 }, [], 2, false],
  ['przy nadmiarze many', { mana: 90 }, [], 2, false],
  ['wojownik z pierścieniem siły', {}, [ring('siły', worn)], 40, false],
  ['mag z pierścieniem inteligencji', { class: mage }, [mindRing], 40, false],
  ['mag z pierścieniami w szacie', { class: mage }, [mindRing, ring('siły', worn), cape], 40, false],
  ['wojownik w szacie', {}, [cape], 40, false],
  ['za ostatnią energię', { energy: 0.2 }, [], 2, false],
  ['prawie za ostatnią energię', { energy: 0.3 }, [], 3, true],
  ['bez energii', { energy: 0.1 }, [], 2, true],
  ['martwy', { hp: 0 }, [], 2, true],
] as const) {
  scenario({
    name: `odpoczynek ${label}`,
    state: { player: { ...WEARY, ...player }, items: [...items] },
    legacy: (someone) => someone.open('rest.php?akcja=all', { amount: times }),
    modern: (someone) => someone.act('equipment.rest', { times }),
    refused,
  })
}
/** Strona odpoczynku podpowiada, ile many brakuje i ile razy odpocząć. */
const suggestion: NonNullable<Scenario['extra']> = async ({ legacy, modern }) => {
  const page = await legacy.open('rest.php')
  const [missing, perRest] = [...page.matchAll(/<b>(\d+)<\/b>/g)].map((match) => Number(match[1]))
  const times = Number(page.match(/name="amount" value="(\d+)"/)?.[1])
  const info = (await modern.ask('equipment.restInfo')).data as Record<string, number>
  return {
    legacy: { brakuje: missing!, przybywa: perRest!, podpowiedź: times },
    modern: { brakuje: info.missing!, przybywa: info.perRest!, podpowiedź: info.suggested! },
  }
}
for (const [label, player, items] of [
  ['wojownika', WEARY, []],
  ['maga', { ...WEARY, class: mage }, [mindRing, cape]],
] as const) {
  scenario({
    name: `odpoczynek: podpowiedź dla ${label}`,
    state: { player, items: [...items] },
    legacy: (someone) => someone.open('rest.php?akcja=all', { amount: 1 }),
    modern: (someone) => someone.act('equipment.rest', { times: 1 }),
    extra: suggestion,
  })
}
