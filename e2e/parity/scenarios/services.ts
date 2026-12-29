import type { ItemType } from '@orodlin/shared'
import { eq } from 'drizzle-orm'
import { legacyId, legacyItem, modernId, modernItem } from '../ids.ts'
import { legacyRun } from '../legacy.ts'
import { modernDb, schema } from '../modern.ts'
import { type Pair, scenario } from '../scenario.ts'
import { FULL_QUIVER, type FullPlayer, type ItemState } from '../state.ts'

/** Usługi miejskie: magiczna wieża, księga czarów, świątynia, szpital i schronisko. */

const legacySpell = (owner: number, name: string) => legacyId('czary', `gracz=${owner} AND nazwa='${name}'`)
const modernSpell = (name: string) => modernId(schema.spells, eq(schema.spells.name, name))

// --- magiczna wieża ------------------------------------------------------------------------------------
type Customer = Partial<FullPlayer>
const mage = { class: 'mage', level: 20, gold: 10_000_000, magic: 60 } as const satisfies Customer

const spellPurchases: [string, string, Customer, string[], boolean][] = [
  ['pierwszy czar bojowy', 'Kamienny pocisk', { ...mage, level: 1, gold: 500 }, [], false],
  ['czar obronny', 'Ochrona', mage, [], false],
  ['czar, na który nie stać', 'Kamienny pocisk', { ...mage, gold: 499 }, [], true],
  ['czar ponad poziom', 'Ognista strzała', mage, [], true],
  ['czar już znany', 'Pomoc', mage, ['Pomoc'], true],
  ['wojownik i czar bojowy', 'Kamienny pocisk', { ...mage, class: 'warrior' }, [], true],
  ['wojownik i czar użytkowy', 'Utwardzenie przedmiotu', { ...mage, class: 'warrior' }, [], false],
]
for (const [label, name, player, known, refused] of spellPurchases) {
  scenario({
    name: `wieża: ${label}`,
    state: { player, spells: known.map((spell) => ({ name: spell })) },
    legacy: async (hero) => hero.open(`wieza.php?buy=${await legacySpell(0, name)}&type=S`),
    modern: async (hero) => hero.act('magic.tower.buySpell', { id: await modernSpell(name) }),
    refused,
  })
}

const legacyWare = (name: string) => legacyId('mage_items', `name='${name}'`)
const modernWare = (name: string) => modernId(schema.itemCatalog, eq(schema.itemCatalog.name, name))
const warePurchases: [string, string, Customer, number, boolean][] = [
  ['różdżka', 'elfia różdżka', mage, 1, false],
  ['szata', 'szata adepta', mage, 1, false],
  ['dwie takie same szaty', 'elfie szaty', mage, 2, false],
  ['szata, na którą nie stać', 'elfie szaty', { ...mage, gold: 999 }, 1, true],
  ['różdżka ponad poziom', 'różdżka magii', mage, 1, true],
  ['wojownik i różdżka', 'elfia różdżka', { ...mage, class: 'warrior' }, 1, true],
]
for (const [label, name, player, times, refused] of warePurchases) {
  scenario({
    name: `wieża: ${label}`,
    state: { player },
    legacy: async (hero) => {
      const url = `wieza.php?buy=${await legacyWare(name)}&type=I`
      for (let i = 0; i < times; i++) await hero.open(url)
    },
    modern: async (hero) => {
      const id = await modernWare(name)
      for (let i = 0; i < times; i++) await hero.act('magic.tower.buyItem', { id })
    },
    refused,
  })
}

// --- księga czarów: czary bojowe i obronne ----------------------------------------------------------------
const weapon: ItemState = {
  name: 'miecz próbny',
  type: 'weapon',
  power: 10,
  durability: 40,
  maxDurability: 40,
  place: 'equipped',
}
const book = [
  { name: 'Kamienny pocisk', equipped: true },
  { name: 'Ognisty pocisk' },
  { name: 'Pomoc', equipped: true },
  { name: 'Skóra z drewna' },
  { name: 'Błyskawica' },
]
const activations: [string, string, Customer, ItemState[], boolean][] = [
  ['czar bojowy zastępuje poprzedni', 'Ognisty pocisk', mage, [], false],
  ['czar obronny zastępuje poprzedni', 'Skóra z drewna', mage, [], false],
  ['czar obronny z bronią w ręku', 'Skóra z drewna', mage, [weapon], false],
  ['czar bojowy z bronią w ręku', 'Ognisty pocisk', mage, [weapon], true],
  ['czar bojowy z łukiem w ręku', 'Ognisty pocisk', mage, [{ ...weapon, type: 'bow' }], true],
  ['czar ponad poziom', 'Błyskawica', mage, [], true],
  ['wojownik nie czaruje', 'Ognisty pocisk', { ...mage, class: 'warrior' }, [], true],
]
for (const [label, name, player, items, refused] of activations) {
  scenario({
    name: `księga: ${label}`,
    state: { player, items, spells: book },
    legacy: async (hero) => hero.open(`czary.php?naucz=${await legacySpell(hero.id, name)}`),
    modern: async (hero) => hero.act('magic.spellbook.activate', { spellId: await modernSpell(name) }),
    refused,
  })
}
scenario({
  name: 'księga: wyłączenie czaru',
  state: { player: mage, spells: book },
  legacy: async (hero) => hero.open(`czary.php?deakt=${await legacySpell(hero.id, 'Pomoc')}`),
  modern: async (hero) => hero.act('magic.spellbook.deactivate', { spellId: await modernSpell('Pomoc') }),
})

// --- księga czarów: zaklinanie przedmiotów -----------------------------------------------------------------
const HARDEN = 'Utwardzenie przedmiotu'
const IMPROVE = 'Ulepszenie przedmiotu'
const ENCHANT = 'Umagicznienie przedmiotu'
const thing = (type: ItemType, extra: Partial<ItemState> = {}): ItemState => ({
  name: `${type} próbny`,
  type,
  power: 12,
  minLevel: 10,
  agilityPenalty: type === 'armor' || type === 'legs' ? 4 : 0,
  speedBonus: type === 'bow' ? 3 : 0,
  durability: 40,
  maxDurability: 45,
  repairCost: 30,
  value: 101,
  ...extra,
})
interface Casting {
  label: string
  spell: string
  items: ItemState[]
  player?: Customer
  trials?: number
  refused?: boolean
}
/** Mistrzowi czar udaje się zawsze: umiejętność przewyższa każdy rzut. */
const master: Customer = { ...mage, magic: 200, mana: 100, energy: 100 }
/** Temu udaje się mniej więcej co drugi czar. */
const adept: Customer = { ...master, magic: 70 }

const castings: Casting[] = [
  ...(['weapon', 'bow', 'armor', 'helmet', 'shield', 'legs'] as const).map((type) => ({
    label: `utwardzenie: ${type}`,
    spell: HARDEN,
    items: [thing(type)],
  })),
  ...(['weapon', 'armor', 'helmet', 'shield', 'legs'] as const).map((type) => ({
    label: `ulepszenie: ${type}`,
    spell: IMPROVE,
    items: [thing(type)],
  })),
  ...(['bow', 'armor', 'legs'] as const).map((type) => ({
    label: `umagicznienie: ${type}`,
    spell: ENCHANT,
    items: [thing(type)],
  })),
  {
    label: 'premia do zręczności rośnie',
    spell: ENCHANT,
    items: [thing('armor', { agilityPenalty: -4 })],
  },
  { label: 'zbyt prosta zbroja', spell: ENCHANT, items: [thing('armor', { minLevel: 1 })] },
  { label: 'granica premii', spell: IMPROVE, items: [thing('helmet', { minLevel: 1 })] },
  {
    label: 'sztuka ze stosu, wzmocniona i dwuręczna',
    spell: IMPROVE,
    items: [thing('weapon', { amount: 3, reinforced: true, twoHanded: true })],
  },
  {
    label: 'zatruta broń',
    spell: HARDEN,
    items: [thing('weapon', { poison: 5, poisonKind: 'nutari' })],
  },
  {
    label: 'stos takich samych magicznych',
    spell: HARDEN,
    items: [
      thing('helmet', { amount: 2 }),
      thing('helmet', {
        name: 'Magiczny helmet próbny',
        magic: true,
        durability: 80,
        maxDurability: 85,
        value: 7,
      }),
    ],
  },
  {
    label: 'magiczne o innym koszcie naprawy',
    spell: HARDEN,
    items: [
      thing('helmet'),
      thing('helmet', {
        name: 'Magiczny helmet próbny',
        magic: true,
        durability: 80,
        maxDurability: 85,
        repairCost: 31,
      }),
    ],
  },
  {
    label: 'pełne kołczany',
    spell: IMPROVE,
    items: [thing('arrows', { amount: 3, durability: FULL_QUIVER, maxDurability: FULL_QUIVER })],
  },
  {
    label: 'kołczany, z których jeden napoczęto',
    spell: IMPROVE,
    items: [thing('arrows', { amount: 3, durability: 20, maxDurability: FULL_QUIVER })],
  },
  {
    label: 'jedyny, napoczęty kołczan',
    spell: IMPROVE,
    items: [thing('arrows', { amount: 1, durability: 20, maxDurability: FULL_QUIVER })],
  },
  {
    label: 'błogosławieństwo',
    spell: HARDEN,
    items: [thing('helmet')],
    player: { ...master, blessing: 'magic', blessingValue: 50 },
  },
  { label: 'awans', spell: HARDEN, items: [thing('helmet')], player: { ...master, level: 5, exp: 3500 } },
  { label: 'ryzykowne utwardzenie', spell: HARDEN, items: [thing('weapon')], player: adept, trials: 300 },
  {
    label: 'ryzykowne ulepszenie stosu',
    spell: IMPROVE,
    items: [thing('shield', { amount: 2 })],
    player: adept,
    trials: 300,
  },
  {
    label: 'umagicznienie nieodpowiedniej rzeczy',
    spell: ENCHANT,
    items: [thing('weapon')],
    player: { ...adept, magic: 80 },
    trials: 300,
  },
  { label: 'mistrz i nieodpowiednia rzecz', spell: ENCHANT, items: [thing('weapon')], refused: true },
  { label: 'utwardzenie strzał', spell: HARDEN, items: [thing('arrows')], refused: true },
  { label: 'ulepszenie łuku', spell: IMPROVE, items: [thing('bow')], refused: true },
  { label: 'różdżka', spell: IMPROVE, items: [thing('staff')], refused: true },
  { label: 'rzecz już magiczna', spell: IMPROVE, items: [thing('weapon', { magic: true })], refused: true },
  {
    label: 'brak energii',
    spell: IMPROVE,
    items: [thing('weapon')],
    player: { ...master, energy: 9.99 },
    refused: true,
  },
  {
    label: 'brak many',
    spell: IMPROVE,
    items: [thing('weapon')],
    player: { ...master, mana: 9 },
    refused: true,
  },
  {
    label: 'dokładnie tyle energii i many',
    spell: IMPROVE,
    items: [thing('weapon')],
    player: { ...master, energy: 10, mana: 10 },
  },
  {
    label: 'za niski poziom',
    spell: IMPROVE,
    items: [thing('weapon')],
    player: { ...master, level: 9 },
    refused: true,
  },
  {
    label: 'wojownik',
    spell: IMPROVE,
    items: [thing('weapon')],
    player: { ...master, class: 'warrior' },
    refused: true,
  },
]
for (const { label, spell, items, player = master, trials, refused } of castings) {
  scenario({
    name: `zaklinanie: ${label}`,
    state: { player, items, spells: [{ name: spell }] },
    trials,
    legacy: async (hero) =>
      hero.open(`czary.php?cast=${await legacySpell(hero.id, spell)}&step=items`, {
        item: await legacyItem(hero.id, 'backpack', items[0]!.name),
        spell,
      }),
    modern: async (hero) =>
      hero.act('magic.spellbook.cast', {
        spellId: await modernSpell(spell),
        itemId: await modernItem(hero.id, 'backpack', items[0]!.name),
      }),
    refused,
  })
}

// --- świątynia ---------------------------------------------------------------------------------------------
/** Numery łask bogów w formularzu PHP. */
const FAVOURS = [
  'agility',
  'strength',
  'intelligence',
  'willpower',
  'speed',
  'endurance',
  'hp',
  'smithing',
  'alchemy',
  'fletching',
  'attack',
  'shooting',
  'dodge',
  'magic',
  'breeding',
  'mining',
  'lumberjacking',
  'herbalism',
  'jewelling',
  'smelting',
] as const
type Favour = (typeof FAVOURS)[number]
const GODS = {
  tartus: ['strength', 'intelligence', 'attack', 'magic', 'smelting'],
  anea: ['agility', 'willpower', 'dodge', 'magic'],
  meltis: ['strength', 'endurance', 'mining', 'lumberjacking', 'herbalism'],
  dintel: ['willpower', 'hp', 'alchemy', 'breeding', 'herbalism'],
  yala: ['strength', 'intelligence', 'smithing', 'fletching', 'jewelling'],
  unrod: ['agility', 'endurance', 'fletching', 'shooting'],
  luzubal: ['intelligence', 'speed', 'attack', 'shooting'],
  gulgard: ['willpower', 'endurance', 'smithing', 'mining', 'smelting'],
  artis: ['agility', 'speed', 'alchemy', 'jewelling'],
  veldorn: ['intelligence', 'endurance', 'attack', 'dodge'],
} as const satisfies Record<string, readonly Favour[]>
const RACES = ['human', 'elf', 'dwarf', 'hobbit', 'lizardman', 'gnome'] as const
const PRAYERS = { prayer: 1, orison: 2, psalm: 4, adoration: 6 }

const believer: Customer = { level: 25, faith: 500, energy: 50, deity: 'tartus' }
const pray = (player: Customer, blessing: Favour, prayer: keyof typeof PRAYERS) => ({
  state: { player },
  legacy: (hero: Pair['legacy']) =>
    hero.open('temple.php?view=prayer', { pray: FAVOURS.indexOf(blessing), praytype: PRAYERS[prayer] }),
  modern: (hero: Pair['modern']) => hero.act('temple.pray', { blessing, prayer }),
})
// Każda łaska każdego boga, a przy okazji każda rasa: cena modlitwy zależy od jednego i drugiego.
for (const [index, deity] of (Object.keys(GODS) as (keyof typeof GODS)[]).entries()) {
  for (const [place, blessing] of GODS[deity].entries()) {
    const race = RACES[(index + place) % RACES.length]!
    scenario({
      name: `modlitwa: ${deity}, ${blessing}, ${race}`,
      ...pray({ ...believer, deity, race }, blessing, 'psalm'),
      trials: 60,
    })
  }
}
for (const race of RACES) {
  for (const blessing of GODS.dintel) {
    scenario({
      name: `cena modlitwy: ${race}, ${blessing}`,
      ...pray({ ...believer, deity: 'dintel', race }, blessing, 'adoration'),
      trials: 40,
    })
  }
}
const prayers: [string, Customer, Favour, keyof typeof PRAYERS, number, boolean][] = [
  ['początkujący prosi o umiejętność', { ...believer, level: 1 }, 'attack', 'prayer', 100, false],
  [
    'początkujący prosi o więcej życia',
    { ...believer, level: 5, deity: 'dintel' },
    'hp',
    'prayer',
    100,
    false,
  ],
  ['los modlitwy', believer, 'strength', 'orison', 600, false],
  [
    'ostatnie Punkty Wiary i energia',
    { ...believer, faith: 10, energy: 6 },
    'strength',
    'adoration',
    60,
    false,
  ],
  ['za mało wiary', { ...believer, faith: 9 }, 'strength', 'prayer', 1, true],
  ['za mało energii', { ...believer, energy: 5.99 }, 'strength', 'adoration', 1, true],
  [
    'już pobłogosławiony',
    { ...believer, blessing: 'strength', blessingValue: 3 },
    'strength',
    'prayer',
    1,
    true,
  ],
  ['łaska innego boga', believer, 'agility', 'prayer', 1, true],
  ['ateista', { ...believer, deity: null }, 'strength', 'prayer', 1, true],
  ['martwy', { ...believer, hp: 0 }, 'strength', 'prayer', 1, true],
]
for (const [label, player, blessing, prayer, trials, refused] of prayers) {
  scenario({ name: `modlitwa: ${label}`, ...pray(player, blessing, prayer), trials, refused })
}

const strengthenings: [string, Customer, Favour, boolean][] = [
  ['cecha', { faith: 100 }, 'strength', false],
  ['wytrzymałość daje i życie', { deity: 'meltis' }, 'endurance', false],
  ['punkty życia', { deity: 'dintel' }, 'hp', false],
  ['umiejętność', { faith: 300 }, 'attack', false],
  ['hutnictwo mimo błogosławieństwa', { blessing: 'strength', blessingValue: 5 }, 'smelting', false],
  ['za mało wiary na cechę', { faith: 99 }, 'strength', true],
  ['za mało wiary na umiejętność', { faith: 299 }, 'attack', true],
  ['łaska innego boga', {}, 'agility', true],
]
for (const [label, player, blessing, refused] of strengthenings) {
  scenario({
    name: `trwała premia: ${label}`,
    state: { player: { ...believer, ...player } },
    legacy: (hero) => hero.open('temple.php?view=prayer', { pray: FAVOURS.indexOf(blessing), praytype: 0 }),
    modern: (hero) => hero.act('temple.strengthen', { blessing }),
    refused,
  })
}

const services: [string, Customer, number, boolean][] = [
  ['jeden punkt', {}, 1, false],
  ['cała energia', { energy: 7.5 }, 15, false],
  ['za mało energii', { energy: 7.49 }, 15, true],
  ['ateista', { deity: null }, 1, true],
  ['martwy', { hp: 0 }, 1, true],
]
for (const [label, player, faith, refused] of services) {
  scenario({
    name: `służba w świątyni: ${label}`,
    state: { player: { ...believer, ...player } },
    legacy: (hero) => hero.open('temple.php?view=service', { rep: faith }),
    modern: (hero) => hero.act('temple.serve', { faith }),
    refused,
  })
}

// --- szpital -----------------------------------------------------------------------------------------------
const wounded: Customer = { hp: 13, maxHp: 100, level: 7, gold: 1000 }
const treatments: [string, Customer, number | 'all', boolean][] = [
  ['pełne leczenie', wounded, 'all', false],
  ['pełne leczenie za ostatni grosz', { ...wounded, gold: 261 }, 'all', false],
  ['pełne leczenie, na które nie stać', { ...wounded, gold: 260 }, 'all', true],
  ['część ran', wounded, 20, false],
  ['reszta ran', wounded, 87, false],
  ['więcej niż ran', wounded, 88, true],
  ['część ran, na którą nie stać', { ...wounded, gold: 59 }, 20, true],
  ['martwego się nie leczy', { ...wounded, hp: 0 }, 'all', true],
]
const legacyHeal = (hero: Pair['legacy'], points: number | 'all') =>
  points === 'all'
    ? hero.open('hospital.php?action=heal')
    : hero.open('hospital.php?action=pheal', { amount: points })
const modernHeal = (hero: Pair['modern'], points: number | 'all') =>
  points === 'all' ? hero.act('combat.hospital.healAll') : hero.act('combat.hospital.heal', { points })
for (const [label, player, points, refused] of treatments) {
  scenario({
    name: `szpital: ${label}`,
    state: { player },
    legacy: (hero) => legacyHeal(hero, points),
    modern: (hero) => modernHeal(hero, points),
    refused,
  })
}

const dead: Customer = { hp: 0, maxHp: 80, level: 12, gold: 5000 }
const resurrections: [string, Customer, boolean][] = [
  ...[0, 1, 2, 100, 101, 149, 5050].map((exp): [string, Customer, boolean] => [
    `wskrzeszenie z ${exp} PD`,
    { ...dead, exp },
    false,
  ]),
  ['mikstura chroni doświadczenie', { ...dead, exp: 5050, resurrectionCharm: 2 }, false],
  ['wskrzeszenie za ostatni grosz', { ...dead, exp: 500, gold: 900 }, false],
  ['wskrzeszenie, na które nie stać', { ...dead, exp: 500, gold: 899 }, true],
  ['żywego się nie wskrzesza', { ...dead, hp: 1 }, true],
]
for (const [label, player, refused] of resurrections) {
  scenario({
    name: `szpital: ${label}`,
    state: { player },
    legacy: (hero) => hero.open('hospital.php?action=ressurect'),
    modern: (hero) => hero.act('combat.hospital.resurrect'),
    refused,
  })
}

/** Skrytobójca, którego ofiarą padł gracz: zamach pamiętają obie gry do najbliższego resetu. */
async function assassinate({ legacy, modern }: Pair): Promise<void> {
  await legacyRun(`INSERT INTO rogue_data (id, victim, type, times) VALUES (1, ${legacy.id}, 'AP', 1)`)
  await modernDb
    .insert(schema.rogueOffences)
    .values({ rogueId: modern.id, targetId: modern.id, kind: 'player_assassination', times: 1 })
}
async function forgetAssassination({ legacy, modern }: Pair): Promise<void> {
  await legacyRun(`DELETE FROM rogue_data WHERE victim=${legacy.id}`)
  await modernDb.delete(schema.rogueOffences).where(eq(schema.rogueOffences.targetId, modern.id))
}
scenario({
  name: 'szpital: ofiara zamachu musi czekać na reset',
  state: { player: dead },
  before: assassinate,
  after: forgetAssassination,
  legacy: (hero) => hero.open('hospital.php?action=ressurect'),
  modern: (hero) => hero.act('combat.hospital.resurrect'),
  refused: true,
})
/** Zakłada graczowi klan z felczerem; `finished` mówi, czy budynek już stoi. Plac budowy ma w PHP poziom zero. */
const inTribe =
  (finished: boolean) =>
  async ({ legacy, modern }: Pair): Promise<void> => {
    const name = `Klan ${legacy.name}`
    await legacyRun(
      [
        `INSERT INTO tribes (id, owner, name, tag, website, logo, public_msg, private_msg, wins, loses, generals, mercenaries) VALUES (${legacy.id}, ${legacy.id}, '${name}', '', '', '', '', '', 0, 0, 0, 0)`,
        `INSERT INTO players_to_tribes (player_id, tribe_id, rank_id, active) VALUES (${legacy.id}, ${legacy.id}, 0, 1)`,
        `INSERT INTO tribe_buildings (tribe_id, type, energy_need, amount, finished) VALUES (${legacy.id}, 'feldsher', 0, ${Number(finished)}, ${Number(finished)})`,
      ].join(';'),
    )
    const [tribe] = await modernDb.insert(schema.tribes).values({ name, ownerId: modern.id }).returning()
    const tribeId = tribe!.id
    await modernDb.insert(schema.tribeMembers).values({ playerId: modern.id, tribeId, active: true })
    await modernDb.insert(schema.tribeBuildings).values({ tribeId, type: 'feldsher', finished })
  }
async function leaveTribe({ legacy, modern }: Pair): Promise<void> {
  await legacyRun(
    [
      `DELETE FROM tribes WHERE id=${legacy.id}`,
      `DELETE FROM players_to_tribes WHERE player_id=${legacy.id}`,
      `DELETE FROM tribe_buildings WHERE tribe_id=${legacy.id}`,
    ].join(';'),
  )
  await modernDb.delete(schema.tribes).where(eq(schema.tribes.ownerId, modern.id))
}
for (const [label, finished, points] of [
  ['felczer leczy za pół ceny', true, 'all'],
  ['felczer i nieparzysta liczba ran', true, 13],
  ['felczer leczy za pół ceny już na placu budowy', false, 'all'],
] as const) {
  scenario({
    name: `szpital: ${label}`,
    state: { player: wounded },
    before: inTribe(finished),
    after: leaveTribe,
    legacy: (hero) => legacyHeal(hero, points),
    modern: (hero) => modernHeal(hero, points),
  })
}
scenario({
  name: 'szpital: felczer nie obniża ceny wskrzeszenia',
  state: { player: dead },
  before: inTribe(true),
  after: leaveTribe,
  legacy: (hero) => hero.open('hospital.php?action=ressurect'),
  modern: (hero) => hero.act('combat.hospital.resurrect'),
})
// --- schronisko --------------------------------------------------------------------------------------------
const sleepers: [string, Customer, boolean][] = [
  ['nocleg', { level: 7, gold: 350 }, false],
  ['nocleg w Ardulith', { level: 7, gold: 350, location: 'ardulith' }, false],
  ['nocleg, na który nie stać', { level: 7, gold: 349 }, true],
]
for (const [label, player, refused] of sleepers) {
  scenario({
    name: `schronisko: ${label}`,
    state: { player },
    // Nocleg kończy sesję, więc każda próba potrzebuje nowej.
    before: ({ legacy, modern }) => Promise.all([legacy.login(), modern.login()]),
    legacy: (hero) => hero.open(`poorhouse.php?did=${hero.id}`),
    modern: (hero) => hero.act('gathering.sleepInPoorhouse'),
    refused,
  })
}
