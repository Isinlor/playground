import {
  ASTRAL_COMPONENT_KINDS,
  ASTRAL_MACHINE,
  HERBS_AND_SEEDS,
  MINERALS,
  type Resource,
  TRIBE_BUILDINGS,
  TRIBE_SAFE_COSTS,
  type TribeBuildingType,
  type TribePermission,
} from '@orodlin/shared'
import { eq } from 'drizzle-orm'
import { companion, journal, place, together, watch } from '../company.ts'
import { legacyResource, legacyRows, legacyRun } from '../legacy.ts'
import { type ModernPlayer, modernDb, type Outcome, schema } from '../modern.ts'
import type { Extra, Pair, Scenario } from '../scenario.ts'
import { scenario } from '../scenario.ts'
import type { AstralPiece, ItemState, PotionState } from '../state.ts'
import {
  type ArmyState,
  clearTribes,
  legacyBuilding,
  type Member,
  type TribeState,
  tribeOf,
} from '../tribe.ts'
import { forgetLegacyCache, legacyReset, modernReset } from '../world.ts'

/** Postać ze scenariusza dowodzi klanem, chyba że podano innych członków. */
const lead =
  (state: Partial<TribeState> = {}) =>
  (pair: Pair) =>
    tribeOf(pair).put(state, [{ pair }])
/** Postać ze scenariusza jest zwykłym klanowiczem, a dowodzi towarzysz z powiadomieniami o wszystkim. */
const serve =
  (state: Partial<TribeState> = {}, grants?: TribePermission[]) =>
  async (pair: Pair) => {
    const leader = await companion(pair)
    await place(leader)
    await tribeOf(pair).put(state, [
      { pair: leader, grants: ALL_NOTIFY },
      { pair, ...(grants ? { grants } : {}) },
    ])
  }
const ALL_NOTIFY = Object.fromEntries(
  (
    [
      'profileEdit',
      'membersDelete',
      'membersAdd',
      'rankManage',
      'rankSet',
      'goldWithdraw',
      'resourceWithdraw',
      'herbsWithdraw',
      'astral',
      'workshopManage',
      'armoryManage',
      'drugstoreManage',
      'headquartersManage',
      'barracksManage',
    ] as const
  ).map((key) => [key, 'notify' as const]),
)
const clan = (pair: Pair) => tribeOf(pair).take()
/** Klan, w nim przywódca-towarzysz i to, o czym się dowiedział. */
const clanAndLeader = async (pair: Pair) => together(clan(pair), journal('przywódca', await companion(pair)))
const ajax = (action: string) => `tribes.php?mode=ajax&action=${action}`
const act =
  (path: string, input?: unknown) =>
  (player: ModernPlayer): Promise<Outcome> =>
    player.act(`tribes.${path}`, input)

// --- zakładanie, podania i członkowie ----------------------------------------------------------------

/** Cena zależy od liczby klanów na całym świecie, więc najpierw znikają wszystkie. */
const world = (others: number) => async (pair: Pair) => {
  await clearTribes()
  for (let i = 1; i <= others; i++) {
    const founder = await companion(pair, i)
    await tribeOf(pair, i).put({}, [{ pair: founder }])
  }
}
const found = (name: string, tag: string): Pick<Scenario, 'legacy' | 'modern' | 'extra'> => ({
  legacy: (player) => player.open('tribes.php?action=new', { name, tag }),
  modern: act('found', { name, tag }),
  extra: async (pair) => {
    const tribe = tribeOf(pair, 9)
    tribe.name = name
    const [row] = await legacyRows<{ id: number }>(`SELECT id FROM tribes WHERE owner=${pair.legacy.id}`)
    tribe.legacyId = row?.id ?? 0
    return tribe.take('nowy klan')
  },
})
for (const others of [0, 1, 2]) {
  scenario({
    name: `klan: założenie, gdy klanów jest ${others}`,
    state: { player: { gold: 5_000_000 } },
    serial: true,
    before: world(others),
    ...found('Bractwo Orła', 'ORŁ'),
  })
}
for (const [label, others, gold] of [
  ['brakuje jednej sztuki złota', 1, 2_899_999],
  ['złota co do sztuki na pierwszy klan, ale to już drugi', 1, 2_500_000],
] as const) {
  scenario({
    name: `klan: założenie, ${label}`,
    state: { player: { gold } },
    serial: true,
    before: world(others),
    refused: true,
    ...found('Bractwo Orła', 'ORŁ'),
  })
}
scenario({
  name: 'klan: założenie bez tagu',
  state: { player: { gold: 3_000_000 } },
  serial: true,
  before: world(1),
  ...found('Bractwo Orła', ''),
})
scenario({
  name: 'klan: założenie za ostatnie złoto',
  state: { player: { gold: 2_900_000 } },
  serial: true,
  before: world(1),
  ...found('Bractwo Orła', 'ORŁ'),
})
for (const [label, name, tag] of [
  ['zajęta nazwa inną wielkością liter', 'KLAN PARYTET ALDONA 2', 'NOWY'],
  ['zajęty skrót', 'Bractwo Orła', 'k62'],
] as const) {
  scenario({
    name: `klan: założenie, ${label}`,
    state: { player: { gold: 9_000_000 } },
    serial: true,
    before: async (pair) => {
      await world(1)(pair)
      const other = tribeOf(pair, 1)
      other.tag = 'K62'
      await other.put({}, [{ pair: await companion(pair, 1) }])
    },
    refused: true,
    ...found(name, tag),
  })
}

const join: Pick<Scenario, 'legacy' | 'modern' | 'before' | 'extra'> = {
  before: async (pair) => {
    const leader = await companion(pair)
    await place(leader)
    await tribeOf(pair).put({}, [{ pair: leader }])
  },
  legacy: () => Promise.resolve(),
  modern: () => Promise.resolve(),
  extra: clanAndLeader,
}
/** Formularze potrzebują numeru klanu, a ten zna dopiero para graczy. */
const withPair = (
  run: (pair: Pair) => { legacy: () => Promise<unknown>; modern: () => Promise<unknown> },
): Pick<Scenario, 'legacy' | 'modern'> & { before: (pair: Pair) => void } => {
  const pairs = new Map<unknown, Pair>()
  return {
    before: (pair) => {
      pairs.set(pair.legacy, pair)
      pairs.set(pair.modern, pair)
    },
    legacy: (player) => run(pairs.get(player)!).legacy(),
    modern: (player) => run(pairs.get(player)!).modern(),
  }
}
/** Scenariusz, którego akcje dotyczą innych postaci albo klanów z tej samej pary. */
function clanScenario({
  before,
  run,
  ...rest
}: Omit<Scenario, 'legacy' | 'modern' | 'state'> & {
  state?: Scenario['state']
  run: (pair: Pair) => { legacy: () => Promise<unknown>; modern: () => Promise<unknown> }
}) {
  const bound = withPair(run)
  scenario({
    state: {},
    extra: clan,
    ...rest,
    legacy: bound.legacy,
    modern: bound.modern,
    before: async (pair) => {
      bound.before(pair)
      await before?.(pair)
    },
  })
}
const other = new WeakMap<Pair, Pair>()
/** Towarzysz pary; `before` musiało go wcześniej przygotować. */
const mate = (pair: Pair) => other.get(pair)!
const remember = async (pair: Pair, nth = 1, state = {}) => {
  const found = await companion(pair, nth)
  await place(found, state)
  other.set(pair, found)
  return found
}

clanScenario({
  name: 'klan: podanie o przyjęcie',
  before: join.before,
  extra: clanAndLeader,
  run: (pair) => ({
    legacy: () => pair.legacy.open('tribes.php?action=clanlist', { join_id: tribeOf(pair).legacyId }),
    modern: () => pair.modern.act('tribes.join', { tribeId: tribeOf(pair).modernId }),
  }),
})
clanScenario({
  name: 'klan: drugie podanie, gdy pierwsze czeka',
  before: async (pair) => {
    const leader = await remember(pair)
    await tribeOf(pair).put({}, [{ pair: leader }, { pair, candidate: true }])
    await tribeOf(pair, 1).put({}, [{ pair: await companion(pair, 2) }])
  },
  extra: (pair) => together(clan(pair), tribeOf(pair, 1).take('drugi klan')),
  refused: true,
  run: (pair) => ({
    legacy: () => pair.legacy.open('tribes.php?action=clanlist', { join_id: tribeOf(pair, 1).legacyId }),
    modern: () => pair.modern.act('tribes.join', { tribeId: tribeOf(pair, 1).modernId }),
  }),
})
clanScenario({
  name: 'klan: wycofanie podania',
  before: async (pair) => tribeOf(pair).put({}, [{ pair: await remember(pair) }, { pair, candidate: true }]),
  extra: clanAndLeader,
  run: (pair) => ({
    legacy: () => pair.legacy.open('tribes.php?action=leave', { leave: 'x' }),
    modern: () => pair.modern.act('tribes.withdrawPetition'),
  }),
})
for (const [label, grants, member] of [
  ['klanowicz odchodzi', undefined, true],
  ['przywódca nie może odejść', undefined, false],
] as const) {
  clanScenario({
    name: `klan: ${label}`,
    before: member ? serve({}, grants) : lead(),
    extra: member ? clanAndLeader : clan,
    refused: !member,
    accepted: member
      ? { 'przywódca: wpisy w dzienniku': 'zapytanie z powiadomieniem o odejściu miało w PHP błąd składni' }
      : {},
    run: (pair) => ({
      legacy: () => pair.legacy.open('tribes.php?action=leave', { leave: 'x' }),
      modern: () => pair.modern.act('tribes.leave'),
    }),
  })
}

const decisions = [
  { label: 'przyjęcie kandydata', form: 'accept_id', path: 'members.accept', need: 'membersAdd' },
  { label: 'odrzucenie kandydata', form: 'refuse_id', path: 'members.refuse', need: 'membersAdd' },
  { label: 'usunięcie klanowicza', form: 'delete_id', path: 'members.remove', need: 'membersDelete' },
] as const
for (const { label, form, path, need } of decisions) {
  for (const allowed of [true, false]) {
    clanScenario({
      name: `klan: ${label}${allowed ? '' : ' bez uprawnień'}`,
      before: async (pair) => {
        const leader = await companion(pair, 2)
        await place(leader)
        const target = await remember(pair)
        await tribeOf(pair).put({}, [
          { pair: leader, grants: ALL_NOTIFY },
          { pair, ...(allowed ? { grants: [need] } : {}) },
          { pair: target, candidate: form !== 'delete_id' },
        ])
      },
      extra: async (pair) =>
        together(
          clan(pair),
          journal('gracz', await companion(pair)),
          journal('przywódca', await companion(pair, 2)),
        ),
      refused: !allowed,
      // PHP nie mówiło graczowi, co postanowiono w jego sprawie; wpis do dziennika niczego nie zmienia.
      accepted: { 'gracz: wpisy w dzienniku': 'stara gra nie zawiadamiała zainteresowanego' },
      run: (pair) => ({
        legacy: () => pair.legacy.open(ajax('members'), { [form]: mate(pair).legacy.id }),
        modern: () => pair.modern.act(`tribes.${path}`, { playerId: mate(pair).modern.id }),
      }),
    })
  }
}
clanScenario({
  name: 'klan: przywódcy nie da się usunąć',
  before: serve({}, ['membersDelete']),
  refused: true,
  run: (pair) => ({
    legacy: async () => pair.legacy.open(ajax('members'), { delete_id: (await companion(pair)).legacy.id }),
    modern: async () =>
      pair.modern.act('tribes.members.remove', { playerId: (await companion(pair)).modern.id }),
  }),
})
clanScenario({
  name: 'klan: nadanie rangi',
  before: async (pair) => {
    const member = await remember(pair)
    await tribeOf(pair).put({}, [
      { pair, grants: ['rankSet'] },
      { pair: member, grants: [] },
    ])
  },
  run: (pair) => ({
    legacy: () =>
      pair.legacy.open(ajax('members'), {
        update_id: mate(pair).legacy.id,
        rank: tribeOf(pair).legacyId * 100,
      }),
    modern: async () => {
      const list = await pair.modern.ask('tribes.members.list')
      const ranks = (list.data as { ranks: { id: number; name: string }[] }).ranks
      return pair.modern.act('tribes.members.setRank', {
        playerId: mate(pair).modern.id,
        rankId: ranks.find(({ name }) => name === 'Ranga 0')!.id,
      })
    },
  }),
})
clanScenario({
  name: 'klan: nowa ranga, uprawnienie i usunięcie rangi',
  before: async (pair) => {
    const member = await remember(pair)
    await tribeOf(pair).put({}, [{ pair }, { pair: member, grants: ['astral'] }])
  },
  run: (pair) => ({
    legacy: async () => {
      await pair.legacy.open(ajax('ranks'), { name: 'Skarbnik', tag_post: 'SK' })
      const [rank] = await legacyRows<{ id: number }>(
        `SELECT id FROM tribe_ranks WHERE tribe_id=${tribeOf(pair).legacyId} AND name='Skarbnik'`,
      )
      await pair.legacy.open(`${ajax('permissions')}&id=${rank!.id}`, {
        'rank-id': rank!.id,
        'perm-name': 'gold_withdraw',
        permission: 2,
      })
      await pair.legacy.open(ajax('ranks'), { delete_id: tribeOf(pair).legacyId * 100 + 1 })
    },
    modern: async () => {
      await pair.modern.act('tribes.ranks.add', { name: 'Skarbnik', tagSuffix: 'SK' })
      const list = await pair.modern.ask('tribes.ranks.list')
      const rank = (name: string) =>
        (list.data as { id: number; name: string }[]).find((one) => one.name === name)!.id
      await pair.modern.act('tribes.ranks.setGrant', {
        rankId: rank('Skarbnik'),
        permission: 'goldWithdraw',
        level: 'notify',
      })
      await pair.modern.act('tribes.ranks.remove', { rankId: rank('Ranga 1') })
    },
  }),
})
clanScenario({
  name: 'klan: przekazanie przywództwa',
  before: async (pair) => tribeOf(pair).put({}, [{ pair }, { pair: await remember(pair) }]),
  extra: async (pair) => together(clan(pair), journal('następca', await companion(pair))),
  run: (pair) => ({
    legacy: () => pair.legacy.open(ajax('actions'), { player: mate(pair).legacy.id }),
    modern: () => pair.modern.act('tribes.transfer', { playerId: mate(pair).modern.id }),
  }),
})

// --- skarbiec, magazyn i zielnik -----------------------------------------------------------------------

const STORES = [
  { building: 'treasury', permission: 'goldWithdraw', goods: ['gold'] },
  { building: 'warehouse', permission: 'resourceWithdraw', goods: MINERALS },
  { building: 'herbarium', permission: 'herbsWithdraw', goods: HERBS_AND_SEEDS },
] as const
for (const { building, permission, goods } of STORES) {
  const form = (goodsName: string, amount: number, field: 'donate' | 'withdraw') =>
    goodsName === 'gold'
      ? { [field]: amount }
      : { resource: legacyResource(goodsName as Resource), [field]: amount }
  const minerals = goods.filter((key) => key !== 'gold')
  const rich = Object.fromEntries(minerals.map((key, i) => [key, 1000 + i])) as Partial<
    Record<Resource, number>
  >
  scenario({
    name: `klan: wpłaty, ${building}`,
    state: { player: { gold: 5000 }, resources: rich },
    before: serve({ gold: 7, resources: { mithril: 3, pine: 8, illani: 9 } }),
    extra: clanAndLeader,
    legacy: async (player) => {
      for (const [i, key] of goods.entries()) {
        await player.open(`tribes.php?action=${building}`, form(key, 100 + i, 'donate'))
      }
    },
    modern: async (player) => {
      for (const [i, key] of goods.entries()) {
        await player.act(`tribes.${building}.donate`, { goods: key, amount: 100 + i })
      }
    },
  })
  const [first] = goods
  scenario({
    name: `klan: wpłata większa niż zapas, ${building}`,
    state: { player: { gold: 5 }, resources: first === 'gold' ? {} : { [first]: 5 } },
    before: serve(),
    extra: clan,
    refused: true,
    legacy: (player) => player.open(`tribes.php?action=${building}`, form(first, 6, 'donate')),
    modern: act(`${building}.donate`, { goods: first, amount: 6 }),
  })
  for (const [label, grants, amount, stranger] of [
    ['do ostatniej sztuki', [permission], 40, false],
    ['dla gracza spoza klanu', [permission], 15, true],
    ['ponad stan', [permission], 41, false],
    ['bez uprawnień', undefined, 10, false],
  ] as const) {
    clanScenario({
      name: `klan: wypłata ${label}, ${building}`,
      before: async (pair) => {
        await serve(
          first === 'gold' ? { gold: 40 } : { resources: { [first]: 40 } },
          grants && [...grants],
        )(pair)
        await remember(pair, stranger ? 2 : 1)
      },
      extra: async (pair) =>
        together(
          clan(pair),
          watch('odbiorca', await companion(pair, stranger ? 2 : 1)),
          journal('odbiorca', await companion(pair, stranger ? 2 : 1)),
        ),
      refused: !grants || amount > 40,
      run: (pair) => ({
        legacy: () =>
          pair.legacy.open(`tribes.php?action=${building}`, {
            ...form(first, amount, 'withdraw'),
            id: mate(pair).legacy.id,
          }),
        modern: () =>
          pair.modern.act(`tribes.${building}.withdraw`, {
            goods: first,
            amount,
            playerId: mate(pair).modern.id,
          }),
      }),
    })
  }
}

// --- warsztat --------------------------------------------------------------------------------------------

const built = (type: TribeBuildingType) =>
  Object.fromEntries(Object.entries(TRIBE_BUILDINGS[type].requires)) as TribeState['buildings']
const priceOf = (type: TribeBuildingType): Pick<TribeState, 'gold' | 'resources'> => ({
  gold: TRIBE_BUILDINGS[type].gold,
  resources: { ...TRIBE_BUILDINGS[type].resources },
})
const start = (type: TribeBuildingType): Pick<Scenario, 'legacy' | 'modern'> => ({
  legacy: (player) => player.open(`${ajax('build')}&building=${legacyBuilding(type)}`),
  modern: act('workshop.start', { type }),
})
for (const type of Object.keys(TRIBE_BUILDINGS) as TribeBuildingType[]) {
  if (['treasury', 'warehouse', 'herbarium'].includes(type)) continue
  scenario({
    name: `warsztat: rozpoczęcie budowy za ostatnie surowce, ${type}`,
    state: {},
    before: serve({ ...priceOf(type), buildings: built(type) }, ['workshopManage']),
    extra: clanAndLeader,
    ...start(type),
  })
  const [scarce] = Object.keys(TRIBE_BUILDINGS[type].resources) as Resource[]
  const price = priceOf(type)
  scenario({
    name: `warsztat: brakuje jednej sztuki surowca, ${type}`,
    state: {},
    before: serve(
      {
        gold: price.gold,
        resources: { ...price.resources, [scarce!]: price.resources[scarce!]! - 1 },
        buildings: built(type),
      },
      ['workshopManage'],
    ),
    extra: clan,
    refused: true,
    ...start(type),
  })
  for (const [required, level] of Object.entries(TRIBE_BUILDINGS[type].requires)) {
    const { [required as TribeBuildingType]: _, ...others } = built(type)!
    scenario({
      name: `warsztat: brakuje budynku ${required}, ${type}`,
      state: {},
      before: serve({ ...price, buildings: level > 1 ? { ...others, [required]: level - 1 } : others }, [
        'workshopManage',
      ]),
      extra: clan,
      refused: true,
      ...start(type),
    })
  }
}
for (const [label, state, grants] of [
  ['bez uprawnień', { gold: 9e6, resources: { mithril: 9000, pine: 9000 } }, []],
  [
    'drugi raz ten sam',
    { gold: 9e6, resources: { mithril: 9000, pine: 9000 }, buildings: { armory: 1 } },
    null,
  ],
  [
    'gdy już trwa',
    {
      gold: 9e6,
      resources: { mithril: 9000, pine: 9000 },
      buildings: { armory: { level: 0, energyNeeded: 20 } },
    },
    null,
  ],
] as const) {
  scenario({
    name: `warsztat: budowa ${label}`,
    state: {},
    before: serve(state as Partial<TribeState>, grants ? [] : ['workshopManage']),
    extra: clan,
    refused: true,
    ...start('armory'),
  })
}
for (const [label, level] of [
  ['na kolejny poziom', 1],
  ['przedostatniego poziomu', 9],
  ['ponad najwyższy poziom', 10],
] as const) {
  scenario({
    name: `warsztat: rozbudowa koszar ${label}`,
    state: {},
    before: serve({ gold: 9e6, resources: { mithril: 9000, pine: 9000 }, buildings: { barracks: level } }, [
      'workshopManage',
    ]),
    extra: clan,
    refused: level === 10,
    ...start('barracks'),
  })
}
const work = (type: TribeBuildingType, energy: number): Pick<Scenario, 'legacy' | 'modern'> => ({
  legacy: (player) => player.open(ajax('energy'), { building: legacyBuilding(type), amount: energy }),
  modern: act('workshop.work', { type, energy }),
})
/** Praca zmienia budynki wszystkich klanów, więc te scenariusze idą po kolei. */
for (const [label, energy, player, site] of [
  ['część', 30, { energy: 100, level: 7 }, { level: 0, energyNeeded: 50 }],
  ['co do punktu', 50, { energy: 50, level: 7 }, { level: 0, energyNeeded: 50 }],
  ['z nadmiarem', 70, { energy: 100, level: 10 }, { level: 0, energyNeeded: 50 }],
  ['z nadmiarem, którego gracz nie ma', 101, { energy: 100, level: 10 }, { level: 0, energyNeeded: 50 }],
  ['ponad siły', 41, { energy: 40.5, level: 10 }, { level: 0, energyNeeded: 50 }],
  ['z awansem', 40, { energy: 100, level: 1 }, { level: 0, energyNeeded: 50 }],
] as const) {
  scenario({
    name: `warsztat: energia ${label}`,
    state: { player },
    serial: true,
    before: async (pair) => {
      await clearTribes()
      await serve({ buildings: { armory: { ...site } } })(pair)
      await tribeOf(pair, 1).put({ buildings: { armory: { level: 0, energyNeeded: 45 } } }, [
        { pair: await companion(pair, 2) },
      ])
      await tribeOf(pair, 2).put({ buildings: { armory: 1, barracks: { level: 2, energyNeeded: 5 } } }, [
        { pair: await companion(pair, 3) },
      ])
    },
    extra: async (pair) =>
      together(clanAndLeader(pair), tribeOf(pair, 1).take('obcy klan'), tribeOf(pair, 2).take('trzeci klan')),
    refused: energy > player.energy,
    ...work('armory', energy),
  })
}
scenario({
  name: 'warsztat: energia w rozbudowę kończy kolejny poziom',
  state: { player: { energy: 100, level: 5 } },
  serial: true,
  before: async (pair) => {
    await clearTribes()
    await serve({ buildings: { barracks: { level: 3, energyNeeded: 20 } } })(pair)
  },
  extra: clan,
  ...work('barracks', 20),
})
scenario({
  name: 'warsztat: energia w budynek, którego nikt nie stawia',
  state: { player: { energy: 100 } },
  serial: true,
  before: async (pair) => {
    await clearTribes()
    await serve({ buildings: { armory: 1 } })(pair)
  },
  extra: clan,
  refused: true,
  ...work('armory', 10),
})

// --- świątynia -------------------------------------------------------------------------------------------

const ring = (name: string, power: number): ItemState => ({
  name: `pierścień adepta ${name}`,
  type: 'ring',
  power,
  place: 'equipped',
})
const cape: ItemState = { name: 'Szata adepta', type: 'cape', power: 15, place: 'equipped' }
for (const cls of ['mage', 'warrior'] as const) {
  for (const [label, mana, items] of [
    ['połowa, bo mało many', 3, []],
    ['do pełna, bo brakuje mniej niż połowy', 20, []],
    ['pierścienie i szata', 3, [ring('inteligencji', 7), ring('siły', 4), cape]],
    ['pierścień siły woli do pełna', 30, [ring('siły woli', 9), cape]],
    ['pełna mana', 31, []],
  ] as const) {
    clanScenario({
      name: `świątynia klanowa: ${cls}, ${label}`,
      state: {
        player: { class: cls, mana, intelligence: 17.3, willpower: 13.25 },
        items: [...items],
      },
      before: async (pair) => {
        await serve({ buildings: { temple: 1 } })(pair)
        await waiting(pair)
      },
      refused: mana === 31,
      run: (pair) => ({
        legacy: () => pair.legacy.open('tribes.php?action=temple', { restore: 1 }),
        modern: () => pair.modern.act('tribes.temple.pray'),
      }),
    })
  }
}
/** Znacznik „nieodwiedzone”, który odnawia główny reset. */
async function waiting(pair: Pair): Promise<void> {
  await legacyRun(
    `DELETE FROM toVisit WHERE userId=${pair.legacy.id}; INSERT INTO toVisit (userId,type) VALUES (${pair.legacy.id},'clanTemple')`,
  )
  await modernDb
    .insert(schema.unvisited)
    .values({ playerId: pair.modern.id, kind: 'clanTemple' })
    .onConflictDoNothing()
  await forgetLegacyCache()
}
clanScenario({
  name: 'świątynia klanowa: drugi raz tego samego dnia',
  state: { player: { class: 'mage', mana: 1, intelligence: 50, willpower: 50 } },
  before: async (pair) => {
    await serve({ buildings: { temple: 1 } })(pair)
    await waiting(pair)
  },
  run: (pair) => ({
    legacy: async () => {
      for (let i = 0; i < 2; i++) await pair.legacy.open('tribes.php?action=temple', { restore: 1 })
    },
    modern: async () => {
      for (let i = 0; i < 2; i++) await pair.modern.act('tribes.temple.pray')
    },
  }),
})

// --- zbrojownia i apteka --------------------------------------------------------------------------------

const sword: ItemState = {
  name: 'Miecz ze stali',
  type: 'weapon',
  power: 20,
  minLevel: 10,
  speedBonus: 2,
  agilityPenalty: 1,
  durability: 40,
  maxDurability: 60,
  value: 900,
  repairCost: 6,
  amount: 3,
}
const quivers = (amount: number, durability: number): ItemState => ({
  name: 'Strzały z sosny',
  type: 'arrows',
  power: 5,
  minLevel: 3,
  durability,
  maxDurability: 35,
  value: 30,
  amount,
})
/** Numery rzeczy są inne w każdej grze, więc formularze szukają ich po nazwie. */
const legacyId = async (table: string, owner: string, name: string) =>
  (
    await legacyRows<{ id: number }>(`SELECT id FROM ${table} WHERE ${owner} AND name='${name}' ORDER BY id`)
  )[0]!.id
const modernId = async (player: ModernPlayer, path: string, list: string, name: string) => {
  const answer = await player.ask(path)
  if (!answer.ok) return 1
  const rows = (answer.data as Record<string, { id: number; name: string }[]>)[list]!
  return rows.find((row) => row.name === name)!.id
}
for (const [label, item, amount, stock] of [
  ['nowy stos', sword, 2, []],
  ['dołożenie do stosu innej wartości', sword, 1, [{ ...sword, value: 1, minLevel: 7, repairCost: 2 }]],
  ['inna wytrzymałość to inny stos', sword, 3, [{ ...sword, durability: 39 }]],
  ['kołczany na nowo', quivers(3, 35), 3, []],
  ['kołczany do takich samych', quivers(3, 35), 2, [quivers(1, 35)]],
  ['jeden kołczan do takiego samego', quivers(1, 20), 1, [quivers(2, 20)]],
  ['więcej, niż jest', sword, 4, []],
] as const) {
  clanScenario({
    name: `zbrojownia klanowa: wpłata, ${label}`,
    state: { items: [item] },
    before: serve({ buildings: { armory: 1 }, items: [...stock] }),
    extra: clanAndLeader,
    refused: amount > item.amount!,
    run: (pair) => ({
      legacy: async () =>
        pair.legacy.open('tribes.php?action=armory&step=daj&step2=add', {
          przedmiot: await legacyId('equipment', `owner=${pair.legacy.id}`, item.name),
          amount,
        }),
      modern: async () =>
        pair.modern.act('tribes.armory.donate', {
          itemId: await modernId(pair.modern, 'tribes.armory.overview', 'backpack', item.name),
          amount,
        }),
    }),
  })
}
for (const [label, amount, owned, candidate, grants, stock] of [
  ['klanowiczowi', 2, [], false, true, sword],
  ['kandydatowi', 1, [], true, true, sword],
  ['do stosu innej wartości powstaje nowy', 1, [sword], false, true, sword],
  ['do stosu po rzeczach z klanu', 1, [{ ...sword, value: 1, minLevel: 4 }], false, true, sword],
  ['kołczany do takich samych', 2, [{ ...quivers(1, 35), value: 1 }], false, true, quivers(3, 35)],
  ['więcej, niż jest', 4, [], false, true, sword],
  ['bez uprawnień', 1, [], false, false, sword],
] as const) {
  clanScenario({
    name: `zbrojownia klanowa: wydanie, ${label}`,
    before: async (pair) => {
      const member = await remember(pair, 2, { items: [...owned] })
      await place(await companion(pair))
      await tribeOf(pair).put({ buildings: { armory: 1 }, items: [stock] }, [
        { pair: await companion(pair), grants: ALL_NOTIFY },
        { pair, ...(grants ? { grants: ['armoryManage'] } : {}) },
        { pair: member, candidate },
      ])
    },
    extra: async (pair) =>
      together(
        clanAndLeader(pair),
        watch('odbiorca', await companion(pair, 2)),
        journal('odbiorca', await companion(pair, 2)),
      ),
    refused: amount > 3 || !grants,
    run: (pair) => ({
      legacy: async () => {
        // Bez uprawnień odnośnik do wydania się nie pojawia, a sama strona nie sprawdza już niczego.
        if (!grants) return
        const id = await legacyId('tribe_armory', `klan=${tribeOf(pair).legacyId}`, stock.name)
        await pair.legacy.open(`tribes.php?action=armory&daj=${id}&step3=add`, {
          did: mate(pair).legacy.id,
          amount,
        })
      },
      modern: async () =>
        pair.modern.act('tribes.armory.give', {
          itemId: await modernId(pair.modern, 'tribes.armory.overview', 'items', stock.name),
          amount,
          playerId: mate(pair).modern.id,
        }),
    }),
  })
}

const potion: PotionState = {
  name: 'Mikstura many',
  type: 'mana',
  effect: 'regeneruje manę',
  power: 12,
  amount: 5,
}
for (const [label, amount, grants, stock] of [
  ['nowy stos', 5, true, []],
  ['do takiej samej', 2, true, [{ ...potion, amount: 1 }]],
  ['inna moc to inny stos', 2, true, [{ ...potion, power: 11 }]],
  ['więcej, niż jest', 6, true, []],
  ['bez uprawnień', 1, false, []],
] as const) {
  clanScenario({
    name: `apteka klanowa: wpłata, ${label}`,
    state: { potions: [potion] },
    before: serve({ buildings: { drugstore: 1 }, potions: [...stock] }, grants ? ['drugstoreManage'] : []),
    extra: clanAndLeader,
    refused: amount > 5 || !grants,
    run: (pair) => ({
      legacy: async () =>
        pair.legacy.open('tribes.php?action=drugstore&step=daj&step2=add', {
          przedmiot: await legacyId('potions', `owner=${pair.legacy.id}`, potion.name),
          amount,
        }),
      modern: async () =>
        pair.modern.act('tribes.drugstore.donate', {
          potionId: await modernId(pair.modern, 'tribes.drugstore.overview', 'backpack', potion.name),
          amount,
        }),
    }),
  })
}
for (const [label, amount, candidate, owned] of [
  ['klanowiczowi', 5, false, []],
  ['kandydatowi do takiej samej', 2, true, [{ ...potion, amount: 1 }]],
  ['więcej, niż jest', 6, false, []],
] as const) {
  clanScenario({
    name: `apteka klanowa: wydanie, ${label}`,
    before: async (pair) => {
      const member = await remember(pair, 2, { potions: [...owned] })
      await place(await companion(pair))
      await tribeOf(pair).put({ buildings: { drugstore: 1 }, potions: [potion] }, [
        { pair: await companion(pair), grants: ALL_NOTIFY },
        { pair, grants: ['drugstoreManage'] },
        { pair: member, candidate },
      ])
    },
    extra: async (pair) =>
      together(
        clanAndLeader(pair),
        watch('odbiorca', await companion(pair, 2)),
        journal('odbiorca', await companion(pair, 2)),
      ),
    refused: amount > 5,
    run: (pair) => ({
      legacy: async () =>
        pair.legacy.open(
          `tribes.php?action=drugstore&daj=${await legacyId('tribe_drugstore', `owner=${tribeOf(pair).legacyId}`, potion.name)}&step3=add`,
          { did: mate(pair).legacy.id, amount },
        ),
      modern: async () =>
        pair.modern.act('tribes.drugstore.give', {
          potionId: await modernId(pair.modern, 'tribes.drugstore.overview', 'potions', potion.name),
          amount,
          playerId: mate(pair).modern.id,
        }),
    }),
  })
}

// --- magazyn astralny ------------------------------------------------------------------------------------

/** Komplet komponentów na machinę, z możliwością zmiany kilku ilości. */
const components = (change: Record<string, number> = {}): AstralPiece[] =>
  ASTRAL_COMPONENT_KINDS.flatMap((kind) =>
    ASTRAL_MACHINE.components[kind].map((amount, tier) => ({
      kind,
      tier,
      piece: 0,
      amount: change[`${kind}${tier}`] ?? amount,
    })),
  ).filter(({ amount }) => amount)
const warehouse = { astralwarehouse: 1 } as const
/** Numer na wspólnej liście nazw w formularzach PHP. */
const legacyName = (kind: string, tier: number) =>
  tier + { M: 0, C: 0, P: 7, O: 7, R: 12, T: 12, Y: 17, J: 17 }[kind]!
const astral = (rest: string) => `tribes.php?action=astralwarehouse&page=${rest}`

const mixture = {
  pieces: [
    { kind: 'M', tier: 0, piece: 1, amount: 2 },
    { kind: 'P', tier: 4, piece: 14, amount: 1 },
    { kind: 'R', tier: 2, piece: 7, amount: 3 },
    { kind: 'Y', tier: 1, piece: 0, amount: 1 },
    { kind: 'C', tier: 6, piece: 0, amount: 4 },
    { kind: 'J', tier: 4, piece: 0, amount: 2 },
  ],
  astralPlans: [
    { kind: 'M', tier: 6, amount: 1 },
    { kind: 'Y', tier: 4, amount: 2 },
  ],
} satisfies Pick<TribeState, 'pieces' | 'astralPlans'>
for (const [what, step] of [
  ['pieces', 'allPieces'],
  ['components', 'allComponents'],
  ['plans', 'allPlans'],
] as const) {
  scenario({
    name: `magazyn astralny: wpłata wszystkiego naraz, ${what}`,
    state: mixture,
    before: serve({
      buildings: warehouse,
      pieces: [
        { kind: 'M', tier: 0, piece: 1, amount: 5 },
        { kind: 'C', tier: 6, piece: 0, amount: 1 },
      ],
      astralPlans: [{ kind: 'M', tier: 6, amount: 3 }],
    }),
    extra: clanAndLeader,
    legacy: (player) => player.open(astral(`add&step=${step}`)),
    modern: act('astral.donateAll', { what }),
  })
  scenario({
    name: `magazyn astralny: wpłata wszystkiego bez niczego, ${what}`,
    state: {},
    before: serve({ buildings: warehouse }),
    extra: clan,
    refused: true,
    legacy: (player) => player.open(astral(`add&step=${step}`)),
    modern: act('astral.donateAll', { what }),
  })
}
for (const [label, key, amount, state] of [
  ['część fragmentów', { kind: 'R', tier: 2, piece: 7 }, 2, {}],
  ['ostatni komponent do kompletu', { kind: 'J', tier: 4, piece: 0 }, 2, { pieces: components({ J4: 0 }) }],
  [
    'komponent, a do kompletu wciąż brakuje',
    { kind: 'J', tier: 4, piece: 0 },
    1,
    { pieces: components({ J4: 0 }) },
  ],
  ['więcej, niż jest', { kind: 'C', tier: 6, piece: 0 }, 5, {}],
] as const) {
  const component = 'COTJ'.includes(key.kind)
  scenario({
    name: `magazyn astralny: wpłata, ${label}`,
    state: mixture,
    before: serve({ buildings: warehouse, ...state } as Partial<TribeState>),
    extra: clanAndLeader,
    refused: amount === 5,
    legacy: (player) =>
      player.open(astral(`add&step=${component ? 'component' : 'piece'}`), {
        name: legacyName(key.kind, key.tier),
        number: key.piece + 1,
        amount,
      }),
    modern: act('astral.donate', { ...key, amount }),
  })
}
for (const amount of [1, 2, 3]) {
  scenario({
    name: `magazyn astralny: wpłata planu, sztuk ${amount} z 2`,
    state: mixture,
    before: serve({ buildings: warehouse }),
    extra: clanAndLeader,
    refused: amount === 3,
    legacy: (player) => player.open(astral('add&step=plan'), { name: legacyName('Y', 4), amount }),
    modern: act('astral.donatePlan', { kind: 'Y', tier: 4, amount }),
  })
}
for (const [kind, tier, pieces] of [
  ['M', 3, 5],
  ['P', 0, 15],
  ['R', 4, 15],
  ['Y', 2, 15],
] as const) {
  const all = Array.from({ length: pieces }, (_, piece) => ({
    kind,
    tier,
    piece,
    amount: piece % 2 ? 1 : 2,
  }))
  const merge: Pick<Scenario, 'legacy' | 'modern'> = {
    legacy: (player) => player.open(astral(`view&type=p&step=${kind}&number=${tier}`)),
    modern: act('astral.merge', { kind, tier }),
  }
  scenario({
    name: `magazyn astralny: złożenie planu ${kind}${tier}`,
    state: {},
    before: serve({ buildings: warehouse, pieces: all, astralPlans: [{ kind, tier, amount: 1 }] }, [
      'astral',
    ]),
    extra: clan,
    ...merge,
  })
  scenario({
    name: `magazyn astralny: niepełny plan ${kind}${tier}`,
    state: {},
    before: serve({ buildings: warehouse, pieces: all.slice(1) }, ['astral']),
    extra: clan,
    refused: true,
    ...merge,
  })
}
scenario({
  name: 'magazyn astralny: złożenie planu bez uprawnień',
  state: {},
  before: serve({
    buildings: warehouse,
    pieces: Array.from({ length: 5 }, (_, piece) => ({ kind: 'M' as const, tier: 0, piece, amount: 1 })),
  }),
  extra: clan,
  refused: true,
  legacy: (player) => player.open(astral('view&type=p&step=M&number=0')),
  modern: act('astral.merge', { kind: 'M', tier: 0 }),
})
for (const [label, what, amount, grants, state] of [
  ['fragment', { kind: 'P', tier: 4, piece: 14 }, 1, true, mixture],
  [
    'ostatni komponent, machina traci komplet',
    { kind: 'J', tier: 0, piece: 0 },
    1,
    true,
    { pieces: components(), machine: { used: 100, directed: 50, ready: true } },
  ],
  ['więcej, niż jest', { kind: 'C', tier: 6, piece: 0 }, 5, true, mixture],
  ['bez uprawnień', { kind: 'C', tier: 6, piece: 0 }, 1, false, mixture],
  ['plan', { kind: 'Y', tier: 4 }, 2, true, mixture],
  ['za dużo planów', { kind: 'M', tier: 6 }, 2, true, mixture],
] as const) {
  const isPlan = !('piece' in what)
  clanScenario({
    name: `magazyn astralny: wydanie, ${label}`,
    before: async (pair) => {
      await serve({ buildings: warehouse, ...state } as Partial<TribeState>, grants ? ['astral'] : [])(pair)
      await remember(pair, 2)
    },
    extra: async (pair) =>
      together(
        clanAndLeader(pair),
        watch('odbiorca', await companion(pair, 2)),
        journal('odbiorca', await companion(pair, 2)),
      ),
    refused: !grants || (label !== 'plan' && amount > 1),
    accepted: { 'przywódca: wpisy w dzienniku': 'przywódca dostawał ten sam wpis dwa razy' },
    run: (pair) => ({
      legacy: () =>
        pair.legacy.open(
          astral(`give&step=${isPlan ? 'all' : 'COTJ'.includes(what.kind) ? 'component' : 'piece'}`),
          {
            name: legacyName(what.kind, what.tier),
            amount,
            pid: mate(pair).legacy.id,
            ...(isPlan ? {} : { number: what.piece + 1 }),
          },
        ),
      modern: () =>
        pair.modern.act(`tribes.astral.${isPlan ? 'givePlan' : 'give'}`, {
          ...what,
          amount,
          playerId: mate(pair).modern.id,
        }),
    }),
  })
}
for (const safe of [0, 1, 2, 3]) {
  const { gold, ...resources } = TRIBE_SAFE_COSTS[safe] ?? TRIBE_SAFE_COSTS[2]
  const upgrade: Pick<Scenario, 'legacy' | 'modern'> = {
    legacy: (player) => player.open(astral('safe')),
    modern: act('astral.upgradeSafe'),
  }
  scenario({
    name: `magazyn astralny: rozbudowa sejfu z poziomu ${safe}`,
    state: {},
    before: serve({ buildings: warehouse, gold, resources, safe }, ['astral']),
    extra: clan,
    refused: safe === 3,
    ...upgrade,
  })
  scenario({
    name: `magazyn astralny: sejf z poziomu ${safe}, brakuje meteorytu`,
    state: {},
    before: serve(
      { buildings: warehouse, gold, resources: { ...resources, meteor: resources.meteor - 1 }, safe },
      ['astral'],
    ),
    extra: clan,
    refused: true,
    ...upgrade,
  })
}

// --- astralna machina ------------------------------------------------------------------------------------

const machineNotBuilt = async () => {
  await legacyRun("UPDATE settings SET value='' WHERE setting='tribe'")
  await modernDb.delete(schema.settings).where(eq(schema.settings.key, 'astralTribeId'))
}
const build = (energy: number): Pick<Scenario, 'legacy' | 'modern'> => ({
  legacy: (player) => player.open(astral('build&step2=add'), { amount: energy }),
  modern: act('astral.buildMachine', { energy }),
})
for (const [label, energy, machine, ok] of [
  ['pierwsza energia', 60, { used: 0, directed: 0, ready: true }, true],
  ['do dziennej granicy', 60, { used: 500, directed: 940, ready: true }, true],
  ['ponad dzienną granicę', 60, { used: 500, directed: 941, ready: true }, false],
  ['do ostatniego punktu', 60, { used: 19_900, directed: 40, ready: true }, true],
  ['ponad to, co potrzebne', 60, { used: 19_900, directed: 41, ready: true }, false],
  ['ponad siły', 101, { used: 0, directed: 0, ready: true }, false],
  ['bez kompletu komponentów', 60, { used: 0, directed: 0, ready: false }, false],
] as const) {
  scenario({
    name: `machina: ${label}`,
    state: { player: { energy: 100 } },
    before: async (pair) => {
      await machineNotBuilt()
      await serve({ buildings: warehouse, machine: { ...machine } })(pair)
    },
    extra: clan,
    refused: !ok,
    ...build(energy),
  })
}

/** Co o machinie wie cały świat: czyja jest, kto trafił do galerii sław i jaka wieść się rozeszła. */
async function fame(pair: Pair): Promise<Extra> {
  const names = new Map([0, 1, 2].map((slot) => [tribeOf(pair, slot).legacyId, tribeOf(pair, slot).name]))
  const modernNames = new Map(
    [0, 1, 2].map((slot) => [tribeOf(pair, slot).modernId, tribeOf(pair, slot).name]),
  )
  // Tego samego dnia mogła się rozejść także inna wieść, np. o skarbie.
  const about = <T>(rows: T[], text: (row: T) => string, tell: (row: T) => string) =>
    rows.flatMap((row) => {
      const name = [...names.values()].find((one) => text(row).includes(one))
      return name ? [`${name}, ${tell(row)}`] : []
    })[0] ?? 'nikt'
  const [setting] = await legacyRows<{ value: string }>("SELECT value FROM settings WHERE setting='tribe'")
  const heroes = await legacyRows<{ oldname: string; heroid: number; age: number }>(
    "SELECT oldname, heroid, age FROM halloffame WHERE type='T'",
  )
  const news = await legacyRows<{ title: string; updates: string }>('SELECT title, updates FROM updates')
  const [era] = await legacyRows<{ value: string }>("SELECT value FROM settings WHERE setting='age'")
  const settings = await modernDb.select().from(schema.settings)
  const setTo = (key: string) => settings.find((row) => row.key === key)?.value
  const famous = await modernDb.select().from(schema.famousTribes)
  const updates = await modernDb.select().from(schema.updates)
  return {
    legacy: {
      'machina: właściciel': names.get(Number(setting?.value)) ?? 'nikt',
      'galeria sław': about(
        heroes,
        (row) => row.oldname,
        (row) => `członków ${row.heroid}, era bieżąca: ${row.age === Number(era?.value)}`,
      ),
      wieść: about(
        news,
        (row) => row.updates,
        (row) => row.title,
      ),
    },
    modern: {
      'machina: właściciel': modernNames.get(Number(setTo('astralTribeId'))) ?? 'nikt',
      'galeria sław': about(
        famous,
        (row) => row.name,
        (row) => `członków ${row.members}, era bieżąca: ${row.era === Number(setTo('era') ?? 1)}`,
      ),
      wieść: about(
        updates,
        (row) => row.body,
        (row) => row.title,
      ),
    },
  }
}
const reset = (kind: 'small' | 'main'): Pick<Scenario, 'legacy' | 'modern'> => ({
  legacy: () => legacyReset(kind),
  modern: () => modernReset(kind),
})
/** Trzy klany budują machinę; główny reset rozstrzyga, kto pierwszy ją skończył. */
const race =
  (...states: Partial<TribeState>[]) =>
  async (pair: Pair) => {
    await clearTribes()
    await machineNotBuilt()
    // Ostatnia wieść i ostatni sławny klan nie mogą być śladem poprzedniego scenariusza.
    await legacyRun(
      "DELETE FROM halloffame WHERE type='T' AND oldname LIKE 'Klan Parytet%'; DELETE FROM updates",
    )
    await modernDb.delete(schema.updates)
    await modernDb.delete(schema.famousTribes)
    for (const [slot, state] of states.entries()) {
      const members = [{ pair: slot ? await companion(pair, slot) : pair }]
      if (!slot) members.push({ pair: await companion(pair, 5) })
      await tribeOf(pair, slot).put(
        { buildings: warehouse, pieces: components({ C0: 11 }), ...state },
        members,
      )
    }
  }
const raceResult = async (pair: Pair) =>
  together(
    tribeOf(pair, 0).take('pierwszy'),
    tribeOf(pair, 1).take('drugi'),
    tribeOf(pair, 2).take('trzeci'),
    fame(pair),
  )
const progress = (used: number, directed: number, ready = true) => ({ machine: { used, directed, ready } })
for (const [label, kind, states] of [
  ['mały reset jej nie posuwa', 'small', [progress(100, 900), progress(19_500, 900)]],
  [
    'energia z dnia wchodzi w nią w nocy',
    'main',
    [progress(100, 900), progress(200, 300, false), progress(18_999, 1000)],
  ],
  ['kończy ją pierwszy klan', 'main', [progress(19_500, 500), progress(100, 200)]],
  ['kończy ją drugi klan', 'main', [progress(100, 200), progress(19_500, 500), progress(300, 400)]],
  [
    'kończą ją dwa klany naraz',
    'main',
    [progress(0, 0, false), progress(19_500, 500), progress(19_900, 100)],
  ],
  ['kończy ją trzeci klan', 'main', [progress(0, 0), progress(1, 0), progress(19_900, 100)]],
] as const) {
  scenario({
    name: `machina: ${label}`,
    state: { player: { energy: 10 } },
    serial: true,
    before: race(...states),
    extra: raceResult,
    ...reset(kind),
  })
}
scenario({
  name: 'machina: kolejna w tej samej erze nie powstanie',
  state: { player: { energy: 10 } },
  serial: true,
  before: async (pair) => {
    await race(progress(19_500, 500))(pair)
    await legacyRun("UPDATE settings SET value='1' WHERE setting='tribe'")
    await modernDb.insert(schema.settings).values({ key: 'astralTribeId', value: 0 })
  },
  extra: raceResult,
  ...reset('main'),
})

// --- koszary i magazyn wojskowy --------------------------------------------------------------------------

for (const [label, places, count, granted] of [
  ['skoszarowanie dwóch', 1, 2, true],
  ['skoszarowanie jedenastu w dziesięciu miejscach', 1, 11, true],
  ['skoszarowanie jedenastu, gdy trwa rozbudowa', { level: 2, energyNeeded: 10 }, 11, true],
  ['skoszarowanie jedenastu w dwudziestu miejscach', 2, 11, true],
  ['bez uprawnień', 1, 2, false],
] as const) {
  clanScenario({
    name: `koszary: ${label}`,
    before: async (pair) => {
      const members: Member[] = [{ pair, grants: [] }]
      for (let nth = 1; nth < count; nth++) members.push({ pair: await companion(pair, nth) })
      const leader = { pair: await companion(pair, 11) }
      await tribeOf(pair).put({ buildings: { barracks: places } }, granted ? members : [leader, ...members])
    },
    refused: !granted || label.startsWith('skoszarowanie jedenastu') === !(places === 2),
    run: (pair) => {
      const everyone = async (game: 'legacy' | 'modern') => {
        const ids = [pair[game].id]
        for (let nth = 1; nth < count; nth++) ids.push((await companion(pair, nth))[game].id)
        return ids
      }
      return {
        legacy: async () => {
          const ids = await everyone('legacy')
          const boxes = Object.fromEntries(ids.map((id, i) => [`id[${i}]`, id]))
          return pair.legacy.open('tribes.php?action=barracks', { action: 'add', ...boxes })
        },
        modern: async () => pair.modern.act('tribes.barracks.add', { playerIds: await everyone('modern') }),
      }
    },
  })
}
clanScenario({
  name: 'koszary: zwolnienie z koszar',
  before: async (pair) => {
    const mates: Member[] = [
      { pair, inBarracks: true },
      { pair: await companion(pair), inBarracks: true },
    ]
    await tribeOf(pair).put({ buildings: { barracks: 1 } }, mates)
  },
  run: (pair) => ({
    legacy: () =>
      pair.legacy.open('tribes.php?action=barracks', { action: 'remove', 'id[0]': pair.legacy.id }),
    modern: () => pair.modern.act('tribes.barracks.remove', { playerIds: [pair.modern.id] }),
  }),
})
for (const [label, amounts] of [
  ['część mieczy i cały pancerz', [2, 1]],
  ['więcej, niż jest', [7, 1]],
] as const) {
  const armor: ItemState = { name: 'Zbroja z miedzi', type: 'armor', power: 4, minLevel: 6 }
  clanScenario({
    name: `magazyn wojskowy: ${label}`,
    state: { items: [sword, armor, { ...sword, name: 'Miecz z żelaza', place: 'equipped', amount: 1 }] },
    before: serve({ buildings: { storage: 1 }, gear: { weapon: [10, 3] } }),
    extra: clanAndLeader,
    run: (pair) => ({
      legacy: async () => {
        const owner = `owner=${pair.legacy.id}`
        await pair.legacy.open('tribes.php?action=storage&mode=ajax', {
          'id[0]': await legacyId('equipment', owner, sword.name),
          'id[1]': await legacyId('equipment', owner, armor.name),
          'amount[0]': amounts[0],
          'amount[1]': amounts[1],
        })
      },
      modern: async () => {
        const find = (name: string) => modernId(pair.modern, 'tribes.storage.overview', 'backpack', name)
        await pair.modern.act('tribes.storage.donate', {
          items: [
            { itemId: await find(sword.name), amount: amounts[0] },
            { itemId: await find(armor.name), amount: amounts[1] },
          ],
        })
      },
    }),
  })
}

// --- kwatera główna --------------------------------------------------------------------------------------

const hq = { headquarters: 1 } as const
const hire = (what: 'Generals' | 'Mercenaries', amount: number): Pick<Scenario, 'legacy' | 'modern'> => ({
  legacy: (player) => player.open('tribes.php?action=headquaters', { function: `buy${what}`, amount }),
  modern: act(`headquarters.hire${what}`, { amount }),
})
for (const [label, amount, state, refused] of [
  ['pierwszy', 1, { gold: 10_000, resources: { mithril: 10 } }, false],
  ['trzech, stać na dwóch', 3, { gold: 69_999, resources: { mithril: 1000 } }, false],
  ['piąty', 1, { gold: 200_000, resources: { mithril: 160 }, generals: 4 }, false],
  ['brakuje złota', 1, { gold: 9999, resources: { mithril: 10 } }, true],
  ['brakuje mithrilu', 1, { gold: 10_000, resources: { mithril: 9 } }, true],
] as const) {
  scenario({
    name: `kwatera główna: dowódcy, ${label}`,
    state: {},
    before: serve({ buildings: hq, ...state }, ['headquartersManage']),
    // Stara gra ogłaszała zaciąg także wtedy, gdy nikt się nie zaciągnął.
    extra: refused ? clan : clanAndLeader,
    refused,
    ...hire('Generals', amount),
  })
}
for (const [label, amount, state] of [
  ['na co do sztuki', 7, { gold: 7000, resources: { mithril: 70 } }],
  ['mniej niż można', 3, { gold: 7000, resources: { mithril: 700 }, mercenaries: 5 }],
  ['reszta złota wystarcza na pół', 10, { gold: 2500, resources: { mithril: 999 } }],
  ['reszta złota poniżej połowy', 10, { gold: 2499, resources: { mithril: 999 } }],
  ['reszta mithrilu powyżej połowy', 10, { gold: 99_999, resources: { mithril: 27 } }],
] as const) {
  scenario({
    name: `kwatera główna: najemnicy, ${label}`,
    state: {},
    before: serve({ buildings: hq, ...state }, ['headquartersManage']),
    extra: clanAndLeader,
    ...hire('Mercenaries', amount),
  })
}
scenario({
  name: 'kwatera główna: najemnicy bez uprawnień',
  state: {},
  before: serve({ buildings: hq, gold: 9000, resources: { mithril: 900 } }, []),
  extra: clan,
  refused: true,
  ...hire('Mercenaries', 1),
})

/** Klan ze sprzętem dla najemników: najlepsze sztuki idą na wyprawę, ale liczą się wszystkie. */
const arsenal: Partial<TribeState> = {
  buildings: hq,
  gold: 5000,
  resources: { mithril: 100 },
  generals: 2,
  mercenaries: 6,
  gear: { weapon: [3, 9, 9, 1], armor: [5, 2], helmet: [4], shield: [8, 8, 8], legs: [7] },
}
const enemy = (pair: Pair) => tribeOf(pair, 1)
const friend = (pair: Pair) => tribeOf(pair, 2)
const both = async (pair: Pair) => together(clan(pair), enemy(pair).take('wróg'))
const manyWeapons = Array.from({ length: 300 }, () => 1)
for (const [label, amount, mission, state, result] of [
  ['atak', 3, 'attack', {}, 'ok'],
  ['obrona', 2, 'defence', {}, 'ok'],
  ['więcej ludzi niż broni', 6, 'attack', {}, 'ok'],
  ['więcej broni niż ludzi', 9, 'attack', { mercenaries: 2 }, 'ok'],
  ['bez najemników', 3, 'attack', { mercenaries: 0 }, 'ok'],
  ['trzystu najemników', 300, 'attack', { mercenaries: 400, gear: { weapon: manyWeapons } }, 'ok'],
  ['brakuje złota', 4, 'attack', { gold: 7 }, 'ok'],
  ['brakuje mithrilu', 4, 'attack', { resources: {} }, 'ok'],
  ['bez broni', 4, 'attack', { gear: { armor: [3] } }, 'refused'],
  ['bez dowódcy', 4, 'attack', { generals: 0 }, 'refused'],
] as const) {
  clanScenario({
    name: `kwatera główna: nowa armia, ${label}`,
    before: async (pair) => {
      await serve({ ...arsenal, ...state } as Partial<TribeState>, ['headquartersManage'])(pair)
      await enemy(pair).put({}, [{ pair: await companion(pair, 2) }])
    },
    extra: async (pair) => together(both(pair), journal('przywódca', await companion(pair))),
    refused: result === 'refused',
    run: (pair) => ({
      legacy: () =>
        pair.legacy.open('tribes.php?action=headquaters&hq=newArmy', {
          amount,
          army_name: 'Kruki',
          password: 'sekret',
          target_clan: enemy(pair).legacyId,
          mission: mission === 'defence' ? 'defense' : 'attack',
        }),
      modern: () =>
        pair.modern.act('tribes.headquarters.createArmy', {
          mercenaries: amount,
          name: 'Kruki',
          password: 'sekret',
          targetTribeId: enemy(pair).modernId,
          mission,
        }),
    }),
  })
}
const crows = (pair: Pair, change: Partial<ArmyState> = {}): ArmyState => ({
  name: 'Kruki',
  password: 'sekret',
  mission: 'attack',
  mercenaries: 40,
  attack: 900,
  defence: 100,
  minutes: 0,
  target: enemy(pair),
  gear: { weapon: [9, 9], armor: [5] },
  ...change,
})
for (const [label, army, mission, refused] of [
  ['druga na ten sam klan', {}, 'attack', true],
  ['druga na ten sam klan, ale z inną misją', {}, 'defence', false],
  ['gdy pierwsza już wraca', { returning: true, minutes: 30 }, 'attack', false],
] as const) {
  clanScenario({
    name: `kwatera główna: nowa armia, ${label}`,
    before: async (pair) => {
      await enemy(pair).put({}, [{ pair: await companion(pair, 2) }])
      await tribeOf(pair).put({ ...arsenal, armies: [crows(pair, army)] }, [{ pair }])
    },
    extra: both,
    refused,
    run: (pair) => ({
      legacy: () =>
        pair.legacy.open('tribes.php?action=headquaters&hq=newArmy', {
          amount: 2,
          army_name: 'Wrony',
          password: '',
          target_clan: enemy(pair).legacyId,
          mission: mission === 'defence' ? 'defense' : 'attack',
        }),
      modern: () =>
        pair.modern.act('tribes.headquarters.createArmy', {
          mercenaries: 2,
          name: 'Wrony',
          password: '',
          targetTribeId: enemy(pair).modernId,
          mission,
        }),
    }),
  })
}

/** Numer jedynej armii klanu w obu grach. */
const armyIds = async (pair: Pair) => {
  const [legacy] = await legacyRows<{ id: number }>(
    `SELECT id FROM clan_armies WHERE clan_id=${tribeOf(pair).legacyId}`,
  )
  const [modern] = await modernDb
    .select()
    .from(schema.tribeArmies)
    .where(eq(schema.tribeArmies.tribeId, tribeOf(pair).modernId))
  return { legacy: legacy!.id, modern: modern!.id }
}
const command = (form: 'return' | 'attack', path: string) => (pair: Pair) => ({
  legacy: async () =>
    pair.legacy.open('tribes.php?action=headquaters&hq=armies', { [form]: (await armyIds(pair)).legacy }),
  modern: async () =>
    pair.modern.act(`tribes.headquarters.${path}`, { armyId: (await armyIds(pair)).modern }),
})
for (const [label, army] of [
  ['w drodze od kwadransa', { minutes: 45 }],
  ['tuż przed celem', { minutes: 2 }],
  ['już na miejscu', { minutes: -20 }],
  ['stacjonująca u sojusznika', { minutes: -20, mission: 'defence' }],
] as const) {
  clanScenario({
    name: `kwatera główna: odwrót armii, ${label}`,
    before: async (pair) => {
      await enemy(pair).put({}, [{ pair: await companion(pair, 2) }])
      await tribeOf(pair).put({ ...arsenal, armies: [crows(pair, army)] }, [{ pair }])
    },
    extra: both,
    run: command('return', 'retreat'),
  })
}
clanScenario({
  name: 'kwatera główna: powrót armii oddaje sprzęt',
  before: async (pair) => {
    await enemy(pair).put({}, [{ pair: await companion(pair, 2) }])
    await tribeOf(pair).put({ ...arsenal, armies: [crows(pair, { returning: true, minutes: -1 })] }, [
      { pair },
    ])
  },
  run: (pair) => ({
    legacy: () =>
      pair.legacy.open('tribes.php?action=headquaters', { function: 'buyMercenaries', amount: 1 }),
    modern: () => pair.modern.act('tribes.headquarters.hireMercenaries', { amount: 1 }),
  }),
})

// --- wojna -----------------------------------------------------------------------------------------------

const RICH: Partial<TribeState> = {
  gold: 40_000,
  resources: { mithril: 3000, pine: 14, coal: 15, illani: 777, steel: 100 },
  mercenaries: 5,
  gear: { weapon: [4, 6, 2], armor: [10, 1, 7, 3], shield: [5], helmet: [2, 2], legs: [6, 3, 9] },
  pieces: [
    { kind: 'M', tier: 0, piece: 1, amount: 2 },
    { kind: 'R', tier: 2, piece: 7, amount: 3 },
    { kind: 'C', tier: 6, piece: 0, amount: 4 },
  ],
}
interface War {
  army?: Partial<ArmyState>
  victim?: Partial<TribeState>
  /** Sojusznik atakującego z tym samym hasłem. */
  ally?: Partial<ArmyState>
  /** Armia broniąca wroga. */
  guard?: Partial<ArmyState>
  winner?: Partial<TribeState>
}
/** Klan postaci idzie na wroga, być może z sojusznikiem, a wroga może bronić czwarty klan. */
const wage =
  ({ army, victim, ally, guard, winner }: War) =>
  async (pair: Pair) => {
    const general = await companion(pair, 1)
    const defender = await companion(pair, 2)
    const mateOfDefender = await companion(pair, 3)
    const helper = await companion(pair, 4)
    const guardian = await companion(pair, 5)
    const strong = { level: 3, strength: 21, agility: 13, endurance: 8 }
    await place(general, { player: strong })
    await place(defender, { player: { level: 2, endurance: 16.5, agility: 9 } })
    await place(mateOfDefender, { player: { level: 4, class: 'mage', willpower: 11.25, agility: 6 } })
    await place(helper, { player: { ...strong, strength: 34 } })
    await place(guardian, { player: { level: 3, strength: 12, agility: 4, endurance: 40 } })
    await enemy(pair).put({ ...RICH, ...victim }, [
      { pair: defender, grants: ALL_NOTIFY },
      { pair: mateOfDefender },
    ])
    await tribeOf(pair).put({ ...arsenal, ...winner, armies: [crows(pair, army)] }, [
      { pair: general, grants: ALL_NOTIFY },
      { pair, grants: ['headquartersManage'] },
    ])
    await friend(pair).put(
      { gold: 100, armies: ally ? [crows(pair, { name: 'Wrony', attack: 700, minutes: 0, ...ally })] : [] },
      [{ pair: helper, grants: ALL_NOTIFY }],
    )
    await tribeOf(pair, 3).put(
      {
        armies: guard ? [crows(pair, { name: 'Sowy', mission: 'defence', password: 'inne', ...guard })] : [],
      },
      [{ pair: guardian, grants: ALL_NOTIFY }],
    )
  }
const warResult = async (pair: Pair) =>
  together(
    clan(pair),
    enemy(pair).take('wróg'),
    friend(pair).take('sojusznik'),
    tribeOf(pair, 3).take('obrońca'),
    journal('przywódca', await companion(pair, 1)),
    journal('wrogi przywódca', await companion(pair, 2)),
    journal('sojusznik', await companion(pair, 4)),
    journal('obrońca', await companion(pair, 5)),
  )
const FORTRESS: TribeState['buildings'] = {
  fort: 1,
  palisade: 1,
  moat: 1,
  watchtower: 10,
  citadel: 1,
  fortifications: 1,
  walls: 1,
  drawbridge: 1,
  guardtower: 6,
  bastille: 2,
}
for (const [label, trials, war] of [
  ['wygrana', 200, {}],
  ['wygrana, gdy zwycięzca ma już takie fragmenty', 200, { winner: { pieces: RICH.pieces } }],
  [
    'wygrana nad klanem z machiną',
    200,
    { victim: { ...RICH, machine: { used: 5, directed: 100, ready: true } } },
  ],
  ['wygrana z sojusznikiem', 200, { ally: { minutes: -5 }, army: { minutes: -9 } }],
  ['sojusznik jeszcze w drodze', 60, { ally: { minutes: 5 } }],
  ['wygrana mimo armii obrońców', 60, { guard: {}, army: { attack: 5000 } }],
  ['przegrana', 3, { army: { attack: 10 } }],
  [
    'przegrana z sojusznikiem',
    3,
    {
      army: { attack: 10, minutes: -9 },
      ally: { attack: 10, minutes: -5 },
      victim: { ...RICH, buildings: FORTRESS },
    },
  ],
] as [string, number, War][]) {
  clanScenario({
    name: `wojna klanów: ${label}`,
    state: { player: { level: 5, strength: 30, agility: 11, endurance: 5 } },
    trials,
    before: wage(war),
    extra: warResult,
    crashes:
      'los raz na trzydzieści trzy zwycięstwa dawał dodatkowe fragmenty zapytaniem, które się wywracało',
    run: command('attack', 'attack'),
  })
}
/** Siła obu stron bliska sobie, więc wynik zależy od losu: z odsetka wygranych widać, jak ją liczyć. */
for (const [label, war] of [
  ['bez umocnień', { army: { attack: 60 } }],
  ['za murami', { army: { attack: 210 }, victim: { ...RICH, buildings: FORTRESS } }],
  ['z armią obrońców', { army: { attack: 250 }, guard: { defence: 77, attack: 13 } }],
  ['z sojusznikiem', { army: { attack: 20, minutes: -9 }, ally: { attack: 45, minutes: -5 } }],
] as [string, War][]) {
  clanScenario({
    name: `wojna klanów: wyrównana walka, ${label}`,
    state: { player: { level: 1, strength: 1, agility: 1, endurance: 1 } },
    trials: 200,
    before: wage(war),
    extra: async (pair) => {
      const { legacy, modern } = await enemy(pair).take('wróg')
      const lost = (flat: Extra['legacy']): Extra['legacy'] => ({
        'wróg obroniony': flat['wróg: gold'] === 40_000 ? 1 : 0,
      })
      return { legacy: lost(legacy), modern: lost(modern) }
    },
    crashes: 'jak wyżej',
    run: command('attack', 'attack'),
  })
}
