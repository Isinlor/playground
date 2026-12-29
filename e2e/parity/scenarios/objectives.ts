import { always, guarded, type Tactic } from '../fights.ts'
import { legacyRun } from '../legacy.ts'
import { modernDb } from '../modern.ts'
import { scenario } from '../scenario.ts'
import type { ItemState, State } from '../state.ts'
import { readWinners, type Winner } from '../winners.ts'

/** Walki z głównych celów gry: Strażnik Skarbu i strażnicy astralnych planów, ze statystykami prawdziwych zwycięzców. */

const TRIALS = 60
const worn = (type: ItemState['type'], name: string, fields: Partial<ItemState>): ItemState => ({
  name,
  type,
  durability: 640,
  maxDurability: 640,
  place: 'equipped',
  ...fields,
})
const SPELL = 'Deszcz meteorów'
type Player = State['player']
interface Champion {
  state: Partial<State>
  tactic: () => Tactic
}
const champion = (player: Player, items: ItemState[], tactic: () => Tactic): Champion => ({
  state: {
    player: { energy: 500, hp: player.maxHp, attack: 700, shooting: 700, dodge: 300, ...player },
    items,
    // Czary bojowe i obronne kupuje i przygotowuje tylko mag.
    spells: player.class === 'mage' ? [{ name: SPELL }, { name: 'Bastion mocy', equipped: true }] : [],
  },
  tactic,
})

const SHOP_ARROWS = [
  'Strzały bojowe',
  'Strzały długie',
  'Strzały haczykowe',
  'Strzały wojenne',
  'Strzały liściaste',
]
const arrows = (name: string, power: number, place: ItemState['place']): ItemState => ({
  ...worn('arrows', name, { power, minLevel: 1, durability: 35, maxDurability: 35 }),
  place,
})
/** Każdy kołczan innego rodzaju, bo PHP przy zmianie w walce wyrzuca resztę pęku. */
const quivers = [
  arrows('Strzały ząbkowane', 100, 'equipped'),
  ...['Strzały wężowe', ...SHOP_ARROWS].map((name, i) => arrows(name, 90 - 5 * i, 'backpack')),
]
const archery = (): Tactic => {
  const spare = ['Strzały wężowe', ...SHOP_ARROWS]
  return ({ arrows }) => {
    if (arrows) return 'normal'
    const next = spare.shift()
    return next ? { reload: next } : 'escape'
  }
}
const restful =
  (endurance: number): (() => Tactic) =>
  () =>
  ({ exhaustion }) =>
    exhaustion > endurance * 0.8 ? 'rest' : 'normal'

const MAGE_GEAR = [
  worn('cape', 'szata arcymaga', { power: 200, minLevel: 100 }),
  worn('staff', 'różdżka arcymaga', { power: 1, minLevel: 100 }),
]
const CHAMPIONS: Record<string, Champion> = {
  'wojownik z łukiem': champion(
    {
      class: 'warrior',
      race: 'dwarf',
      level: 219,
      maxHp: 2631,
      strength: 20041,
      agility: 4004,
      speed: 3,
      endurance: 26210,
    },
    [worn('bow', 'Łuk ćwiczebny', { power: 120, speedBonus: 60 }), ...quivers],
    archery,
  ),
  'wojownik odrobinę za słaby': champion(
    {
      class: 'warrior',
      race: 'dwarf',
      level: 205,
      maxHp: 2500,
      strength: 18500,
      agility: 3700,
      speed: 3,
      endurance: 24200,
    },
    [worn('bow', 'Łuk ćwiczebny', { power: 120, speedBonus: 60 }), ...quivers],
    archery,
  ),
  'barbarzyńca z mieczem i tarczą': champion(
    {
      class: 'barbarian',
      race: 'lizardman',
      level: 229,
      maxHp: 2979,
      strength: 26546,
      agility: 2714,
      speed: 1,
      endurance: 25370,
    },
    [
      worn('weapon', 'Miecz ze sklepu', { power: 100, minLevel: 100, speedBonus: 0 }),
      worn('shield', 'Tarcza ze sklepu', { power: 100, minLevel: 100, agilityPenalty: 30 }),
    ],
    restful(25370),
  ),
  'mag z drugiej połowy ery': champion(
    {
      class: 'mage',
      race: 'elf',
      level: 231,
      maxHp: 1395,
      mana: 96836,
      strength: 1,
      agility: 6423,
      speed: 2006,
      endurance: 2981,
      intelligence: 22843,
      willpower: 15891,
      magic: 6000,
    },
    MAGE_GEAR,
    () => always({ cast: SPELL }),
  ),
  'młodszy mag': champion(
    {
      class: 'mage',
      race: 'elf',
      level: 197,
      maxHp: 1191,
      mana: 81969,
      strength: 3,
      agility: 4177,
      speed: 1395,
      endurance: 2089,
      intelligence: 16007,
      willpower: 11316,
      magic: 5290,
      dodge: 126,
    },
    MAGE_GEAR,
    () => always({ cast: SPELL }),
  ),
  łotr: champion(
    {
      class: 'rogue',
      race: 'elf',
      level: 230,
      maxHp: 2300,
      strength: 12000,
      agility: 14000,
      speed: 9000,
      endurance: 12000,
    },
    [worn('bow', 'Łuk ćwiczebny', { power: 120, speedBonus: 60 }), ...quivers],
    archery,
  ),
  rzemieślnik: champion(
    {
      class: 'artisan',
      race: 'human',
      level: 230,
      maxHp: 2300,
      strength: 14000,
      agility: 9000,
      speed: 5000,
      endurance: 14000,
    },
    [worn('weapon', 'Miecz ze sklepu', { power: 100, minLevel: 100 })],
    restful(14000),
  ),
}
const { setSetting } = await import('@orodlin/server/core/settings')
/** Artefakt jest jeden na erę: dopóki leży w zamku, zwycięzca wybiera nagrodę. */
const treasure = (taken: boolean) => async () => {
  await legacyRun(
    `UPDATE settings SET value='${taken ? 'sword' : ''}' WHERE setting='item';
     UPDATE settings SET value='${taken ? 1 : ''}' WHERE setting='player'`,
  )
  await setSetting(modernDb, 'heroId', taken ? 1 : null)
}
/** Ucieczka po kilku ruchach: gracz wciąż stoi przed Strażnikiem. */
const flight = (): Tactic => always('normal', 'normal', 'escape')
const guardian = ({ state, tactic }: Champion, taken = false) => ({
  state: { ...state, player: { ...state.player, location: 'portal' as const } },
  before: treasure(taken),
  ...guarded(
    'portal.php?action1=fight',
    (player) => player.open('portal.php?action1=fight'),
    'portal.treasure.fight',
    tactic,
  ),
})
for (const [name, hero] of Object.entries(CHAMPIONS)) {
  scenario({ name: `Strażnik Skarbu: ${name}`, trials: TRIALS, ...guardian(hero) })
}
/** Te same decyzje, co w rozgrywce: atak, odpoczynek przy zmęczeniu, a pusty kołczan zastępują strzały innego rodzaju. */
const replay =
  ({ spell, state: { player, items } }: Winner): (() => Tactic) =>
  () => {
    const kinds = items.filter(({ type, place }) => type === 'arrows' && place === 'backpack')
    const spare = [...new Set(kinds.sort((a, b) => b.power! - a.power!).map(({ name }) => name))]
    const archer = items.some(({ type, place }) => type === 'bow' && place === 'equipped')
    return ({ exhaustion, arrows, mana }) => {
      if (exhaustion > player.endurance! * 0.8) return 'rest'
      if (spell) return mana > 0 ? { cast: spell } : 'escape'
      if (!archer || arrows) return 'normal'
      const next = spare.shift()
      return next ? { reload: next } : 'escape'
    }
  }
/**
 * PHP przy zmianie kołczanu w walce kasuje resztę pęku i zapomina poziom oraz cenę strzał, a nowa gra je zostawia.
 * Po każdy rodzaj gracz sięga raz, więc jeden kołczan wystarcza na tę samą walkę, a zużycie strzał da się porównać.
 */
const singleQuivers = (items: ItemState[]): ItemState[] => {
  const spare = items.filter(({ type, place }) => type === 'arrows' && place === 'backpack')
  const kinds = new Map(spare.map((item) => [item.name, item]))
  return [
    ...items.filter((item) => !spare.includes(item)),
    ...[...kinds.values()].map(({ name, power }) => arrows(name, power!, 'backpack')),
  ]
}
for (const winner of readWinners()) {
  const state = { ...winner.state, items: singleQuivers(winner.state.items) }
  scenario({
    name: `Strażnik Skarbu: ${winner.name} z ery ${winner.era} rozgrywki`,
    trials: TRIALS,
    ...guardian({ state, tactic: replay({ ...winner, state }) }),
  })
}
scenario({
  name: 'Strażnik Skarbu: ucieczka z walki',
  trials: TRIALS,
  ...guardian({ ...CHAMPIONS['barbarzyńca z mieczem i tarczą']!, tactic: flight }),
})
scenario({
  name: 'Strażnik Skarbu: skarb już zabrany',
  trials: 12,
  ...guardian(CHAMPIONS['młodszy mag']!, true),
})
scenario({
  name: 'Strażnik Skarbu: odwrót bez walki',
  state: { player: { location: 'portal', level: 50, hp: 100, maxHp: 100 } },
  legacy: (player) => player.open('portal.php?action1=retreat'),
  modern: (player) => player.act('portal.treasure.retreat'),
})

const plane = (tier: number, name: string, { state, tactic }: Champion, energy = 500) => {
  const step = `portals.php?step=${tier}`
  const fight = guarded(
    `${step}&go=fight`,
    async (player) => {
      await player.open(step)
      return player.open(`${step}&go=fight`)
    },
    'portal.plane.fight',
    tactic,
  )
  scenario({
    name: `astralny plan ${tier + 1}: ${name}`,
    trials: TRIALS,
    state: {
      ...state,
      player: { ...state.player, location: 'altara', energy },
      astralPlans: [{ kind: 'M', tier, amount: 1 }],
    },
    ...fight,
    modern: async (player) => {
      const outcome = await player.act('portal.plane.enter', { tier })
      return outcome.ok ? fight.modern(player) : outcome
    },
  })
}
for (let tier = 0; tier < 7; tier++) plane(tier, 'młodszy mag', CHAMPIONS['młodszy mag']!)
plane(0, 'wojownik z łukiem', CHAMPIONS['wojownik z łukiem']!)
plane(3, 'barbarzyńca z mieczem i tarczą', CHAMPIONS['barbarzyńca z mieczem i tarczą']!)
plane(6, 'łotr', CHAMPIONS.łotr!)
plane(6, 'mag prawie bez energii', CHAMPIONS['młodszy mag']!, 3)
plane(2, 'ucieczka', { ...CHAMPIONS['barbarzyńca z mieczem i tarczą']!, tactic: flight })
