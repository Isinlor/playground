import type {
  AstralKind,
  CharacterClass,
  Deity,
  Gender,
  ItemType,
  Location,
  PoisonKind,
  PotionType,
  Race,
  Resource,
  Skill,
  Stat,
  Town,
  WorldEvent,
} from '@orodlin/shared'

/** Stan gracza opisany jednym językiem dla obu wersji gry. */
export interface PlayerFields {
  race: Race
  class: CharacterClass
  gender: Gender
  deity: Deity | null
  homeland: Location
  location: Location
  level: number
  exp: number
  ap: number
  hp: number
  maxHp: number
  mana: number
  energy: number
  maxEnergy: number
  gold: number
  bank: number
  faith: number
  mapPieces: number
  age: number
  wins: number
  losses: number
  blessing: string | null
  blessingValue: number
  antidoteDynallca: number
  antidoteNutari: number
  antidoteIllani: number
  resurrectionCharm: number
}
export interface ItemState {
  name: string
  type: ItemType
  power?: number
  minLevel?: number
  agilityPenalty?: number
  speedBonus?: number
  /** Dla strzał: sztuki w ostatnim kołczanie. */
  durability?: number
  maxDurability?: number
  value?: number
  repairCost?: number
  magic?: boolean
  twoHanded?: boolean
  reinforced?: boolean
  poison?: number
  poisonKind?: PoisonKind | null
  amount?: number
  place?: 'backpack' | 'equipped'
}
export interface PotionState {
  name: string
  type: PotionType
  effect: string
  power: number
  amount: number
}
export type Craft = 'smithy' | 'sawmill' | 'jeweller' | 'alchemy'
export type Deposit = 'copper' | 'zinc' | 'tin' | 'iron' | 'coal'
export type Herb = 'illani' | 'illanias' | 'nutari' | 'dynallca'
export interface AstralPiece {
  kind: AstralKind
  tier: number
  piece: number
  amount: number
}
export interface AstralPlan {
  kind: AstralKind
  tier: number
  amount: number
}
export interface Work {
  craft: Craft
  plan: string
  variant: string
  used: number
  needed: number
}

export interface State {
  player: Partial<PlayerFields & Record<Stat | Skill, number>>
  resources: Partial<Record<Resource, number>>
  items: ItemState[]
  potions: PotionState[]
  /** Nazwy znanych czarów; `equipped` to te przygotowane do walki. */
  spells: { name: string; equipped?: boolean }[]
  plans: { craft: Craft; name: string }[]
  works: Work[]
  smelter: number
  licence: number
  deposits: Partial<Record<Deposit, number>>
  search: { deposit: Deposit; interval: number; daysLeft: number; reportsLeft: number } | null
  farms: { town: Town; lands: number; glasshouses: number; irrigation: number; creepers: number }[]
  /** `rich` to obszary, które dzięki dniowi urodzaju dadzą podwójny plon. */
  fields: { town: Town; herb: Herb; amount: number; age: number; rich?: number }[]
  trained: Partial<Record<Stat, number>>
  pieces: AstralPiece[]
  astralPlans: AstralPlan[]
  valars: number
}
/** Zdarzenie świata: ile resetów trwa jego działanie, ile echo oraz gdzie i czego dotyczy. */
export interface WorldEventState {
  name: WorldEvent
  main?: number
  after?: number
  location?: Location
  detail?: Deposit
}
export const BASE_PLAYER = {
  race: 'human',
  class: 'warrior',
  gender: 'male',
  deity: 'tartus',
  homeland: 'altara',
  location: 'altara',
  level: 1,
  exp: 0,
  ap: 0,
  hp: 15,
  maxHp: 15,
  mana: 6,
  energy: 100,
  maxEnergy: 10,
  gold: 1000,
  bank: 0,
  faith: 0,
  mapPieces: 0,
  age: 10,
  wins: 0,
  losses: 0,
  blessing: null,
  blessingValue: 0,
  antidoteDynallca: 0,
  antidoteNutari: 0,
  antidoteIllani: 0,
  resurrectionCharm: 0,
  strength: 3,
  agility: 3,
  intelligence: 3,
  willpower: 3,
  speed: 3,
  endurance: 3,
  attack: 0.01,
  shooting: 0.01,
  magic: 0.01,
  dodge: 0.01,
  leadership: 0.01,
  smithing: 0.01,
  fletching: 0.01,
  jewelling: 0.01,
  alchemy: 0.01,
  smelting: 0.01,
  mining: 0.01,
  lumberjacking: 0.01,
  herbalism: 0.01,
  breeding: 0.01,
  robbery: 0.01,
  espionage: 0.01,
} as const satisfies State['player']
export type FullPlayer = Required<State['player']>

export const EMPTY: Omit<State, 'player'> = {
  resources: {},
  items: [],
  potions: [],
  spells: [],
  plans: [],
  works: [],
  smelter: 0,
  licence: 0,
  deposits: {},
  search: null,
  farms: [],
  fields: [],
  trained: {},
  pieces: [],
  astralPlans: [],
  valars: 0,
}
export const FULL_QUIVER = 35

/** Spłaszczony stan: nazwa cechy → wartość. Brak klucza znaczy zero. */
export type Flat = Map<string, number | string>

/** Zamienia stan na zestaw porównywalnych liczb. Takie same przedmioty z różnych stosów liczą się razem. */
export function flatten(state: State): Flat {
  const flat: Flat = new Map()
  const set = (key: string, value: number | string | null | undefined | boolean) => {
    if (value === null || value === undefined || value === '' || value === 0 || value === false) return
    flat.set(key, typeof value === 'boolean' ? 1 : value)
  }
  const add = (key: string, value: number) => {
    const sum = ((flat.get(key) as number) ?? 0) + value
    if (sum) flat.set(key, sum)
  }
  for (const [key, value] of Object.entries(state.player)) set(key, value)
  for (const [key, value] of Object.entries(state.resources)) set(key, value)
  for (const item of state.items) {
    const place = item.place === 'equipped' ? ' (na sobie)' : ''
    const key = `${item.type} „${item.name}”${place}`
    const amount = item.type === 'arrows' ? (item.amount! - 1) * FULL_QUIVER + item.durability! : item.amount!
    add(`${key} sztuk`, amount)
    for (const field of ['power', 'minLevel', 'agilityPenalty', 'speedBonus', 'value'] as const) {
      add(`${key} ${field}`, (item[field] ?? 0) * amount)
    }
    if (item.type !== 'arrows' && !['ring', 'staff', 'cape'].includes(item.type)) {
      add(`${key} durability`, (item.durability ?? 0) * amount)
      add(`${key} maxDurability`, (item.maxDurability ?? 0) * amount)
      add(`${key} repairCost`, (item.repairCost ?? 0) * amount)
      add(`${key} twoHanded`, item.twoHanded ? amount : 0)
    }
    add(`${key} magic`, item.magic ? amount : 0)
    add(`${key} reinforced`, item.reinforced ? amount : 0)
    add(`${key} poison`, (item.poison ?? 0) * amount)
    if (item.poison) set(`${key} poisonKind`, item.poisonKind)
  }
  for (const potion of state.potions) {
    const key = `mikstura „${potion.name}”`
    add(`${key} sztuk`, potion.amount)
    add(`${key} power`, potion.power * potion.amount)
    set(`${key} type`, potion.type)
  }
  for (const spell of state.spells) set(`czar „${spell.name}”`, spell.equipped ? 'gotowy' : 'znany')
  for (const plan of state.plans) set(`plan ${plan.craft} „${plan.name}”`, 1)
  for (const work of state.works) {
    set(`praca ${work.craft}`, `${work.plan}/${work.variant}`)
    set(`praca ${work.craft} zużyto`, work.used)
    set(`praca ${work.craft} potrzeba`, work.needed)
  }
  set('huta', state.smelter)
  set('licencja', state.licence)
  for (const [key, value] of Object.entries(state.deposits)) set(`złoże ${key}`, value)
  if (state.search) {
    const { deposit, interval, daysLeft, reportsLeft } = state.search
    set('geolog', `${deposit}, co ${interval}, za ${daysLeft}, raportów ${reportsLeft}`)
  }
  for (const { town, ...farm } of state.farms) {
    for (const [key, value] of Object.entries(farm)) set(`farma ${town} ${key}`, value)
  }
  for (const field of state.fields) {
    const key = `pole ${field.town} ${field.herb} wiek ${field.age}`
    add(key, field.amount)
    add(`${key} urodzaj`, field.rich ?? 0)
  }
  for (const [key, value] of Object.entries(state.trained)) set(`trening ${key}`, value)
  for (const piece of state.pieces) add(`fragment ${piece.kind}${piece.tier}/${piece.piece}`, piece.amount)
  for (const plan of state.astralPlans) add(`plan astralny ${plan.kind}${plan.tier}`, plan.amount)
  set('valary', state.valars)
  return flat
}
