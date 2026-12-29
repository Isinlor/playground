import { execFile } from 'node:child_process'
import { promisify } from 'node:util'
import {
  type AstralKind,
  type ItemType,
  type PotionType,
  type Resource,
  STAT_GENITIVE,
  type Stat,
  type Town,
} from '@orodlin/shared'
import { createPool, type Pool } from 'mariadb'
import {
  type AstralPiece,
  type AstralPlan,
  BASE_PLAYER,
  type Craft,
  type Deposit,
  EMPTY,
  type FullPlayer,
  type Herb,
  type ItemState,
  type PotionState,
  type State,
} from './state.ts'

/** Oryginalna gra w PHP: rozmawia z nią przeglądarkowymi żądaniami, a stan ustawia i czyta w MySQL. */

const HOST = process.env.LEGACY_HOST ?? '172.18.0.2'
/** Zegar gry chodzi po polsku; baza w kontenerze musi go widzieć tak samo, bo PHP porównuje oba. */
const TIME_ZONE = new Intl.DateTimeFormat('en', { timeZone: 'Europe/Warsaw', timeZoneName: 'longOffset' })
  .formatToParts()
  .find(({ type }) => type === 'timeZoneName')!
  .value.replace('GMT', '')
/** Kontener ze starą grą; resety uruchamia w niej cron, a nie przeglądarka. */
export const CONTAINER = process.env.LEGACY_CONTAINER ?? 'orodlin-original'
export const legacyDb: Pool = createPool({
  host: HOST,
  user: 'root',
  database: 'orodlin',
  charset: 'utf8',
  multipleStatements: true,
  decimalAsNumber: true,
  bigIntAsNumber: true,
  insertIdAsNumber: true,
  dateStrings: true,
  connectionLimit: 8,
  sessionVariables: { time_zone: TIME_ZONE, tx_isolation: 'READ-COMMITTED' },
})
// Słabsza izolacja, bo przy kilku parach graczy naraz stara gra zakleszczałaby się o jedyną tabelę InnoDB.
await legacyDb.query(`SET GLOBAL time_zone='${TIME_ZONE}', GLOBAL tx_isolation='READ-COMMITTED'`)
type Loose = Record<string, unknown>
type Row = Record<string, never>
const quote = (value: unknown): string =>
  typeof value === 'number'
    ? String(value)
    : value === null
      ? 'NULL'
      : `'${String(value).replaceAll('\\', '\\\\').replaceAll("'", "\\'")}'`

export async function legacyRows<T = Loose>(sql: string): Promise<T[]> {
  return legacyDb.query<T[]>(sql)
}
export const legacyRun = (sql: string) => legacyDb.query(sql)
export const insert = (table: string, row: Loose) =>
  `INSERT INTO \`${table}\` (${Object.keys(row)
    .map((key) => `\`${key}\``)
    .join(',')}) VALUES (${Object.values(row).map(quote).join(',')})`

// --- słowniki --------------------------------------------------------------------------------------
const flip = <K extends string>(map: Record<K, string>) =>
  Object.fromEntries(Object.entries(map).map(([key, value]) => [value, key])) as Record<string, K>

const RACE = {
  human: 'Człowiek',
  elf: 'Elf',
  dwarf: 'Krasnolud',
  hobbit: 'Hobbit',
  lizardman: 'Jaszczuroczłek',
  gnome: 'Gnom',
}
const CLASS = {
  warrior: 'Wojownik',
  mage: 'Mag',
  barbarian: 'Barbarzyńca',
  rogue: 'rogue',
  artisan: 'Rzemieślnik',
}
const GENDER = { male: 'M', female: 'F' }
const DEITY = {
  tartus: 'Tartus',
  anea: 'Anea',
  meltis: 'Meltis',
  dintel: 'Dintel',
  yala: 'Yala',
  unrod: 'Unrod',
  luzubal: 'Luzubal',
  gulgard: 'Gulgard',
  artis: 'Artis',
  veldorn: 'Veldorn',
}
export const LOCATION = {
  altara: 'Altara',
  ardulith: 'Ardulith',
  town3: 'Town3',
  forest: 'Las',
  mountains: 'Góry',
  beach: 'beach',
  cave: 'cave',
  jail: 'Lochy',
  travel: 'Podróż',
  portal: 'Portal',
  astral_plane: 'Astralny plan',
}
const ITEM_TYPE = {
  weapon: 'W',
  bow: 'B',
  arrows: 'R',
  armor: 'A',
  helmet: 'H',
  legs: 'L',
  shield: 'S',
  staff: 'T',
  cape: 'C',
  ring: 'I',
} satisfies Record<ItemType, string>
export const POTION_TYPE = { healing: 'H', mana: 'M', poison: 'P', antidote: 'A' } satisfies Record<
  PotionType,
  string
>
const POISON = { dynallca: 'D', nutari: 'N', illani: 'I' }
const BLESSING = {
  strength: 'strength',
  agility: 'agility',
  intelligence: 'inteli',
  willpower: 'wisdom',
  speed: 'szyb',
  endurance: 'wytrz',
  hp: 'hp',
  attack: 'atak',
  shooting: 'shoot',
  dodge: 'unik',
  magic: 'magia',
  leadership: 'leadership',
  smithing: 'ability',
  fletching: 'fletcher',
  jewelling: 'jeweller',
  alchemy: 'alchemia',
  smelting: 'hutnictwo',
  mining: 'mining',
  lumberjacking: 'lumberjack',
  herbalism: 'herbalist',
  breeding: 'breeding',
}
/** Kolumny tabeli `players`, które przechodzą bez tłumaczenia wartości. */
const COLUMNS = {
  level: 'level',
  exp: 'exp',
  ap: 'ap',
  hp: 'hp',
  maxHp: 'max_hp',
  mana: 'pm',
  energy: 'energy',
  maxEnergy: 'max_energy',
  gold: 'credits',
  bank: 'bank',
  faith: 'pw',
  mapPieces: 'maps',
  age: 'age',
  wins: 'wins',
  losses: 'losses',
  blessingValue: 'blessval',
  antidoteDynallca: 'antidote_d',
  antidoteNutari: 'antidote_n',
  antidoteIllani: 'antidote_i',
  resurrectionCharm: 'resurect',
  strength: 'strength',
  agility: 'agility',
  intelligence: 'inteli',
  willpower: 'wisdom',
  speed: 'szyb',
  endurance: 'wytrz',
  attack: 'atak',
  shooting: 'shoot',
  magic: 'magia',
  dodge: 'unik',
  leadership: 'leadership',
  smithing: 'ability',
  fletching: 'fletcher',
  jewelling: 'jeweller',
  alchemy: 'alchemia',
  smelting: 'hutnictwo',
  mining: 'mining',
  lumberjacking: 'lumberjack',
  herbalism: 'herbalist',
  breeding: 'breeding',
  robbery: 'robbery',
  espionage: 'espionage',
} satisfies Partial<Record<keyof FullPlayer, string>>
/** Kolumny „Y/N” tabeli `players`. */
const FLAGS = {
  restedAtHome: 'houserest',
  asleep: 'rest',
  corePass: 'corepass',
} satisfies Partial<Record<keyof FullPlayer, string>>
const MINERAL: Partial<Record<Resource, string>> = {
  coal: 'coal',
  copper_ore: 'copperore',
  zinc_ore: 'zincore',
  tin_ore: 'tinore',
  iron_ore: 'ironore',
  crystal: 'crystal',
  adamantium: 'adamantium',
  meteor: 'meteor',
  copper: 'copper',
  bronze: 'bronze',
  brass: 'brass',
  iron: 'iron',
  steel: 'steel',
  pine: 'pine',
  hazel: 'hazel',
  yew: 'yew',
  elm: 'elm',
}
const HERB: Partial<Record<Resource, string>> = {
  illani: 'illani',
  illanias: 'illanias',
  nutari: 'nutari',
  dynallca: 'dynallca',
  illani_seeds: 'illani_seeds',
  illanias_seeds: 'illanias_seeds',
  nutari_seeds: 'nutari_seeds',
  dynallca_seeds: 'dynallca_seeds',
}
/** Nazwy surowców w PHP; tak samo nazywają się kolumny w `tribe_resources`. */
export const RESOURCE_COLUMN = { mithril: 'mithril', ...MINERAL, ...HERB } as Record<Resource, string>
export const legacyResource = (resource: Resource): string => RESOURCE_COLUMN[resource]
/** Tak nazywa towar tablica ogłoszeń na targu. */
const OFFER_NAME: Partial<Record<Resource, string>> = {
  mithril: 'Mithril',
  copper_ore: 'Ruda miedzi',
  zinc_ore: 'Ruda cynku',
  tin_ore: 'Ruda cyny',
  iron_ore: 'Ruda żelaza',
  coal: 'Bryły węgla',
  adamantium: 'Bryły adamantium',
  meteor: 'Meteoryt',
  crystal: 'Kryształy',
  copper: 'Sztabki miedzi',
  bronze: 'Sztabki brązu',
  brass: 'Sztabki mosiądzu',
  iron: 'Sztabki żelaza',
  steel: 'Sztabki stali',
  pine: 'Drewno sosnowe',
  hazel: 'Drewno z leszczyny',
  yew: 'Drewno cisowe',
  elm: 'Drewno z wiązu',
  illani: 'Illani',
  illanias: 'Illanias',
  nutari: 'Nutari',
  dynallca: 'Dynallca',
  illani_seeds: 'Nasiona Illani',
  illanias_seeds: 'Nasiona Illanias',
  nutari_seeds: 'Nasiona Nutari',
  dynallca_seeds: 'Nasiona Dynallca',
}
export const legacyOfferName = (resource: Resource): string => OFFER_NAME[resource]!
const offerTable = (resource: Resource) => (HERB[resource] ? 'hmarket' : 'pmarket')
const PLACE = { backpack: 'U', equipped: 'E', house: 'H', market: 'R' } as const
const CORE_STATUS = { idle: 'N', arena: 'A', market: 'S' } as const
const PLAN_TABLE: Record<Craft, string> = {
  smithy: 'smith',
  sawmill: 'mill',
  jeweller: 'jeweller',
  alchemy: 'alchemy_mill',
} as const satisfies Record<Craft, string>
/** Numer planu na sprzedaż w warsztacie. */
export async function shopPlan(craft: Craft, name: string): Promise<number> {
  const [row] = await legacyRows<{ id: number }>(
    `SELECT id FROM ${PLAN_TABLE[craft]} WHERE owner=0 AND name=${quote(name)}`,
  )
  return row!.id
}
const WORK_TABLE = { smithy: 'smith_work', sawmill: 'mill_work', jeweller: 'jeweller_work' } as const
const STAT_COLUMN: Record<Stat, string> = {
  strength: 'strength',
  agility: 'agility',
  intelligence: 'inteli',
  willpower: 'wisdom',
  speed: 'szyb',
  endurance: 'wytrz',
}
const HERB_NAME: Record<Herb, string> = {
  illani: 'illani',
  illanias: 'illanias',
  nutari: 'nutari',
  dynallca: 'dynallca',
}
/** Drewno albo cecha pierścienia w niedokończonej pracy; kuźnia zapisuje metal tak samo jak nowa gra. */
const WORK_VARIANT: Record<string, Record<string, string>> = {
  smithy: {},
  sawmill: { hazel: 'H', yew: 'Y', elm: 'E', reinforced: 'A', composite: 'C', '': '' },
  jeweller: STAT_GENITIVE,
}
const DEPOSITS: Deposit[] = ['copper', 'zinc', 'tin', 'iron', 'coal']
/** Zadania narzucane graczowi; te postacie mają je już za sobą. */
const QUESTS = [
  ...[1, 2, 3, 4, 5, 6, 7].map((n) => `miniquests/mquest_${n}`),
  'fabular_events/missing_ships/pirates',
  'awanturnik',
  'globalquests/sniedziad',
  'globalquests/philostone',
  'tutorial/tutorial_obowiazkowy',
  '20.04.2012-prorok',
]
const OWNED = [
  ['equipment', 'owner'],
  ['potions', 'owner'],
  ['czary', 'gracz'],
  ['smith', 'owner'],
  ['mill', 'owner'],
  ['jeweller', 'owner'],
  ['alchemy_mill', 'owner'],
  ['smith_work', 'owner'],
  ['mill_work', 'owner'],
  ['jeweller_work', 'owner'],
  ['smelter', 'owner'],
  ['lumberjack', 'owner'],
  ['mines', 'owner'],
  ['mines_search', 'player'],
  ['farms', 'owner'],
  ['farm', 'owner'],
  ['trained_stats', 'id'],
  ['log', 'owner'],
  ['jail', 'prisoner'],
  ['players_to_tribes', 'player_id'],
  ['pmarket', 'seller'],
  ['hmarket', 'seller'],
  ['amarket', 'seller'],
  ['vault', 'owner'],
  ['coresplayers', 'owner'],
  ['houses', 'owner'],
  ['houses', 'seller'],
] as const

export const equipmentRow = (owner: number, item: ItemState): Loose => ({
  owner,
  name: item.name,
  type: ITEM_TYPE[item.type],
  power: item.power ?? 0,
  minlev: item.minLevel ?? 1,
  zr: item.agilityPenalty ?? 0,
  szyb: item.speedBonus ?? 0,
  wt: item.durability ?? 1,
  maxwt: item.maxDurability ?? item.durability ?? 1,
  cost: item.marketPrice ?? item.value ?? 1,
  repair: item.repairCost ?? 0,
  magic: item.magic ? 'Y' : 'N',
  twohand: item.twoHanded ? 'Y' : 'N',
  wzmocnienie: item.reinforced ? 'Y' : 'N',
  poison: item.poison ?? 0,
  ptype: item.poisonKind ? POISON[item.poisonKind] : '',
  amount: item.amount ?? 1,
  status: PLACE[item.place ?? 'backpack'],
  location: LOCATION[item.town ?? 'altara'],
  lang: 'pl',
})

const readItem = (row: Row): ItemState => ({
  name: row.name!,
  type: flip(ITEM_TYPE)[row.type!]!,
  power: row.power,
  minLevel: row.minlev,
  agilityPenalty: row.zr,
  speedBonus: row.szyb,
  durability: row.wt,
  maxDurability: row.maxwt,
  value: row.cost,
  repairCost: row.repair,
  magic: row.magic === 'Y',
  twoHanded: row.twohand === 'Y',
  reinforced: row.wzmocnienie === 'Y',
  poison: row.poison,
  poisonKind: row.ptype ? flip(POISON)[row.ptype]! : null,
  amount: row.amount,
  place: flip(PLACE)[row.status!]!,
  town: row.status === 'H' ? (flip(LOCATION)[row.location!]! as Town) : null,
  marketPrice: row.status === 'R' ? row.cost! : null,
})
const readPotion = (row: Row): PotionState => ({
  name: row.name!,
  type: flip(POTION_TYPE)[row.type!]!,
  effect: row.efect!,
  power: row.power!,
  amount: row.amount!,
  marketPrice: row.status === 'R' ? row.cost! : null,
})
const readPiece = (row: Row): AstralPiece => ({
  kind: String(row.type)[0] as AstralKind,
  tier: Number(String(row.type).slice(1)),
  piece: row.number!,
  amount: row.amount!,
})
const readAstralPlan = (row: Row): AstralPlan => ({
  kind: String(row.name)[0] as AstralKind,
  tier: Number(String(row.name).slice(1)) - 1,
  amount: row.amount!,
})
/** Rzeczy leżące w klanie; jego zbrojownia nie pamięta wartości przedmiotów. */
export const readTribeItem = (row: Loose) => readItem({ ...row, cost: 1, status: 'U' } as unknown as Row)
export const readTribePotion = (row: Loose) => readPotion(row as Row)
export const readTribePiece = (row: Loose) => readPiece(row as Row)
export const readTribePlan = (row: Loose) => readAstralPlan(row as Row)

// --- gracz -----------------------------------------------------------------------------------------
const AGENT = 'parity'
export class LegacyPlayer {
  #cookies = new Map<string, string>()
  constructor(
    readonly id: number,
    readonly name: string,
    readonly email = `parity${id}@example.test`,
  ) {}

  // --- żądania ---
  async #fetch(path: string, form?: Record<string, string | number>): Promise<string> {
    const response = await fetch(`http://${HOST}/${path}`, {
      method: form ? 'POST' : 'GET',
      redirect: 'manual',
      headers: {
        'user-agent': AGENT,
        cookie: [...this.#cookies].map((pair) => pair.join('=')).join('; '),
        ...(form ? { 'content-type': 'application/x-www-form-urlencoded' } : {}),
      },
      ...(form
        ? {
            body: new URLSearchParams(
              Object.entries(form).map(([key, value]) => [key, String(value)]),
            ).toString(),
          }
        : {}),
    })
    for (const cookie of response.headers.getSetCookie()) {
      const [pair] = cookie.split(';')
      const at = pair!.indexOf('=')
      this.#cookies.set(pair!.slice(0, at), pair!.slice(at + 1))
    }
    const body = await response.text()
    if (!body && response.status === 200) throw new Error(`${path}: pusta strona`)
    if (response.status >= 500) throw new Error(`${path}: ${response.status}\n${body.slice(0, 500)}`)
    return body
  }
  /** Klika odnośnik albo wysyła formularz, jak gracz w przeglądarce. Zwraca treść strony. */
  open(path: string, form?: Record<string, string | number>): Promise<string> {
    return this.#fetch(path, form)
  }
  /** Numer sesji, w której PHP pamięta trwające przygody. */
  get session(): string {
    return this.#cookies.get('PHPSESSID')!
  }
  /** Zapomina o sesji, np. żeby porzucić rozpoczętą walkę, i loguje się od nowa. */
  async login(): Promise<void> {
    this.#cookies.clear()
    await legacyRun('DELETE FROM `DoS_Protect`')
    // Pierwsze logowanie nowego konta kończy się przekierowaniem, więc strona jest dopiero za nim.
    await this.#fetch('stats.php', { email: this.email, pass: 'root' })
    const page = await this.#fetch('stats.php')
    if (!page.includes(this.name))
      throw new Error(`Logowanie ${this.name} w PHP: ${plainText(page).slice(0, 500)}`)
  }

  /** Numer wiersza gracza, np. jego planu, przedmiotu albo zaczętej pracy; bez nazwy pierwszy z brzegu. */
  async own(table: (typeof OWNED)[number][0], name?: string): Promise<number> {
    const [, owner] = OWNED.find(([owned]) => owned === table)!
    const named = name === undefined ? '' : ` AND name=${quote(name)}`
    const [row] = await legacyRows<{ id: number }>(
      `SELECT id FROM \`${table}\` WHERE \`${owner}\`=${this.id}${named} ORDER BY id LIMIT 1`,
    )
    return row?.id ?? 0
  }

  // --- stan ---
  /** Zakłada konto tak, jak robi to `Player::create`. */
  async create(): Promise<void> {
    const { id } = this
    await legacyRun(
      [
        ...['players', 'minerals', 'herbs', 'statistics', 'premiumPoints', 'blackjack_stats'].map(
          (table) => `DELETE FROM \`${table}\` WHERE \`id\`=${id}`,
        ),
        `DELETE FROM rbacUsersGroups WHERE userId=${id}`,
        `DELETE FROM taken_quests WHERE player_id=${id}`,
        ...QUESTS.map((quest) => insert('taken_quests', { player_id: id, quest })),
        insert('players', { id, user: this.name, email: this.email, pass: '', lang: 'pl', logins: 50 }),
        `UPDATE players SET pass=(SELECT p FROM (SELECT pass AS p FROM players WHERE id=1) AS x) WHERE id=${id}`,
        ...['minerals', 'herbs', 'statistics', 'premiumPoints', 'blackjack_stats'].map(
          (table) => `INSERT INTO \`${table}\` (\`id\`) VALUES (${id})`,
        ),
      ].join(';'),
    )
    await this.put({ ...EMPTY, player: { ...BASE_PLAYER } })
    await this.login()
  }
  async put(state: State): Promise<void> {
    const { id } = this
    const p: FullPlayer = { ...BASE_PLAYER, ...state.player }
    const row: Loose = {
      rasa: RACE[p.race],
      klasa: CLASS[p.class],
      gender: GENDER[p.gender],
      deity: p.deity && DEITY[p.deity],
      homeland: LOCATION[p.homeland],
      miejsce: LOCATION[p.location],
      bless: p.blessing ? BLESSING[p.blessing as keyof typeof BLESSING] : '',
      platinum: state.resources.mithril ?? 0,
      fight: 0,
      immu: 'N',
      freeze: 0,
      ...Object.fromEntries(
        Object.entries(FLAGS).map(([key, column]) => [column, p[key as keyof typeof FLAGS] ? 'Y' : 'N']),
      ),
      ...Object.fromEntries(
        Object.entries(COLUMNS).map(([key, column]) => [column, p[key as keyof typeof COLUMNS]]),
      ),
    }
    const assign = (values: Loose) =>
      Object.entries(values)
        .map(([key, value]) => `\`${key}\`=${quote(value)}`)
        .join(',')
    const stock = (columns: Partial<Record<Resource, string>>) =>
      Object.fromEntries(
        Object.entries(columns).map(([key, column]) => [column, state.resources[key as Resource] ?? 0]),
      )
    const sql = [
      `UPDATE players SET ${assign(row)} WHERE id=${id}`,
      `UPDATE minerals SET ${assign(stock(MINERAL))} WHERE id=${id}`,
      // Karny reset postaci kasuje w PHP cały wiersz z ziołami.
      `INSERT IGNORE INTO herbs (id) VALUES (${id})`,
      `UPDATE herbs SET ${assign(stock(HERB))} WHERE id=${id}`,
      ...OWNED.map(([table, owner]) => `DELETE FROM \`${table}\` WHERE \`${owner}\`=${id}`),
      `DELETE FROM astral WHERE owner=${id} AND location='V'`,
      `DELETE FROM astral_plans WHERE owner=${id} AND location='V'`,
      ...state.items.map((item) => insert('equipment', equipmentRow(id, item))),
      ...state.potions.map((potion) =>
        insert('potions', {
          owner: id,
          name: potion.name,
          type: POTION_TYPE[potion.type],
          efect: potion.effect,
          power: potion.power,
          amount: potion.amount,
          status: potion.marketPrice ? 'R' : 'K',
          lang: 'pl',
          cost: potion.marketPrice ?? 0,
        }),
      ),
      ...state.spells.map(
        ({ name, equipped }) =>
          `INSERT INTO czary (nazwa,gracz,cena,poziom,typ,obr,status,lang) SELECT nazwa,${id},cena,poziom,typ,obr,'${equipped ? 'E' : 'U'}',lang FROM czary WHERE gracz=0 AND nazwa=${quote(name)}`,
      ),
      ...state.plans.map(({ craft, name }) => {
        const table = PLAN_TABLE[craft]
        const columns = {
          smithy: 'name,type,cost,amount,level,lang,twohand',
          sawmill: 'name,type,cost,amount,level,lang,twohand',
          jeweller: 'name,type,cost,level,bonus,lang',
          alchemy: 'name,illani,illanias,nutari,dynallca,cost,level,lang',
        }[craft]
        const extra = craft === 'alchemy' ? [',status', ",'N'"] : ['', '']
        return `INSERT INTO ${table} (owner,${columns}${extra[0]}) SELECT ${id},${columns}${extra[1]} FROM ${table} WHERE owner=0 AND name=${quote(name)}`
      }),
      ...state.works.map(({ craft, plan, variant, used, needed }) =>
        insert(WORK_TABLE[craft as keyof typeof WORK_TABLE], {
          owner: id,
          name: plan,
          n_energy: needed,
          u_energy: used,
          ...(craft === 'jeweller'
            ? { bonus: WORK_VARIANT.jeweller![variant], type: 'N' }
            : { mineral: WORK_VARIANT[craft]![variant] ?? variant }),
        }),
      ),
      ...(state.smelter ? [insert('smelter', { owner: id, level: state.smelter })] : []),
      ...(state.licence ? [insert('lumberjack', { owner: id, level: state.licence - 1 })] : []),
      ...(Object.keys(state.deposits).length
        ? [
            insert('mines', {
              owner: id,
              ...Object.fromEntries(DEPOSITS.map((deposit) => [deposit, state.deposits[deposit] ?? 0])),
            }),
          ]
        : []),
      ...(state.search
        ? [
            insert('mines_search', {
              player: id,
              days: state.search.daysLeft,
              mineral: state.search.deposit,
              searchdays: state.search.interval,
              times: state.search.reportsLeft,
            }),
          ]
        : []),
      ...state.farms.map((farm) =>
        insert('farms', {
          owner: id,
          lands: farm.lands,
          glasshouse: farm.glasshouses,
          irrigation: farm.irrigation,
          creeper: farm.creepers,
          place: LOCATION[farm.town],
        }),
      ),
      ...state.fields.map((field) =>
        insert('farm', {
          owner: id,
          amount: field.amount,
          name: HERB_NAME[field.herb],
          age: field.age,
          place: LOCATION[field.town],
          bonus_event: field.rich ?? 0,
        }),
      ),
      ...(Object.keys(state.trained).length
        ? [
            insert('trained_stats', {
              id,
              ...Object.fromEntries(
                Object.entries(state.trained).map(([stat, value]) => [STAT_COLUMN[stat as Stat], value]),
              ),
            }),
          ]
        : []),
      ...state.pieces.map(({ kind, tier, piece, amount }) =>
        insert('astral', { owner: id, type: `${kind}${tier}`, number: piece, amount, location: 'V' }),
      ),
      ...state.astralPlans.map(({ kind, tier, amount }) =>
        insert('astral_plans', { owner: id, name: `${kind}${tier + 1}`, amount, location: 'V' }),
      ),
      ...state.houses.map((house) =>
        insert('houses', {
          owner: house.salePrice ? 0 : id,
          seller: house.salePrice ? id : 0,
          cost: house.salePrice ?? 0,
          location: LOCATION[house.town],
          name: 'Zacisze',
          size: house.lands,
          build: house.rooms,
          bedroom: house.bedroom ? 'Y' : 'N',
          wardrobe: house.wardrobes,
          used: house.wardrobes + (house.bedroom ? 1 : 0),
          value: house.value,
          points: house.buildPoints,
          locatorleft: house.lodgerMovedOut ? 1 : 0,
        }),
      ),
      ...state.resourceOffers.map(({ resource, amount, marketPrice }) =>
        insert(offerTable(resource), {
          seller: id,
          nazwa: legacyOfferName(resource),
          ilosc: amount,
          cost: marketPrice,
          lang: 'pl',
        }),
      ),
      ...state.astralOffers.map(({ kind, tier, piece, amount, marketPrice }) =>
        insert('amarket', { seller: id, type: `${kind}${tier}`, number: piece, amount, cost: marketPrice }),
      ),
      ...state.bankDeposits.map(({ amount, interest, resetsLeft }) =>
        insert('vault', { owner: id, amount, type: interest, time: resetsLeft }),
      ),
      `DELETE FROM astral_bank WHERE owner=${id} AND location='V'`,
      ...(state.bankSafe ? [insert('astral_bank', { owner: id, level: state.bankSafe, location: 'V' })] : []),
      ...state.cores.map((core) =>
        insert('coresplayers', {
          owner: id,
          base: core.speciesId,
          petname: '',
          attack: core.attack,
          defence: core.defence,
          speed: core.speed,
          hp: core.hp,
          max_hp: core.maxHp,
          gender: core.gender === 'female' ? 'F' : 'M',
          age: core.age,
          rest: core.rest,
          fights: core.fights,
          status: core.status === 'outpost' ? 'N' : CORE_STATUS[core.status],
          inOutpost: core.status === 'outpost' ? 'Y' : 'N',
          prize: core.price ?? 0,
          place: core.separatePen ? '1' : null,
          wins: core.wins ?? 0,
          loses: core.losses ?? 0,
        }),
      ),
      `UPDATE premiumPoints SET premiumPoints=${state.valars} WHERE id=${id}`,
    ]
    await legacyRun(sql.join(';'))
  }
  async take(): Promise<State> {
    const { id } = this
    const results = await legacyDb.query<unknown[]>(
      [
        `SELECT * FROM players WHERE id=${id}`,
        `SELECT * FROM minerals WHERE id=${id}`,
        `SELECT * FROM herbs WHERE id=${id}`,
        `SELECT * FROM equipment WHERE owner=${id} AND status IN ('U','E','H','R') ORDER BY id`,
        `SELECT * FROM potions WHERE owner=${id} AND status IN ('K','R')`,
        `SELECT * FROM czary WHERE gracz=${id}`,
        `SELECT 'smithy' AS craft, name FROM smith WHERE owner=${id} UNION ALL SELECT 'sawmill', name FROM mill WHERE owner=${id}
         UNION ALL SELECT 'jeweller', name FROM jeweller WHERE owner=${id} UNION ALL SELECT 'alchemy', name FROM alchemy_mill WHERE owner=${id}`,
        `SELECT 'smithy' AS craft, name, n_energy, u_energy, mineral FROM smith_work WHERE owner=${id}
         UNION ALL SELECT 'sawmill', name, n_energy, u_energy, mineral FROM mill_work WHERE owner=${id}
         UNION ALL SELECT 'jeweller', name, n_energy, u_energy, bonus FROM jeweller_work WHERE owner=${id}`,
        `SELECT level FROM smelter WHERE owner=${id}`,
        `SELECT level FROM lumberjack WHERE owner=${id}`,
        `SELECT * FROM mines WHERE owner=${id}`,
        `SELECT * FROM mines_search WHERE player=${id}`,
        `SELECT * FROM farms WHERE owner=${id}`,
        `SELECT * FROM farm WHERE owner=${id}`,
        `SELECT * FROM trained_stats WHERE id=${id}`,
        `SELECT * FROM astral WHERE owner=${id} AND location='V'`,
        `SELECT * FROM astral_plans WHERE owner=${id} AND location='V'`,
        `SELECT * FROM houses WHERE owner=${id} OR (owner=0 AND seller=${id})`,
        `SELECT nazwa, ilosc, cost FROM pmarket WHERE seller=${id} UNION ALL SELECT nazwa, ilosc, cost FROM hmarket WHERE seller=${id}`,
        `SELECT * FROM amarket WHERE seller=${id}`,
        `SELECT * FROM vault WHERE owner=${id}`,
        `SELECT level FROM astral_bank WHERE owner=${id} AND location='V'`,
        `SELECT * FROM coresplayers WHERE owner=${id}`,
        `SELECT premiumPoints AS balance FROM premiumPoints WHERE id=${id}`,
      ].join(';'),
    )
    const [
      [player] = [],
      [minerals] = [],
      [herbs] = [],
      equipment,
      potions,
      spells,
      plans,
      works,
      [smelter] = [],
      [licence] = [],
      [mines] = [],
      [search] = [],
      farms,
      fields,
      [trained] = [],
      pieces,
      astralPlans,
      houses,
      resourceOffers,
      astralOffers,
      deposits,
      [safe] = [],
      cores,
      valars,
    ] = results as unknown as Record<string, never>[][]
    if (!player) throw new Error(`Brak gracza ${id} w PHP`)
    const places = flip(LOCATION)
    const stats = flip(STAT_COLUMN)
    const stock = (columns: Partial<Record<Resource, string>>, row: Record<string, never> | undefined) =>
      Object.fromEntries(Object.entries(columns).map(([key, column]) => [key, row?.[column] ?? 0]))
    return {
      player: {
        ...Object.fromEntries(
          Object.entries(COLUMNS).map(([key, column]) => [key, Number(player[column] ?? 0)]),
        ),
        race: flip(RACE)[player.rasa!]!,
        class: flip(CLASS)[player.klasa!]!,
        gender: flip(GENDER)[player.gender!]!,
        deity: player.deity ? flip(DEITY)[player.deity]! : null,
        homeland: places[player.homeland!]!,
        location: places[player.miejsce!]!,
        blessing: player.bless ? flip(BLESSING)[player.bless]! : null,
        ...Object.fromEntries(Object.entries(FLAGS).map(([key, column]) => [key, player[column] === 'Y'])),
      },
      resources: {
        mithril: player.platinum,
        ...stock(MINERAL, minerals),
        ...stock(HERB, herbs),
      },
      items: equipment!.map(readItem),
      potions: potions!.map(readPotion),
      spells: spells!.map((row) => ({ name: row.nazwa!, equipped: row.status === 'E' })),
      plans: plans!.map((row) => ({ craft: row.craft!, name: row.name! })),
      works: works!.map((row) => ({
        craft: row.craft!,
        plan: row.name!,
        variant: flip(WORK_VARIANT[row.craft!]!)[row.mineral!] ?? row.mineral!,
        used: row.u_energy!,
        needed: row.n_energy!,
      })),
      smelter: smelter?.level ?? 0,
      // Stara gra liczy licencje od zera.
      licence: licence ? licence.level! + 1 : 0,
      deposits: Object.fromEntries(DEPOSITS.map((deposit) => [deposit, mines?.[deposit] ?? 0])),
      search: search
        ? {
            deposit: search.mineral!,
            interval: search.searchdays!,
            daysLeft: search.days!,
            reportsLeft: search.times!,
          }
        : null,
      farms: farms!.map((row) => ({
        town: places[row.place!]! as Town,
        lands: row.lands!,
        glasshouses: row.glasshouse!,
        irrigation: row.irrigation!,
        creepers: row.creeper!,
      })),
      fields: fields!.map((row) => ({
        town: places[row.place!]! as Town,
        herb: String(row.name).toLowerCase() as Herb,
        amount: row.amount!,
        age: row.age!,
        rich: row.bonus_event!,
      })),
      trained: trained
        ? Object.fromEntries(Object.entries(stats).map(([column, stat]) => [stat, trained[column] ?? 0]))
        : {},
      pieces: pieces!.map(readPiece),
      astralPlans: astralPlans!.map(readAstralPlan),
      houses: houses!.map((row) => ({
        town: places[row.location!]! as Town,
        lands: row.size!,
        rooms: row.build!,
        bedroom: row.bedroom === 'Y',
        wardrobes: row.wardrobe!,
        value: row.value!,
        buildPoints: row.points!,
        salePrice: row.owner ? null : row.cost!,
        lodgerMovedOut: !!row.locatorleft,
      })),
      resourceOffers: resourceOffers!.map((row) => ({
        resource: flip(OFFER_NAME as Record<Resource, string>)[row.nazwa!]!,
        amount: row.ilosc!,
        marketPrice: row.cost!,
      })),
      astralOffers: astralOffers!.map((row) => ({
        kind: String(row.type)[0] as AstralKind,
        tier: Number(String(row.type).slice(1)),
        piece: row.number!,
        amount: row.amount!,
        marketPrice: row.cost!,
      })),
      bankDeposits: deposits!.map((row) => ({
        amount: row.amount!,
        interest: row.type!,
        resetsLeft: row.time!,
      })),
      bankSafe: safe?.level ?? 0,
      cores: cores!.map((row) => ({
        speciesId: row.base!,
        gender: row.gender === 'F' ? 'female' : 'male',
        attack: row.attack!,
        defence: row.defence!,
        speed: row.speed!,
        hp: row.hp!,
        maxHp: row.max_hp!,
        age: row.age!,
        rest: row.rest!,
        fights: row.fights!,
        status: row.inOutpost === 'Y' ? 'outpost' : flip(CORE_STATUS)[row.status!]!,
        price: row.status === 'S' ? row.prize! : null,
        separatePen: row.place !== null,
        wins: row.wins!,
        losses: row.loses!,
      })),
      valars: valars?.[0]?.balance ?? 0,
    }
  }
}
// --- świat -----------------------------------------------------------------------------------------
const inContainer = (command: string) =>
  promisify(execFile)('docker', ['exec', CONTAINER, 'sh', '-c', command], { maxBuffer: 2 ** 26 })

/** Stara gra pamięta wyniki niektórych zapytań nawet przez osiem godzin. */
export const forgetLegacyCache = () => inContainer('find /data/cache/adodb -name "*.cache" -delete')
/** Reset wykonywany przez cron: mały (`revive`) albo główny (`reset`). Wraca po nim pierwszy dzień ery, chyba że `keepDay`. */
export async function legacyReset(kind: 'small' | 'main', { keepDay = false } = {}): Promise<void> {
  const script = '/var/lib/orodlin/bin/reset.php'
  const { stdout } = await inContainer(`php -f ${script} ${kind === 'main' ? 'reset' : 'revive'}`)
  if (/Fatal error|SQL syntax/.test(stdout)) throw new Error(`reset starej gry: ${stdout.slice(0, 500)}`)
  if (keepDay) await forgetLegacyCache()
  else await setLegacyDay(1)
}
/** Dzień ery wpływa na ceny, a strony czytają go z pamięci podręcznej odświeżanej co cztery godziny. */
export async function setLegacyDay(day: number): Promise<void> {
  await legacyRun(`UPDATE settings SET value='${day}' WHERE setting='day'`)
  await forgetLegacyCache()
}
/** Tekst strony bez znaczników, do czytania przez człowieka. */
export const plainText = (html: string): string =>
  html
    .replaceAll(/<(script|style)[\s\S]*?<\/\1>/g, ' ')
    .replaceAll(/<[^>]*>/g, ' ')
    .replaceAll(/&nbsp;|\s+/g, ' ')
    .trim()
