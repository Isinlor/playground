/**
 * Tabele współdzielone przez wszystkie moduły gry. Tabele należące do jednej
 * dziedziny leżą w `modules/<dziedzina>/schema.ts`.
 */
import type {
  AstralKind,
  Blessing,
  CharacterClass,
  ContactKind,
  Deity,
  Gender,
  ItemPlace,
  ItemType,
  Location,
  LogCategory,
  NavTab,
  Permission,
  PoisonKind,
  PotionType,
  Race,
  Resource,
  Town,
  TribeGrants,
  VisitKind,
  WorldEvent,
} from '@orodlin/shared'
import { sql } from 'drizzle-orm'
import {
  bigint,
  boolean,
  check,
  doublePrecision,
  index,
  integer,
  jsonb,
  pgTable,
  primaryKey,
  smallint,
  text,
  timestamp,
  uniqueIndex,
} from 'drizzle-orm/pg-core'

export const id = () => integer('id').primaryKey().generatedByDefaultAsIdentity()
export const money = (name: string) => bigint(name, { mode: 'number' })
export const at = (name: string) => timestamp(name, { withTimezone: true, mode: 'date' })
export const createdAt = () => at('created_at').notNull().defaultNow()
const stat = (name: string) => doublePrecision(name).notNull().default(3)
const skill = (name: string, start = 0.01) => doublePrecision(name).notNull().default(start)

export interface PlayerPreferences {
  /** Szczegółowy zapis walk: gdy atakuję / gdy bronię się. */
  logAttacks: boolean
  logDefences: boolean
  tooltips: boolean
  notifyMail: boolean
  notifyLog: boolean
  showDescription: boolean
  graphBars: boolean
  theme: 'light' | 'dark'
  /** Zakładki górnego menu wybrane przez gracza (klucze z NAV_TABS). */
  tabs: NavTab[]
  /** Własne odnośniki w menu bocznym. */
  links: { label: string; url: string }[]
}
export const DEFAULT_PREFERENCES: PlayerPreferences = {
  logAttacks: false,
  logDefences: false,
  tooltips: true,
  notifyMail: true,
  notifyLog: true,
  showDescription: true,
  graphBars: true,
  theme: 'light',
  tabs: ['stats', 'bank', 'riches', 'equipment', 'market', 'arena'],
  links: [],
}

export const players = pgTable(
  'players',
  {
    id: id(),
    name: text('name').notNull(),
    email: text('email').notNull(),
    passwordHash: text('password_hash').notNull(),
    googleId: text('google_id').unique(),
    facebookId: text('facebook_id').unique(),
    createdAt: createdAt(),
    lastSeenAt: at('last_seen_at'),
    lastPage: text('last_page').notNull().default(''),
    lastIp: text('last_ip').notNull().default(''),
    logins: integer('logins').notNull().default(0),
    /** Liczba dni zamrożenia konta. */
    frozenDays: integer('frozen_days').notNull().default(0),
    referrerId: integer('referrer_id'),
    referrals: integer('referrals').notNull().default(0),

    race: text('race').$type<Race>(),
    class: text('class').$type<CharacterClass>(),
    gender: text('gender').$type<Gender>(),
    deity: text('deity').$type<Deity>(),
    homeland: text('homeland').$type<Location>(),
    location: text('location').$type<Location>().notNull().default('altara'),
    /** Ile razy zmieniano wyznanie: od tego zależy koszt kolejnej zmiany. */
    deityChanges: integer('deity_changes').notNull().default(0),
    avatar: text('avatar'),
    description: text('description').notNull().default(''),
    contacts: jsonb('contacts').$type<Partial<Record<ContactKind, string>>>().notNull().default({}),
    preferences: jsonb('preferences').$type<Partial<PlayerPreferences>>().notNull().default({}),

    level: integer('level').notNull().default(1),
    exp: money('exp').notNull().default(0),
    ap: integer('ap').notNull().default(10),
    hp: integer('hp').notNull().default(15),
    maxHp: integer('max_hp').notNull().default(15),
    mana: integer('mana').notNull().default(3),
    /** Może spaść poniżej zera, bo niektóre wydatki nie pytają, czy starczy sił. */
    energy: doublePrecision('energy').notNull().default(50),
    maxEnergy: doublePrecision('max_energy').notNull().default(0),
    /** Złoto w sakiewce. Może spaść poniżej zera tylko w wyniku grzywny. */
    gold: money('gold').notNull().default(0),
    bank: money('bank').notNull().default(10_000),
    faith: integer('faith').notNull().default(0),
    /** Fragmenty mapy skarbu, które prowadzą do portalu. */
    mapPieces: integer('map_pieces').notNull().default(0),
    age: integer('age').notNull().default(1),

    strength: stat('strength'),
    agility: stat('agility'),
    intelligence: stat('intelligence'),
    willpower: stat('willpower'),
    speed: stat('speed'),
    endurance: stat('endurance'),

    attack: skill('attack', 0.001),
    shooting: skill('shooting', 0.001),
    magic: skill('magic', 0.001),
    dodge: skill('dodge', 0.001),
    leadership: skill('leadership'),
    smithing: skill('smithing'),
    fletching: skill('fletching'),
    jewelling: skill('jewelling'),
    alchemy: skill('alchemy'),
    smelting: skill('smelting', 0.001),
    mining: skill('mining'),
    lumberjacking: skill('lumberjacking'),
    herbalism: skill('herbalism'),
    breeding: skill('breeding'),
    robbery: skill('robbery', 0.001),
    espionage: skill('espionage', 0.001),

    wins: integer('wins').notNull().default(0),
    losses: integer('losses').notNull().default(0),
    lastKilledId: integer('last_killed_id'),
    lastKilledName: text('last_killed_name'),
    lastKilledById: integer('last_killed_by_id'),
    lastKilledByName: text('last_killed_by_name'),

    blessing: text('blessing').$type<Blessing>(),
    blessingValue: integer('blessing_value').notNull().default(0),
    antidoteDynallca: integer('antidote_dynallca').notNull().default(0),
    antidoteNutari: integer('antidote_nutari').notNull().default(0),
    antidoteIllani: integer('antidote_illani').notNull().default(0),
    /** Resety, przez które działa mikstura wskrzeszenia. */
    resurrectionCharm: integer('resurrection_charm').notNull().default(0),
    /** Immunitet: gracz nie atakuje i nie może być atakowany. */
    immune: boolean('immune').notNull().default(false),
    /** W ilu sztukach zjawi się następny potwór na wyprawie; po ucieczce przed bandą piratów w tylu, ilu ich było. */
    packSize: integer('pack_size').notNull().default(1),
    /** Karnet na Polanę Chowańców. */
    corePass: boolean('core_pass').notNull().default(false),
    /** Czy dziś już odpoczywał w domu. */
    restedAtHome: boolean('rested_at_home').notNull().default(false),
    /** Śpi w domu albo w przytułku: wylogowany, dopóki nie zaloguje się ponownie. */
    asleep: boolean('asleep').notNull().default(false),
  },
  (t) => [
    uniqueIndex('players_name_unique').on(sql`lower(${t.name})`),
    uniqueIndex('players_email_unique').on(sql`lower(${t.email})`),
    index('players_last_seen_idx').on(t.lastSeenAt),
    index('players_location_idx').on(t.location),
    check('players_hp_check', sql`${t.hp} >= 0`),
    check('players_bank_check', sql`${t.bank} >= 0`),
  ],
)
export type Player = typeof players.$inferSelect
export const playerRef = (name = 'player_id') =>
  integer(name).references(() => players.id, { onDelete: 'cascade' })
/** Autor tekstu, który zostaje w grze także po usunięciu konta autora. */
export const authorRef = (name = 'author_id') =>
  integer(name).references(() => players.id, { onDelete: 'set null' })

export const sessions = pgTable(
  'sessions',
  {
    /** SHA-256 tokenu z ciasteczka; sam token nie jest nigdzie zapisany. */
    tokenHash: text('token_hash').primaryKey(),
    playerId: playerRef().notNull(),
    createdAt: createdAt(),
    expiresAt: at('expires_at').notNull(),
    ip: text('ip').notNull().default(''),
    userAgent: text('user_agent').notNull().default(''),
  },
  (t) => [index('sessions_player_idx').on(t.playerId)],
)

/** Liczniki dokonań gracza (osiągnięcia, statystyki krainy): jeden wiersz na (gracz, licznik). */
export const playerStatistics = pgTable(
  'player_statistics',
  {
    playerId: playerRef().notNull(),
    key: text('key').notNull(),
    value: integer('value').notNull().default(0),
  },
  (t) => [primaryKey({ columns: [t.playerId, t.key] })],
)

/** Surowce gracza: jeden wiersz na (gracz, surowiec). */
export const playerResources = pgTable(
  'player_resources',
  {
    playerId: playerRef().notNull(),
    resource: text('resource').$type<Resource>().notNull(),
    amount: money('amount').notNull().default(0),
  },
  (t) => [
    primaryKey({ columns: [t.playerId, t.resource] }),
    check('player_resources_amount_check', sql`${t.amount} >= 0`),
  ],
)

const itemStats = () => ({
  name: text('name').notNull(),
  type: text('type').$type<ItemType>().notNull(),
  power: integer('power').notNull().default(0),
  minLevel: integer('min_level').notNull().default(1),
  /** Procentowa kara do zręczności (ujemna = premia). */
  agilityPenalty: integer('agility_penalty').notNull().default(0),
  speedBonus: integer('speed_bonus').notNull().default(0),
  /** Bieżąca i maksymalna wytrzymałość. Dla strzał: liczba sztuk w kołczanie. */
  durability: integer('durability').notNull().default(0),
  maxDurability: integer('max_durability').notNull().default(0),
  repairCost: integer('repair_cost').notNull().default(0),
  /** Wartość przedmiotu, od której liczona jest cena odsprzedaży. */
  value: money('value').notNull().default(0),
  twoHanded: boolean('two_handed').notNull().default(false),
  magic: boolean('magic').notNull().default(false),
})

export type Shop = 'weapons' | 'armor' | 'bows' | 'tower'
/** Oferta sklepów: dawne wiersze `equipment` z owner=0 oraz tabele `bows` i `mage_items`. */
export const itemCatalog = pgTable('item_catalog', {
  id: id(),
  shop: text('shop').$type<Shop>().notNull(),
  ...itemStats(),
})

export const items = pgTable(
  'items',
  {
    id: id(),
    /** Właścicielem jest albo gracz, albo klan (zbrojownia). */
    ownerId: playerRef('owner_id'),
    tribeId: integer('tribe_id').references(() => tribes.id, { onDelete: 'cascade' }),
    place: text('place').$type<ItemPlace>().notNull().default('backpack'),
    amount: integer('amount').notNull().default(1),
    ...itemStats(),
    /** Wzmocniony (hartowany) przez rzemieślnika. */
    reinforced: boolean('reinforced').notNull().default(false),
    poison: integer('poison').notNull().default(0),
    poisonKind: text('poison_kind').$type<PoisonKind>(),
    /** Cena jednostkowa, gdy place = 'market'. */
    marketPrice: money('market_price'),
    /** Miasto, w którym stoi szafa z przedmiotem, gdy place = 'house'. */
    town: text('town').$type<Town>(),
  },
  (t) => [
    index('items_owner_idx').on(t.ownerId, t.place),
    index('items_tribe_idx').on(t.tribeId),
    index('items_market_idx').on(t.type).where(sql`${t.place} = 'market'`),
    check('items_owner_check', sql`num_nonnulls(${t.ownerId}, ${t.tribeId}) = 1`),
    check('items_amount_check', sql`${t.amount} > 0`),
    check('items_market_check', sql`(${t.place} = 'market') = (${t.marketPrice} is not null)`),
    check('items_town_check', sql`${t.place} = 'house' or ${t.town} is null`),
  ],
)
export type Item = typeof items.$inferSelect

export const potionCatalog = pgTable('potion_catalog', {
  id: id(),
  name: text('name').notNull(),
  type: text('type').$type<PotionType>().notNull(),
  effect: text('effect').notNull(),
  power: integer('power').notNull(),
  /** Stan magazynowy apteki; rośnie przy każdym resecie. */
  stock: integer('stock').notNull().default(0),
  /** Czy sprzedawana w aptece (status 'S' w dawnej bazie). */
  sold: boolean('sold').notNull().default(false),
})

export const potions = pgTable(
  'potions',
  {
    id: id(),
    ownerId: playerRef('owner_id'),
    tribeId: integer('tribe_id').references(() => tribes.id, { onDelete: 'cascade' }),
    name: text('name').notNull(),
    type: text('type').$type<PotionType>().notNull(),
    effect: text('effect').notNull(),
    power: integer('power').notNull(),
    amount: integer('amount').notNull().default(1),
    marketPrice: money('market_price'),
  },
  (t) => [
    index('potions_owner_idx').on(t.ownerId),
    index('potions_tribe_idx').on(t.tribeId),
    check('potions_owner_check', sql`num_nonnulls(${t.ownerId}, ${t.tribeId}) = 1`),
    check('potions_amount_check', sql`${t.amount} > 0`),
  ],
)
export type Potion = typeof potions.$inferSelect

/** `utility` = czary rzemieślnicze: utwardzenie, ulepszenie i umagicznienie przedmiotu. */
export type SpellKind = 'battle' | 'defence' | 'utility'
export const spells = pgTable('spells', {
  id: id(),
  name: text('name').notNull(),
  kind: text('kind').$type<SpellKind>().notNull(),
  price: money('price').notNull(),
  level: integer('level').notNull(),
  /** Mnożnik obrażeń lub obrony. */
  power: doublePrecision('power').notNull(),
})
export const playerSpells = pgTable(
  'player_spells',
  {
    playerId: playerRef().notNull(),
    spellId: integer('spell_id')
      .notNull()
      .references(() => spells.id, { onDelete: 'cascade' }),
    equipped: boolean('equipped').notNull().default(false),
  },
  (t) => [primaryKey({ columns: [t.playerId, t.spellId] })],
)

export const monsters = pgTable(
  'monsters',
  {
    id: id(),
    name: text('name').notNull(),
    level: integer('level').notNull(),
    hp: integer('hp').notNull(),
    agility: doublePrecision('agility').notNull(),
    strength: doublePrecision('strength').notNull(),
    speed: doublePrecision('speed').notNull(),
    endurance: doublePrecision('endurance').notNull(),
    expMin: integer('exp_min').notNull(),
    expMax: integer('exp_max').notNull(),
    goldMin: integer('gold_min').notNull(),
    goldMax: integer('gold_max').notNull(),
    description: text('description').notNull().default(''),
    avatar: text('avatar'),
    /** Okolica, w której potwór się pojawia; null = tylko w zdarzeniach globalnych. */
    location: text('location').$type<Location>(),
  },
  (t) => [index('monsters_location_idx').on(t.location, t.level)],
)
export type Monster = typeof monsters.$inferSelect

export const astralPieces = pgTable(
  'astral_pieces',
  {
    id: id(),
    ownerId: playerRef('owner_id'),
    tribeId: integer('tribe_id').references(() => tribes.id, { onDelete: 'cascade' }),
    kind: text('kind').$type<AstralKind>().notNull(),
    /** Który przedmiot astralny (dawna cyfra w `type`, np. M3). */
    tier: smallint('tier').notNull(),
    /** Numer fragmentu; gotowe komponenty mają zawsze 0. */
    piece: smallint('piece').notNull().default(0),
    amount: integer('amount').notNull().default(1),
  },
  (t) => [
    uniqueIndex('astral_pieces_player_unique')
      .on(t.ownerId, t.kind, t.tier, t.piece)
      .where(sql`${t.ownerId} is not null`),
    uniqueIndex('astral_pieces_tribe_unique')
      .on(t.tribeId, t.kind, t.tier, t.piece)
      .where(sql`${t.tribeId} is not null`),
    check('astral_pieces_owner_check', sql`num_nonnulls(${t.ownerId}, ${t.tribeId}) = 1`),
    check('astral_pieces_amount_check', sql`${t.amount} > 0`),
  ],
)
/** Kompletne plany złożone z fragmentów (dawne `astral_plans`). */
export const astralPlans = pgTable(
  'astral_plans',
  {
    id: id(),
    ownerId: playerRef('owner_id'),
    tribeId: integer('tribe_id').references(() => tribes.id, { onDelete: 'cascade' }),
    kind: text('kind').$type<AstralKind>().notNull(),
    tier: smallint('tier').notNull(),
    amount: integer('amount').notNull().default(1),
  },
  (t) => [
    uniqueIndex('astral_plans_player_unique')
      .on(t.ownerId, t.kind, t.tier)
      .where(sql`${t.ownerId} is not null`),
    uniqueIndex('astral_plans_tribe_unique')
      .on(t.tribeId, t.kind, t.tier)
      .where(sql`${t.tribeId} is not null`),
    check('astral_plans_owner_check', sql`num_nonnulls(${t.ownerId}, ${t.tribeId}) = 1`),
    check('astral_plans_amount_check', sql`${t.amount} > 0`),
  ],
)

export const logEntries = pgTable(
  'log_entries',
  {
    id: id(),
    playerId: playerRef().notNull(),
    category: text('category').$type<LogCategory>().notNull().default('other'),
    /** BBCode; nigdy surowy HTML. */
    body: text('body').notNull(),
    createdAt: createdAt(),
    readAt: at('read_at'),
    /** Zapisanych wpisów nie usuwa ani czyszczenie dziennika, ani reset. */
    saved: boolean('saved').notNull().default(false),
  },
  (t) => [index('log_entries_player_idx').on(t.playerId, t.createdAt)],
)

/** Wyrazy, które `censor` zamienia na „[kwiatek]”. */
export const badWords = pgTable('bad_words', { word: text('word').primaryKey() })

/** Ustawienia i zmienny stan świata. */
export const settings = pgTable('settings', {
  key: text('key').primaryKey(),
  value: jsonb('value').notNull(),
})

export const unvisited = pgTable(
  'unvisited',
  {
    playerId: playerRef().notNull(),
    kind: text('kind').$type<VisitKind>().notNull(),
    element: text('element').notNull().default(''),
  },
  (t) => [primaryKey({ columns: [t.playerId, t.kind, t.element] })],
)

export const roles = pgTable('roles', {
  id: id(),
  femaleName: text('female_name').notNull(),
  maleName: text('male_name').notNull(),
  pluralName: text('plural_name').notNull(),
  description: text('description').notNull().default(''),
  femaleIcon: text('female_icon').notNull(),
  maleIcon: text('male_icon').notNull(),
  /** Nadawana automatycznie nowym graczom. */
  isDefault: boolean('is_default').notNull().default(false),
  showPanel: boolean('show_panel').notNull().default(false),
  showInStaffList: boolean('show_in_staff_list').notNull().default(false),
  isFunctional: boolean('is_functional').notNull().default(false),
  sort: integer('sort').notNull().default(9999),
})
export const rolePermissions = pgTable(
  'role_permissions',
  {
    roleId: integer('role_id')
      .notNull()
      .references(() => roles.id, { onDelete: 'cascade' }),
    permission: text('permission').$type<Permission>().notNull(),
    /** Jawna odmowa wygrywa z przyznaniem w innej roli. */
    allowed: boolean('allowed').notNull().default(true),
  },
  (t) => [primaryKey({ columns: [t.roleId, t.permission] })],
)
export const playerRoles = pgTable(
  'player_roles',
  {
    playerId: playerRef().notNull(),
    roleId: integer('role_id')
      .notNull()
      .references(() => roles.id, { onDelete: 'cascade' }),
    isMain: boolean('is_main').notNull().default(false),
  },
  (t) => [
    primaryKey({ columns: [t.playerId, t.roleId] }),
    uniqueIndex('player_roles_main_unique').on(t.playerId).where(sql`${t.isMain}`),
  ],
)

export const tribes = pgTable('tribes', {
  id: id(),
  name: text('name').notNull().unique(),
  tag: text('tag').notNull().default(''),
  ownerId: integer('owner_id')
    .notNull()
    .unique()
    .references(() => players.id),
  website: text('website').notNull().default(''),
  logo: text('logo'),
  publicMessage: text('public_message').notNull().default(''),
  privateMessage: text('private_message').notNull().default(''),
  wins: integer('wins').notNull().default(0),
  losses: integer('losses').notNull().default(0),
  generals: integer('generals').notNull().default(0),
  mercenaries: integer('mercenaries').notNull().default(0),
  gold: money('gold').notNull().default(0),
  createdAt: createdAt(),
})
export type Tribe = typeof tribes.$inferSelect
export const tribeRanks = pgTable('tribe_ranks', {
  id: id(),
  tribeId: integer('tribe_id')
    .notNull()
    .references(() => tribes.id, { onDelete: 'cascade' }),
  name: text('name').notNull(),
  tagSuffix: text('tag_suffix').notNull().default(''),
  permissions: jsonb('permissions').$type<TribeGrants>().notNull().default({}),
})
export const tribeMembers = pgTable(
  'tribe_members',
  {
    playerId: playerRef().primaryKey(),
    tribeId: integer('tribe_id')
      .notNull()
      .references(() => tribes.id, { onDelete: 'cascade' }),
    rankId: integer('rank_id').references(() => tribeRanks.id, { onDelete: 'set null' }),
    joinedAt: at('joined_at').notNull().defaultNow(),
    /** false = podanie czeka na rozpatrzenie. */
    active: boolean('active').notNull().default(false),
    petition: text('petition').notNull().default(''),
    inBarracks: boolean('in_barracks').notNull().default(false),
  },
  (t) => [index('tribe_members_tribe_idx').on(t.tribeId)],
)
export const tribeResources = pgTable(
  'tribe_resources',
  {
    tribeId: integer('tribe_id')
      .notNull()
      .references(() => tribes.id, { onDelete: 'cascade' }),
    resource: text('resource').$type<Resource>().notNull(),
    amount: money('amount').notNull().default(0),
  },
  (t) => [
    primaryKey({ columns: [t.tribeId, t.resource] }),
    check('tribe_resources_amount_check', sql`${t.amount} >= 0`),
  ],
)
export const tribeBuildings = pgTable(
  'tribe_buildings',
  {
    tribeId: integer('tribe_id')
      .notNull()
      .references(() => tribes.id, { onDelete: 'cascade' }),
    type: text('type').notNull(),
    energyNeeded: integer('energy_needed').notNull().default(0),
    amount: integer('amount').notNull().default(0),
    finished: boolean('finished').notNull().default(false),
  },
  (t) => [primaryKey({ columns: [t.tribeId, t.type] })],
)

export const jailSentences = pgTable('jail_sentences', {
  playerId: playerRef().primaryKey(),
  verdict: text('verdict').notNull(),
  /** Pozostały wyrok, liczony w resetach. */
  duration: integer('duration').notNull(),
  baseDuration: integer('base_duration').notNull(),
  /** Kaucja, za którą ktoś może wykupić więźnia. */
  bail: money('bail').notNull().default(0),
  /** Gdzie wpadł więzień; od tego zależy miasto, w którym wyjdzie na wolność. */
  arrestedAt: text('arrested_at').$type<Location>().notNull(),
  canEscape: boolean('can_escape').notNull().default(false),
  escapeAttempts: integer('escape_attempts').notNull().default(0),
  createdAt: createdAt(),
})

/** Globalne zdarzenia losowe wpływające na mechanikę całego świata. */
export const worldEvents = pgTable('world_events', {
  name: text('name').$type<WorldEvent>().primaryKey(),
  good: boolean('good').notNull(),
  /** Resety pełnego działania, a po nich resety „echa” zdarzenia. */
  mainResets: integer('main_resets').notNull().default(0),
  afterResets: integer('after_resets').notNull().default(0),
  location: text('location').$type<Location>(),
  detail: text('detail'),
})

/**
 * Trwający przebieg wymagający decyzji gracza (walka turowa, wędrówka, zadanie).
 * Zastępuje zmienne sesyjne PHP; stan opisuje moduł, który go utworzył.
 */
export const encounters = pgTable('encounters', {
  playerId: playerRef().primaryKey(),
  kind: text('kind').notNull(),
  /** Ścieżka w interfejsie, do której klient kieruje gracza. */
  path: text('path').notNull(),
  state: jsonb('state').$type<unknown>().notNull(),
  startedAt: at('started_at').notNull().defaultNow(),
})
