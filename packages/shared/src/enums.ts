/** Słowniki wspólne dla serwera i klienta. Klucze trafiają do bazy, etykiety do interfejsu. */

export const LOCATIONS = [
  'altara',
  'ardulith',
  'town3',
  'forest',
  'mountains',
  'beach',
  'cave',
  'jail',
  'travel',
  'portal',
  'astral_plane',
] as const
export type Location = (typeof LOCATIONS)[number]

export const TOWNS = ['altara', 'ardulith', 'town3'] as const satisfies readonly Location[]
export type Town = (typeof TOWNS)[number]
export const isTown = (location: Location): location is Town =>
  (TOWNS as readonly Location[]).includes(location)

export const LOCATION_LABELS: Record<Location, string> = {
  altara: 'Meredith',
  ardulith: 'Agarakar',
  town3: 'Piracka Przystań',
  forest: 'Las Krętych Ścieżek',
  mountains: 'Góry Migotliwe',
  beach: 'Plaża',
  cave: 'Grota Piratów',
  jail: 'Lochy',
  travel: 'Podróż',
  portal: 'Portal',
  astral_plane: 'Astralny plan',
}

export const RACES = ['human', 'elf', 'dwarf', 'hobbit', 'lizardman', 'gnome'] as const
export type Race = (typeof RACES)[number]
export const RACE_LABELS: Record<Race, string> = {
  human: 'Człowiek',
  elf: 'Elf',
  dwarf: 'Krasnolud',
  hobbit: 'Hobbit',
  lizardman: 'Jaszczuroczłek',
  gnome: 'Gnom',
}

export const CLASSES = ['warrior', 'mage', 'barbarian', 'rogue', 'artisan'] as const
export type CharacterClass = (typeof CLASSES)[number]
export const CLASS_LABELS: Record<CharacterClass, string> = {
  warrior: 'Wojownik',
  mage: 'Mag',
  barbarian: 'Barbarzyńca',
  rogue: 'Łotrzyk',
  artisan: 'Rzemieślnik',
}

export const GENDERS = ['male', 'female'] as const
export type Gender = (typeof GENDERS)[number]
export const GENDER_LABELS: Record<Gender, string> = { male: 'Mężczyzna', female: 'Kobieta' }

export const DEITIES = [
  'tartus',
  'anea',
  'meltis',
  'dintel',
  'yala',
  'unrod',
  'luzubal',
  'gulgard',
  'artis',
  'veldorn',
] as const
export type Deity = (typeof DEITIES)[number]
export const DEITY_LABELS: Record<Deity, string> = {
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
/** Biernik, np. „wiara w Tartusa”. */
export const DEITY_ACCUSATIVE: Record<Deity, string> = {
  tartus: 'Tartusa',
  anea: 'Aneę',
  meltis: 'Meltis',
  dintel: 'Dintel',
  yala: 'Yalę',
  unrod: 'Unroda',
  luzubal: 'Luzubala',
  gulgard: 'Gulgarda',
  artis: 'Artis',
  veldorn: 'Veldorna',
}

export const STATS = ['strength', 'agility', 'intelligence', 'willpower', 'speed', 'endurance'] as const
export type Stat = (typeof STATS)[number]
export const STAT_LABELS: Record<Stat, string> = {
  strength: 'Siła',
  agility: 'Zręczność',
  intelligence: 'Inteligencja',
  willpower: 'Siła woli',
  speed: 'Szybkość',
  endurance: 'Wytrzymałość',
}
/** Dopełniacz; tak nazywane są pierścienie („pierścień ucznia siły”). */
export const STAT_GENITIVE: Record<Stat, string> = {
  strength: 'siły',
  agility: 'zręczności',
  intelligence: 'inteligencji',
  willpower: 'siły woli',
  speed: 'szybkości',
  endurance: 'wytrzymałości',
}

export const COMBAT_SKILLS = ['attack', 'shooting', 'magic', 'dodge', 'leadership'] as const
export const CRAFT_SKILLS = [
  'smithing',
  'fletching',
  'jewelling',
  'alchemy',
  'smelting',
  'mining',
  'lumberjacking',
  'herbalism',
  'breeding',
] as const
export const ROGUE_SKILLS = ['robbery', 'espionage'] as const
export const SKILLS = [...COMBAT_SKILLS, ...CRAFT_SKILLS, ...ROGUE_SKILLS] as const
export type Skill = (typeof SKILLS)[number]
export const SKILL_LABELS: Record<Skill, string> = {
  attack: 'Walka bronią',
  shooting: 'Strzelectwo',
  magic: 'Rzucanie czarów',
  dodge: 'Uniki',
  leadership: 'Dowodzenie',
  smithing: 'Kowalstwo',
  fletching: 'Stolarstwo',
  jewelling: 'Jubilerstwo',
  alchemy: 'Alchemia',
  smelting: 'Hutnictwo',
  mining: 'Górnictwo',
  lumberjacking: 'Drwalnictwo',
  herbalism: 'Zielarstwo',
  breeding: 'Hodowla',
  robbery: 'Złodziejstwo',
  espionage: 'Szpiegostwo',
}

export const ITEM_TYPES = [
  'weapon',
  'bow',
  'arrows',
  'armor',
  'helmet',
  'legs',
  'shield',
  'staff',
  'cape',
  'ring',
] as const
export type ItemType = (typeof ITEM_TYPES)[number]
export const ITEM_TYPE_LABELS: Record<ItemType, string> = {
  weapon: 'Broń',
  bow: 'Łuk',
  arrows: 'Strzały',
  armor: 'Zbroja',
  helmet: 'Hełm',
  legs: 'Nagolenniki',
  shield: 'Tarcza',
  staff: 'Różdżka',
  cape: 'Szata',
  ring: 'Pierścień',
}

export const ITEM_PLACES = ['backpack', 'equipped', 'house', 'market'] as const
export type ItemPlace = (typeof ITEM_PLACES)[number]

export const POTION_TYPES = ['healing', 'mana', 'poison', 'antidote'] as const
export type PotionType = (typeof POTION_TYPES)[number]
export const POTION_TYPE_LABELS: Record<PotionType, string> = {
  healing: 'Mikstury lecznicze',
  mana: 'Mikstury many',
  poison: 'Trucizny',
  antidote: 'Antidota',
}

/** Rodzaj trucizny na ostrzu = zioło, z którego ją uwarzono. */
export const POISON_KINDS = ['dynallca', 'nutari', 'illani'] as const
export type PoisonKind = (typeof POISON_KINDS)[number]

/** Cechy i umiejętności, które może wzmocnić modlitwa w świątyni. */
export const BLESSINGS = [...STATS, 'hp', 'attack', 'shooting', 'dodge', 'magic', ...CRAFT_SKILLS] as const
export type Blessing = (typeof BLESSINGS)[number]

export const LOG_CATEGORIES = [
  'other',
  'fight',
  'bank',
  'market',
  'tribe',
  'house',
  'jail',
  'rogue',
  'espionage',
  'staff',
  'event',
  'treasury',
  'cores',
] as const
export type LogCategory = (typeof LOG_CATEGORIES)[number]
export const LOG_CATEGORY_LABELS: Record<LogCategory, string> = {
  other: 'Inne',
  fight: 'Walki',
  bank: 'Skarbiec',
  market: 'Rynek',
  tribe: 'Klan',
  house: 'Domy',
  jail: 'Lochy',
  rogue: 'Złodziejstwo',
  espionage: 'Szpiegostwo',
  staff: 'Od władz',
  event: 'Wydarzenia',
  treasury: 'Lokaty',
  cores: 'Chowańce',
}

export const PERMISSIONS = [
  'adminStuff',
  'annalistStuff',
  'changePerms',
  'characterAccept',
  'createPlayers',
  'editBugtrack',
  'editGroups',
  'editorStuff',
  'gamemasterStuff',
  'grantPerms',
  'heroStuff',
  'innkeeperStuff',
  'judgeStuff',
  'librarianStuff',
  'maintainBugtrack',
  'maintainChanges',
  'manageDBCache',
  'omitCenshorship',
  'omitCharacterFinishing',
  'omitUserLimit',
  'priestStuff',
  'princeStuff',
  'readComments',
  'resetPlayers',
  'spyIP',
  'techStuff',
  'viewBugtrack',
  'viewFable',
  'viewGameStats',
  'viewGroups',
  'viewIP',
  'viewPerms',
] as const
export type Permission = (typeof PERMISSIONS)[number]

/** Miejsca, przy których gracz widzi znacznik „nowe”. */
export const VISIT_KINDS = [
  'changes',
  'poll',
  'news',
  'updates',
  'newspaper',
  'chronicles',
  'lottery',
  'voteOne',
  'voteTwo',
  'voteThree',
  'clanTemple',
  'randomevents',
] as const
export type VisitKind = (typeof VISIT_KINDS)[number]

export const WORLD_EVENTS = [
  'fire_in_forest',
  'trees_on_ground',
  'cave_in',
  'rich_mine',
  'antimagic_field',
  'magic_breakthrough',
  'high_crime',
  'eclipse',
  'rusty_weapons',
  'blood_frenzy',
] as const
export type WorldEvent = (typeof WORLD_EVENTS)[number]
