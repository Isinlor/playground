import type { Location, Town, VisitKind } from './enums.ts'

/**
 * Miejsca w grze: klucz → adres strony i nazwa. Jedyne źródło ścieżek używanych
 * w menu, na mapie miasta i w zakładkach. Komentarze podają dawny plik PHP.
 */
export const PLACES = {
  city: { path: '/miasto', label: 'Miasto' }, // city
  // Dzielnica Portowa
  sewers: { path: '/kanaly', label: 'Kanały' }, // grid
  gossip: { path: '/plotki', label: 'Plotki' }, // news
  tavern: { path: '/tawerna', label: 'Tawerna' }, // chat
  poorhouse: { path: '/przytulek', label: 'Przytułek' }, // poorhouse
  cleanup: { path: '/oczyszczanie-miasta', label: 'Oczyszczanie miasta' }, // landfill
  games: { path: '/gry', label: 'Rozbrykane Fircyki' }, // games
  // Dzielnica mieszkalna
  houses: { path: '/domy', label: 'Domy' }, // house
  tribes: { path: '/klany', label: 'Klany' }, // tribes
  newspaper: { path: '/gazeta', label: 'Gazeta' }, // newspaper
  tower: { path: '/magiczna-wieza', label: 'Magiczna Wieża' }, // wieza
  alchemy: { path: '/alchemia', label: 'Pracownia alchemiczna' }, // alchemik
  temple: { path: '/swiatynia', label: 'Świątynia' }, // temple
  chapel: { path: '/kaplica', label: 'Kaplica' }, // chapel
  // Twierdza
  arena: { path: '/arena', label: 'Arena Walk' }, // battle
  training: { path: '/trening', label: 'Trening' }, // train
  jail: { path: '/lochy', label: 'Lochy' }, // jail
  warehouse: { path: '/krolewski-sklad', label: 'Królewski Skład' }, // warehouse
  // Centrum
  monuments: { path: '/posagi', label: 'Posągi' }, // monuments
  residents: { path: '/mieszkancy', label: 'Spis mieszkańców' }, // memberlist
  hallOfFame: { path: '/hala-chwaly', label: 'Hala Chwały' }, // hof
  clock: { path: '/zegar', label: 'Zegar słoneczny' }, // tower
  alley: { path: '/aleja-zasluzonych', label: 'Aleja Zasłużonych' }, // alley
  // Pchli Targ
  weapons: { path: '/zbrojmistrz', label: 'Zbrojmistrz' }, // weapons
  armor: { path: '/platnerz', label: 'Płatnerz' }, // armor
  bows: { path: '/fleczer', label: 'Fleczer' }, // bows
  apothecary: { path: '/apteka', label: 'Apteka' }, // msklep
  ringShop: { path: '/sklep-jubilera', label: 'Jubiler' }, // jewellershop
  market: { path: '/targowisko', label: 'Targowisko' }, // market
  mineralMarket: { path: '/targowisko/mineraly', label: 'Rynek minerałów' }, // pmarket
  herbMarket: { path: '/targowisko/ziola', label: 'Rynek ziół' }, // hmarket
  itemMarket: { path: '/targowisko/przedmioty', label: 'Rynek przedmiotów' }, // imarket
  potionMarket: { path: '/targowisko/mikstury', label: 'Rynek mikstur' }, // mmarket
  astralMarket: { path: '/targowisko/astralne', label: 'Rynek komponentów astralnych' }, // amarket
  ringMarket: { path: '/targowisko/pierscienie', label: 'Rynek wyrobów jubilerskich' }, // rmarket
  coreMarket: { path: '/targowisko/chowance', label: 'Rynek Chowańców' }, // cmarket
  myOffers: { path: '/targowisko/moje-oferty', label: 'Moje oferty' }, // market?view=myoferts
  // Pałac
  updates: { path: '/wiesci', label: 'Wieści' }, // updates
  library: { path: '/biblioteka', label: 'Biblioteka' }, // library
  chronicles: { path: '/kroniki', label: 'Kroniki Orodlin' }, // chronicles
  ancientChronicles: { path: '/pradawne-kroniki', label: 'Pradawne Kroniki' }, // oldchronicles
  court: { path: '/sad', label: 'Gmach Sądu' }, // court
  polls: { path: '/ankiety', label: 'Hala zgromadzeń' }, // polls
  staff: { path: '/wladze', label: 'Sala audiencyjna' }, // stafflist
  // Bramy Miasta i Podgrodzie
  stable: { path: '/stajnia', label: 'Stajnia' }, // travel
  outposts: { path: '/straznica', label: 'Strażnica' }, // outposts
  farm: { path: '/farma', label: 'Farma' }, // farm
  cores: { path: '/chowance', label: 'Polana Chowańców' }, // core
  sawmill: { path: '/tartak', label: 'Tartak' }, // lumbermill
  // Agarakar
  smelter: { path: '/huta', label: 'Huta' }, // smelter
  smithy: { path: '/kuznia', label: 'Kuźnia' }, // kowal
  mines: { path: '/kopalnia', label: 'Kopalnia' }, // mines
  shaft: { path: '/opuszczony-szyb', label: 'Opuszczony szyb' }, // maze
  jeweller: { path: '/jubiler', label: 'Jubiler' }, // jeweller
  dwarvenBank: { path: '/krasnoludzki-bank', label: 'Krasnoludzki Bank' }, // skarbiec
  // Piracka Przystań
  casino: { path: '/kasyno', label: 'Kasyno' }, // casino
  // Poza miastem
  forest: { path: '/las', label: 'Las Krętych Ścieżek' }, // las
  lumberjack: { path: '/wyrab', label: 'Wyrąb drewna' }, // lumberjack
  mountains: { path: '/gory', label: 'Góry Migotliwe' }, // gory
  mountainMine: { path: '/kopalnia-gorska', label: 'Górska kopalnia' }, // kopalnia
  beach: { path: '/plaza', label: 'Plaża' }, // beach
  cave: { path: '/grota-piratow', label: 'Grota Piratów' }, // piratecave
  expedition: { path: '/wyprawa', label: 'Wyprawa' }, // explore
  portal: { path: '/portal', label: 'Portal' }, // portal
  astralPlane: { path: '/astralny-plan', label: 'Astralny plan' }, // portals
  quest: { path: '/zadanie', label: 'Zadanie' }, // quest
  // Postać
  creator: { path: '/kreator-postaci', label: 'Kreator postaci' }, // card
  stats: { path: '/statystyki', label: 'Statystyki' }, // stats
  astralPoints: { path: '/punkty-astralne', label: 'Astralne Punkty' }, // ap
  equipment: { path: '/ekwipunek', label: 'Ekwipunek' }, // equip
  riches: { path: '/zasoby', label: 'Bogactwa' }, // zloto
  spellbook: { path: '/ksiega-czarow', label: 'Księga Czarów' }, // czary
  hospital: { path: '/uzdrowiciel', label: 'Uzdrowiciel' }, // hospital
  rest: { path: '/odpoczynek', label: 'Odpoczynek' }, // rest
  bank: { path: '/skarbiec', label: 'Skarbiec' }, // bank
  log: { path: '/dziennik', label: 'Dziennik' }, // log
  mail: { path: '/wiadomosci', label: 'Wiadomości' }, // mail
  notes: { path: '/notatnik', label: 'Notatnik' }, // notatnik
  account: { path: '/konto', label: 'Opcje konta' }, // account
  achievements: { path: '/osiagniecia', label: 'Osiągnięcia' }, // achievments
  reputation: { path: '/reputacja', label: 'Reputacja' }, // reputation
  fightLogs: { path: '/historia-walk', label: 'Historia walk' }, // fightlogs
  // Informacje
  ranking: { path: '/ranking', label: 'Ranking punktowy' }, // ranking
  landStats: { path: '/statystyki-krainy', label: 'Statystyki krainy' }, // landstats
  online: { path: '/online', label: 'Przemierzający krainę' }, // onlinelist
  map: { path: '/mapa', label: 'Mapa' }, // map
  help: { path: '/pomoc', label: 'Pomoc' }, // help
  faq: { path: '/faq', label: 'FAQ' }, // faq
  storyFaq: { path: '/fabularny-faq', label: 'Fabularny FAQ' }, // storyfaq
  bestiary: { path: '/bestiariusz', label: 'Bestiariusz' }, // beasts
  encyclopedia: { path: '/encyklopedia', label: 'Encyklopedia' }, // encyclopedia
  changes: { path: '/zmiany', label: 'Ostatnie zmiany' }, // changes
  vote: { path: '/glosuj', label: 'Głosuj na nas!' }, // vote
  premium: { path: '/premium', label: 'Market Valarów' }, // premiummarket
  donations: { path: '/dotacje', label: 'Dotuj nas' }, // donate
} as const satisfies Record<string, { path: `/${string}`; label: string }>
export type PlaceKey = keyof typeof PLACES

/** Strony, z których gracz może ułożyć górne menu. */
export const NAV_TABS = [
  'arena',
  'chronicles',
  'equipment',
  'faq',
  'gossip',
  'library',
  'log',
  'mail',
  'market',
  'newspaper',
  'notes',
  'riches',
  'stats',
  'updates',
  'bank',
  'sawmill',
  'jeweller',
  'smithy',
  'smelter',
  'mines',
  'tribes',
  'houses',
  'warehouse',
  'outposts',
  'farm',
  'jail',
  'portal',
  'astralPlane',
] as const satisfies readonly PlaceKey[]
export type NavTab = (typeof NAV_TABS)[number]
export const MAX_NAV_TABS = 7

export interface District {
  slug: string
  name: string
  places: { place: PlaceKey; label?: string }[]
}
/** Dzielnice miast i to, co się w nich znajduje. `label` zastępuje nazwę lokalną. */
export const CITY_MAP: Record<Town, District[]> = {
  altara: [
    {
      slug: 'dzielnica-portowa',
      name: 'Dzielnica Portowa',
      places: [
        { place: 'sewers' },
        { place: 'gossip' },
        { place: 'tavern' },
        { place: 'poorhouse' },
        { place: 'cleanup' },
        { place: 'games' },
      ],
    },
    {
      slug: 'dzielnica-mieszkalna',
      name: 'Dzielnica mieszkalna',
      places: [
        { place: 'houses' },
        { place: 'tribes' },
        { place: 'newspaper' },
        { place: 'tower' },
        { place: 'alchemy' },
        { place: 'temple' },
      ],
    },
    {
      slug: 'twierdza',
      name: 'Twierdza',
      places: [{ place: 'arena' }, { place: 'training' }, { place: 'jail' }, { place: 'warehouse' }],
    },
    {
      slug: 'centrum',
      name: 'Centrum',
      places: [
        { place: 'monuments' },
        { place: 'residents' },
        { place: 'hallOfFame' },
        { place: 'clock' },
        { place: 'alley' },
      ],
    },
    {
      slug: 'pchli-targ',
      name: 'Pchli Targ',
      places: [
        { place: 'weapons' },
        { place: 'armor' },
        { place: 'bows' },
        { place: 'apothecary' },
        { place: 'ringShop' },
        { place: 'market' },
      ],
    },
    {
      slug: 'palac',
      name: 'Pałac',
      places: [
        { place: 'updates' },
        { place: 'library' },
        { place: 'chronicles' },
        { place: 'ancientChronicles' },
        { place: 'court' },
        { place: 'polls' },
        { place: 'staff' },
      ],
    },
    { slug: 'bramy-miasta', name: 'Bramy Miasta', places: [{ place: 'stable' }] },
    {
      slug: 'podgrodzie',
      name: 'Podgrodzie',
      places: [{ place: 'outposts' }, { place: 'farm' }, { place: 'cores' }, { place: 'sawmill' }],
    },
  ],
  ardulith: [
    {
      slug: 'podziemia',
      name: 'Podziemia',
      places: [
        { place: 'smelter' },
        { place: 'smithy' },
        { place: 'mines' },
        { place: 'shaft' },
        { place: 'jeweller' },
        { place: 'cleanup', label: 'Podziemna wartownia' },
      ],
    },
    {
      slug: 'jaskinia-mieszkalna',
      name: 'Jaskinia Mieszkalna',
      places: [
        { place: 'houses' },
        { place: 'tribes' },
        { place: 'poorhouse', label: 'Schronisko' },
        { place: 'gossip' },
        { place: 'tavern' },
      ],
    },
    {
      slug: 'targ',
      name: 'Targ',
      places: [
        { place: 'market', label: 'Rynek' },
        { place: 'warehouse' },
        { place: 'armor' },
        { place: 'weapons' },
        { place: 'apothecary' },
        { place: 'dwarvenBank' },
        { place: 'bows' },
      ],
    },
    {
      slug: 'zamek-namiestnika',
      name: 'Zamek Namiestnika',
      places: [
        { place: 'updates' },
        { place: 'temple' },
        { place: 'newspaper', label: 'Redakcja gazety' },
        { place: 'library' },
        { place: 'chronicles' },
        { place: 'ancientChronicles' },
        { place: 'court' },
        { place: 'monuments' },
        { place: 'residents' },
        { place: 'clock', label: 'Zegar miejski' },
        { place: 'polls' },
        { place: 'staff' },
        { place: 'alley' },
        { place: 'hallOfFame' },
      ],
    },
    {
      slug: 'koszary',
      name: 'Koszary',
      places: [
        { place: 'arena' },
        { place: 'jail' },
        { place: 'training' },
        { place: 'cores' },
        { place: 'games', label: 'Gnomia Szulernia' },
      ],
    },
    {
      slug: 'bramy-miasta',
      name: 'Bramy Miasta',
      places: [{ place: 'outposts' }, { place: 'farm' }, { place: 'stable' }],
    },
  ],
  town3: [
    {
      slug: 'wschodni-brzeg',
      name: 'Wschodni Brzeg',
      places: [
        { place: 'cleanup', label: 'Łajba' },
        { place: 'stable', label: 'Port' },
      ],
    },
    {
      slug: 'wioska',
      name: 'Wioska',
      places: [
        { place: 'market' },
        { place: 'arena' },
        { place: 'tavern' },
        { place: 'gossip' },
        { place: 'monuments' },
        { place: 'casino' },
      ],
    },
  ],
}

/** Przejścia pieszo z miasta w okolicę (dawne `city.php?step=…`). */
export const CITY_EXITS: Record<
  Town,
  { to: 'mountains' | 'beach' | 'cave'; label: string; district: string }[]
> = {
  altara: [],
  ardulith: [{ to: 'mountains', label: 'Kopalnia w górach', district: 'bramy-miasta' }],
  town3: [
    { to: 'beach', label: 'Plaża', district: 'wschodni-brzeg' },
    { to: 'cave', label: 'Grota Piratów', district: 'wschodni-brzeg' },
  ],
}

/** Miejsca, przy których pojawia się znacznik „nowe”. */
export const VISIT_MARKERS: Partial<Record<PlaceKey, readonly VisitKind[]>> = {
  chronicles: ['chronicles'],
  polls: ['poll'],
  gossip: ['news'],
  games: ['lottery'],
  newspaper: ['newspaper'],
  updates: ['updates'],
  changes: ['changes'],
  vote: ['voteOne', 'voteTwo', 'voteThree'],
}

/** Strona główna każdej lokacji; prowadzi do niej pierwsza zakładka menu. */
export const LOCATION_PATHS: Record<Location, string> = {
  altara: PLACES.city.path,
  ardulith: PLACES.city.path,
  town3: PLACES.city.path,
  forest: PLACES.forest.path,
  mountains: PLACES.mountains.path,
  beach: PLACES.beach.path,
  cave: PLACES.cave.path,
  jail: PLACES.jail.path,
  travel: PLACES.stable.path,
  portal: PLACES.portal.path,
  astral_plane: PLACES.astralPlane.path,
}
