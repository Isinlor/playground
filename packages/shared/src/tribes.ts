import { escapeBBCode } from './bbcode.ts'
import type { Resource } from './resources.ts'

/** Uprawnienia, które ranga klanowa może dawać. Założyciel (przywódca) ma zawsze wszystkie. */
export const TRIBE_PERMISSIONS = {
  profileEdit: 'Zarządzanie profilem klanowym',
  membersDelete: 'Usuwanie osób z klanu',
  membersAdd: 'Dodawanie osób do klanu',
  rankManage: 'Zarządzanie rangami i uprawnieniami',
  rankSet: 'Ustawianie rang członkom klanu',
  goldWithdraw: 'Wypłacanie złota',
  resourceWithdraw: 'Wyjmowanie surowców',
  herbsWithdraw: 'Wyjmowanie ziół',
  mailSend: 'Wysyłanie wiadomości klanowych',
  forumManage: 'Zarządzanie forum',
  astral: 'Magazyn astralny',
  workshopManage: 'Warsztat klanowy (budynki)',
  armoryManage: 'Zbrojownia klanowa',
  drugstoreManage: 'Apteka klanowa (mikstury)',
  headquartersManage: 'Kwatera główna (wojska)',
  barracksManage: 'Zarządzanie koszarami',
  chatManage: 'Zarządzanie karczmą',
} as const
export type TribePermission = keyof typeof TRIBE_PERMISSIONS
export const TRIBE_PERMISSION_KEYS = Object.keys(TRIBE_PERMISSIONS) as TribePermission[]

/** `use` pozwala działać, `notify` dodatkowo wysyła powiadomienia o działaniach innych. */
export const TRIBE_GRANT_LEVELS = ['use', 'notify'] as const
export type TribeGrantLevel = (typeof TRIBE_GRANT_LEVELS)[number]
/** Uprawnienia rangi; brak klucza = brak uprawnienia. */
export type TribeGrants = Partial<Record<TribePermission, TribeGrantLevel>>
export const ALL_TRIBE_GRANTS = Object.fromEntries(
  TRIBE_PERMISSION_KEYS.map((key) => [key, 'notify']),
) as Record<TribePermission, TribeGrantLevel>

export const TRIBE_BUILDING_TYPES = [
  'treasury',
  'warehouse',
  'herbarium',
  'drugstore',
  'armory',
  'astralwarehouse',
  'feldsher',
  'temple',
  'storage',
  'headquarters',
  'barracks',
  'tribechat',
  'fort',
  'palisade',
  'moat',
  'watchtower',
  'citadel',
  'walls',
  'drawbridge',
  'guardtower',
  'castle',
  'fortifications',
  'barbican',
  'bastille',
] as const
export type TribeBuildingType = (typeof TRIBE_BUILDING_TYPES)[number]

export interface TribeBuildingInfo {
  label: string
  description: string
  /** Nazwa pliku w `/images/buildings`. */
  image: string
  /** Ile razy można wznieść (rozbudować) budynek. */
  max: number
  /** Energia, którą klanowicze muszą włożyć w budowę. */
  energy: number
  gold: number
  resources: Partial<Record<Resource, number>>
  /** Budynki (i ich poziomy), bez których budowa się nie zacznie. */
  requires: Partial<Record<TribeBuildingType, number>>
  /** Premia do obrony w procentach. */
  defence: number
}

const DEFENSIVE = 'Zwiększa obronność klanu.'
const NEXT_STAGE = 'Kolejny stopień rozbudowy siedziby. Pozwala budować doskonalsze konstrukcje obronne.'

type BuildingSpec = Pick<TribeBuildingInfo, 'label' | 'description' | 'energy'> & Partial<TribeBuildingInfo>
const building = (spec: BuildingSpec): TribeBuildingInfo => ({
  image: 'default',
  max: 1,
  gold: 0,
  resources: {},
  requires: {},
  defence: 0,
  ...spec,
})

export const TRIBE_BUILDINGS: Record<TribeBuildingType, TribeBuildingInfo> = {
  treasury: building({
    label: 'Skarbiec',
    description:
      'W tym budynku odbywa się transfer złota. Możesz zarówno wpłacić je do klanu, jak i wypłacić członkowi klanu (pod warunkiem, że masz odpowiednie uprawnienia).',
    image: 'treasury',
    energy: 1000,
  }),
  warehouse: building({
    label: 'Magazyn',
    description:
      'Magazyn przechowuje takie surowce jak: rudy, stopy, metale szlachetne i drewno. Możliwe jest wpłacanie surowców do magazynu, jak i transfer innym klanowiczom (pod warunkiem, że masz do tego uprawnienia).',
    image: 'warehouse',
    energy: 1000,
  }),
  herbarium: building({
    label: 'Zielnik',
    description:
      'Zielnik, jak sama nazwa wskazuje, jest miejscem do przechowywania ziół i nasion. Tutaj możesz umieszczać je dla klanu albo nimi rozporządzać - jeśli posiadasz odpowiednie uprawnienia.',
    image: 'herbarium',
    energy: 1000,
  }),
  drugstore: building({
    label: 'Apteka',
    description:
      'Budynek zaprojektowany tak, aby panowała w nim stała temperatura wskazana do przechowywania mikstur.',
    image: 'drugstore',
    energy: 50,
    gold: 100_000,
    resources: { mithril: 200, pine: 100 },
  }),
  armory: building({
    label: 'Zbrojownia',
    description: 'Miejsce, w którym składowane jest uzbrojenie klanu.',
    image: 'armory',
    energy: 50,
    gold: 100_000,
    resources: { mithril: 200, pine: 100 },
  }),
  astralwarehouse: building({
    label: 'Magazyn astralny',
    description: 'Miejsce składowania planów i gotowych wyrobów astralnych.',
    image: 'astralwarehouse',
    energy: 100,
    gold: 200_000,
    resources: { mithril: 300, pine: 100, meteor: 100, adamantium: 100, crystal: 100 },
  }),
  feldsher: building({
    label: 'Felczer',
    description: 'Ten budynek pozwala klanowiczom na leczenie się o połowę taniej.',
    image: 'feldsher',
    energy: 150,
    gold: 100_000,
    resources: { mithril: 200, pine: 100 },
  }),
  temple: building({
    label: 'Świątynia',
    description: 'Pozwala klanowiczom raz dziennie odzyskać połowę punktów many.',
    image: 'temple',
    energy: 150,
    gold: 200_000,
    resources: { mithril: 500, pine: 300, meteor: 100, crystal: 100, adamantium: 100 },
  }),
  storage: building({
    label: 'Magazyn wojskowy',
    description:
      'W magazynie wojskowym można przechowywać ekwipunek, który będzie używany przez klanowych wojowników.',
    image: 'storage',
    energy: 300,
    gold: 500_000,
    resources: { mithril: 200, pine: 200 },
  }),
  headquarters: building({
    label: 'Kwatera główna',
    description:
      'Najważniejszy budynek militarny - pozwala na zaciąg dowódców armii i najemników, a także zarządzanie wykonywanymi przez armię atakami.',
    image: 'headquaters',
    energy: 250,
    gold: 500_000,
    resources: { mithril: 150, pine: 150 },
  }),
  barracks: building({
    label: 'Koszary',
    description: 'W tym budynku możesz kierować członków klanu do walki.',
    image: 'barracks',
    max: 10,
    energy: 50,
    gold: 100_000,
    resources: { mithril: 100, pine: 100 },
  }),
  tribechat: building({
    label: 'Karczma klanowa',
    description: 'Tutaj każdy klanowicz może zasiąść za stołem i odpocząć.',
    energy: 100,
    gold: 100_000,
    resources: { mithril: 500, pine: 500 },
  }),
  fort: building({
    label: 'Drewniany fort',
    description: NEXT_STAGE,
    energy: 500,
    gold: 1_000_000,
    resources: { mithril: 1000, pine: 3000 },
    defence: 10,
  }),
  palisade: building({
    label: 'Palisada',
    description: DEFENSIVE,
    image: 'pallisade',
    energy: 350,
    gold: 300_000,
    resources: { pine: 4000 },
    requires: { fort: 1 },
    defence: 2,
  }),
  moat: building({
    label: 'Fosa',
    description: DEFENSIVE,
    energy: 400,
    gold: 300_000,
    resources: { pine: 1000 },
    requires: { fort: 1 },
    defence: 2,
  }),
  watchtower: building({
    label: 'Wieża strażnicza',
    description: DEFENSIVE,
    max: 4,
    energy: 250,
    gold: 150_000,
    resources: { pine: 250 },
    requires: { fort: 1 },
    defence: 1,
  }),
  citadel: building({
    label: 'Cytadela',
    description: NEXT_STAGE,
    image: 'citadel',
    energy: 2000,
    gold: 5_000_000,
    resources: { mithril: 3000, pine: 10_000 },
    requires: { fort: 1, palisade: 1, moat: 1, watchtower: 4 },
    defence: 30,
  }),
  walls: building({
    label: 'Mury obronne',
    description: DEFENSIVE,
    image: 'walls',
    energy: 1000,
    gold: 1_500_000,
    resources: { mithril: 1000, pine: 1000 },
    requires: { citadel: 1 },
    defence: 5,
  }),
  drawbridge: building({
    label: 'Most zwodzony',
    description: DEFENSIVE,
    image: 'drawbridge',
    energy: 750,
    gold: 800_000,
    resources: { mithril: 200, pine: 1000 },
    requires: { citadel: 1 },
    defence: 5,
  }),
  guardtower: building({
    label: 'Wieża strzelecka',
    description: DEFENSIVE,
    image: 'guardtower',
    max: 8,
    energy: 500,
    gold: 500_000,
    resources: { mithril: 500, pine: 500 },
    requires: { citadel: 1 },
    defence: 2,
  }),
  castle: building({
    label: 'Zamek',
    description: NEXT_STAGE,
    energy: 4000,
    gold: 20_000_000,
    resources: { mithril: 3000, pine: 10_000 },
    requires: { citadel: 1, walls: 1, drawbridge: 1, guardtower: 8 },
    defence: 50,
  }),
  fortifications: building({
    label: 'Fortyfikacje',
    description: DEFENSIVE,
    energy: 2000,
    gold: 3_000_000,
    resources: { mithril: 3000, pine: 3000 },
    requires: { castle: 1 },
    defence: 10,
  }),
  barbican: building({
    label: 'Barbakan',
    description: DEFENSIVE,
    energy: 1500,
    gold: 5_000_000,
    resources: { mithril: 1500, pine: 1500 },
    requires: { castle: 1 },
    defence: 20,
  }),
  bastille: building({
    label: 'Wieża katapult',
    description: DEFENSIVE,
    image: 'bastille',
    max: 20,
    energy: 720,
    gold: 1_000_000,
    resources: { mithril: 1000, pine: 1000 },
    requires: { castle: 1 },
    defence: 3,
  }),
}

/** Budynki, z którymi klan zaczyna istnienie. */
export const STARTING_TRIBE_BUILDINGS = ['treasury', 'warehouse', 'herbarium'] as const

/** Odnośnik do publicznej strony klanu w BBCode. */
export const tribeLink = (tribe: { id: number; name: string }): string =>
  `[tribe=${tribe.id}]${escapeBBCode(tribe.name)}[/tribe]`

export const TRIBE_FOUNDING_PRICE = 2_500_000
export const TRIBE_FOUNDING_PRICE_STEP = 400_000
export const tribeFoundingPrice = (tribeCount: number): number =>
  TRIBE_FOUNDING_PRICE + TRIBE_FOUNDING_PRICE_STEP * tribeCount

export const TRIBE_TAG_LENGTH = 4
export const TRIBE_LOGO = { maxBytes: 100_000, maxWidth: 255, maxHeight: 300 } as const

/** Sejf na elementy astralne klanu: koszt rozbudowy do kolejnych poziomów. */
export const TRIBE_SAFE_COSTS = [
  { gold: 500_000, mithril: 7500, adamantium: 5000, crystal: 2500, meteor: 500 },
  { gold: 2_500_000, mithril: 40_000, adamantium: 25_000, crystal: 12_500, meteor: 2500 },
  { gold: 25_000_000, mithril: 400_000, adamantium: 250_000, crystal: 125_000, meteor: 10_000 },
] as const

/** Astralna machina: potrzebne komponenty, energia łącznie i najwyższy dzienny wkład klanu. */
export const ASTRAL_MACHINE = {
  components: {
    C: [8, 8, 6, 6, 4, 4, 2],
    O: [10, 8, 6, 4, 2],
    T: [10, 8, 6, 4, 2],
    J: [10, 8, 6, 4, 2],
  },
  energy: 20_000,
  dailyEnergy: 1000,
} as const

const MACHINE_STAGES = [
  { upTo: 0, label: 'Brak' },
  { upTo: 20.99, label: 'Przygotowuje się' },
  { upTo: 40.99, label: 'Rozpoczął' },
  { upTo: 70.99, label: 'Buduje' },
  { upTo: 85.99, label: 'Wykańcza' },
  { upTo: 99.99, label: 'Niemalże ukończył' },
] as const
export const astralMachinePercent = (energyUsed: number): number =>
  Math.min(100, Math.round((energyUsed / ASTRAL_MACHINE.energy) * 10_000) / 100)
/** Opis postępu prac, jaki widzą obcy. */
export const astralMachineStage = (energyUsed: number): string =>
  MACHINE_STAGES.find((stage) => astralMachinePercent(energyUsed) <= stage.upTo)?.label ?? 'Ukończył'

// --- wojsko --------------------------------------------------------------------
export const MERCENARY_COST = { gold: 1000, mithril: 10 } as const
/** Pierwszy dowódca; każdy następny jest dwa razy droższy od poprzedniego. */
export const generalCost = (generals: number) => ({
  gold: 10_000 * 2 ** generals,
  mithril: 10 * 2 ** generals,
})
export const BARRACKS_PLACES_PER_LEVEL = 10
export const ARMY_TRAVEL_SECONDS = 3600
export const ARMY_GOLD_PER_MERCENARY = 2
const ARMY_SIZES = [
  { upTo: 200, label: 'Zwiad', mithril: 1 },
  { upTo: 500, label: 'Gromada', mithril: 5 },
  { upTo: 1000, label: 'Zgraja', mithril: 10 },
  { upTo: 2000, label: 'Oddział', mithril: 15 },
  { upTo: 4000, label: 'Kohorta', mithril: 20 },
  { upTo: 8000, label: 'Horda', mithril: 25 },
  { upTo: 16_000, label: 'Legion', mithril: 30 },
] as const
/** Nazwa armii tej wielkości i mithril potrzebny do jej wysłania. */
export const armySize = (mercenaries: number): { label: string; mithril: number } =>
  ARMY_SIZES.find((size) => mercenaries <= size.upTo) ?? { label: 'Armia', mithril: 40 }

export const ARMY_MISSIONS = { attack: 'Atak na klan', defence: 'Obrona klanu' } as const
export type ArmyMission = keyof typeof ARMY_MISSIONS
export const ARMY_STATUS_LABELS = {
  travelling: 'Koncentracja',
  ready: 'Przed bitwą',
  stationed: 'Stacjonowanie',
  returning: 'Powraca',
} as const
export type ArmyStatus = keyof typeof ARMY_STATUS_LABELS
