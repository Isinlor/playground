import type { Inputs } from '@/lib/trpc'

export type BurglaryGoods = NonNullable<Inputs['rogue']['burgle']['goods']>
export type EspionageTopic = NonNullable<Inputs['rogue']['spyOnPlayer']['topic']>
export type TribeStore = NonNullable<Inputs['rogue']['robStore']['store']>

/** Lista wyboru, na której pierwsze miejsce zajmuje zdanie się na los. */
const options = <T extends string>(chance: string, labels: Record<T, string>) => [
  { value: null, label: chance },
  ...(Object.entries(labels) as [T, string][]).map(([value, label]) => ({ value, label })),
]

export const BURGLARY_GOODS = options<BurglaryGoods>('Co wpadnie w ręce', {
  bank: 'Złoto ze skarbca',
  mithril: 'Mithril',
  bars: 'Sztabki',
  ores: 'Rudy i minerały',
  woods: 'Drewno',
  herbs: 'Zioła',
  seeds: 'Nasiona ziół',
  equipment: 'Przedmiot z ekwipunku',
  potions: 'Mikstura',
  astral: 'Astralny komponent',
})
export const ESPIONAGE_TOPICS = options<EspionageTopic>('Cokolwiek', {
  abilities: 'Cechy',
  skills: 'Umiejętności',
  resources: 'Zasoby',
  equipment: 'Ekwipunek',
})
export const TRIBE_STORES = options<TribeStore>('Gdziekolwiek', {
  warehouse: 'Magazyn',
  herbarium: 'Zielnik',
  astral: 'Magazyn astralny',
})
