export const RESOURCE_GROUPS = {
  ores: ['coal', 'copper_ore', 'zinc_ore', 'tin_ore', 'iron_ore', 'crystal', 'adamantium', 'meteor'],
  metals: ['mithril', 'copper', 'bronze', 'brass', 'iron', 'steel'],
  woods: ['pine', 'hazel', 'yew', 'elm'],
  herbs: ['illani', 'illanias', 'nutari', 'dynallca'],
  seeds: ['illani_seeds', 'illanias_seeds', 'nutari_seeds', 'dynallca_seeds'],
} as const

export type ResourceGroup = keyof typeof RESOURCE_GROUPS
export type Resource = (typeof RESOURCE_GROUPS)[ResourceGroup][number]

export const RESOURCES = Object.values(RESOURCE_GROUPS).flat() as Resource[]
/** Minerały w rozumieniu dawnej tabeli `minerals`: rudy, metale, drewno. */
export const MINERALS = [
  ...RESOURCE_GROUPS.ores,
  ...RESOURCE_GROUPS.metals,
  ...RESOURCE_GROUPS.woods,
] as const satisfies readonly Resource[]
export const HERBS_AND_SEEDS = [
  ...RESOURCE_GROUPS.herbs,
  ...RESOURCE_GROUPS.seeds,
] as const satisfies readonly Resource[]

export const RESOURCE_GROUP_LABELS: Record<ResourceGroup, string> = {
  ores: 'Minerały',
  metals: 'Metale',
  woods: 'Drewno',
  herbs: 'Zioła',
  seeds: 'Nasiona ziół',
}

export const RESOURCE_LABELS: Record<Resource, string> = {
  coal: 'Bryły węgla',
  copper_ore: 'Ruda miedzi',
  zinc_ore: 'Ruda cynku',
  tin_ore: 'Ruda cyny',
  iron_ore: 'Ruda żelaza',
  crystal: 'Kryształy',
  adamantium: 'Adamantium',
  meteor: 'Meteoryt',
  mithril: 'Mithril',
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

export const resourceGroupOf = (resource: Resource): ResourceGroup =>
  (Object.keys(RESOURCE_GROUPS) as ResourceGroup[]).find((g) =>
    (RESOURCE_GROUPS[g] as readonly Resource[]).includes(resource),
  )!

/** Nazwa pliku ikony (oryginalne grafiki nie mają podkreśleń). */
export const resourceIcon = (resource: Resource): string => `${resource.replaceAll('_', '')}.png`
