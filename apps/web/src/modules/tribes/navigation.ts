import type { TribeBuildingType, TribePermission } from '@orodlin/shared'

/** Budynki, do których można wejść; fortyfikacje i felczer działają same. */
export const BUILDING_PATHS: Partial<Record<TribeBuildingType, string>> = {
  treasury: '/moj-klan/skarbiec',
  warehouse: '/moj-klan/magazyn',
  herbarium: '/moj-klan/zielnik',
  armory: '/moj-klan/zbrojownia',
  drugstore: '/moj-klan/apteka',
  astralwarehouse: '/moj-klan/magazyn-astralny',
  temple: '/moj-klan/swiatynia',
  storage: '/moj-klan/magazyn-wojskowy',
  barracks: '/moj-klan/koszary',
  headquarters: '/moj-klan/kwatera-glowna',
  tribechat: '/moj-klan/karczma',
}

const PICTURES: readonly TribeBuildingType[] = [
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
  'palisade',
  'citadel',
  'walls',
  'drawbridge',
  'guardtower',
  'bastille',
]
/** Rycina budynku; niektóre nigdy jej nie miały. */
export const buildingPicture = (type: TribeBuildingType): string | null =>
  PICTURES.includes(type) ? `/images/buildings/${type}.jpg` : null

/** Zakładki zarządzania i uprawnienia, z których wystarczy jedno. */
export const MANAGEMENT_TABS: readonly { to: string; label: string; needs: readonly TribePermission[] }[] = [
  { to: '/moj-klan/zarzadzanie', label: 'Profil', needs: ['profileEdit'] },
  {
    to: '/moj-klan/zarzadzanie/czlonkowie',
    label: 'Członkowie',
    needs: ['membersAdd', 'membersDelete', 'rankSet'],
  },
  { to: '/moj-klan/zarzadzanie/rangi', label: 'Rangi', needs: ['rankManage'] },
  { to: '/moj-klan/zarzadzanie/listy', label: 'Listy', needs: ['mailSend'] },
]
