import { PLACES } from '@orodlin/shared'
import type { GameRoute } from '@/router'

const ItemShopPage = () => import('./ItemShopPage.vue')

export const routes: GameRoute[] = [
  {
    path: PLACES.equipment.path,
    component: () => import('./EquipmentPage.vue'),
    meta: { title: PLACES.equipment.label },
  },
  {
    path: PLACES.riches.path,
    component: () => import('./RichesPage.vue'),
    meta: { title: PLACES.riches.label },
  },
  {
    path: `${PLACES.riches.path}/encyklopedia`,
    component: () => import('./ResourceGuidePage.vue'),
    meta: { title: 'Encyklopedia surowców' },
  },
  { path: PLACES.rest.path, component: () => import('./RestPage.vue'), meta: { title: PLACES.rest.label } },
  {
    path: PLACES.weapons.path,
    component: ItemShopPage,
    props: { shop: 'weapons' },
    meta: { title: PLACES.weapons.label },
  },
  {
    path: PLACES.armor.path,
    component: ItemShopPage,
    props: { shop: 'armor' },
    meta: { title: PLACES.armor.label },
  },
  {
    path: PLACES.bows.path,
    component: ItemShopPage,
    props: { shop: 'bows' },
    meta: { title: PLACES.bows.label },
  },
  {
    path: PLACES.apothecary.path,
    component: () => import('./ApothecaryPage.vue'),
    meta: { title: PLACES.apothecary.label },
  },
  {
    path: PLACES.ringShop.path,
    component: () => import('./RingShopPage.vue'),
    meta: { title: PLACES.ringShop.label },
  },
]
