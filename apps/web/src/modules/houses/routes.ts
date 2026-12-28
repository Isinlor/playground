import { PLACES } from '@orodlin/shared'
import type { GameRoute } from '@/router'

const home = PLACES.houses.path

export const routes: GameRoute[] = [
  { path: home, component: () => import('./DistrictPage.vue'), meta: { title: PLACES.houses.label } },
  { path: `${home}/ziemia`, component: () => import('./LandPage.vue'), meta: { title: 'Ziemia pod dom' } },
  {
    path: `${home}/warsztat`,
    component: () => import('./WorkshopPage.vue'),
    meta: { title: 'Warsztat budowlany' },
  },
  { path: `${home}/lista`, component: () => import('./HouseListPage.vue'), meta: { title: 'Lista domów' } },
  {
    path: `${home}/na-sprzedaz`,
    component: () => import('./HouseOffersPage.vue'),
    meta: { title: 'Domy na sprzedaż' },
  },
  { path: `${home}/moj`, component: () => import('./HomePage.vue'), meta: { title: 'Twój dom' } },
  { path: `${home}/moj/szafy`, component: () => import('./WardrobePage.vue'), meta: { title: 'Szafy' } },
]
