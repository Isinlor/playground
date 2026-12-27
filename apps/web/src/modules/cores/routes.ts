import { PLACES } from '@orodlin/shared'
import type { RouteLocationNormalized } from 'vue-router'
import type { GameRoute } from '@/router'

const withId = (to: RouteLocationNormalized) => ({ id: Number(to.params.id) })

export const routes: GameRoute[] = [
  { path: '/chowance', component: () => import('./CoresPage.vue'), meta: { title: 'Polana Chowańców' } },
  { path: '/chowance/moje', component: () => import('./MyCoresPage.vue'), meta: { title: 'Moje chowańce' } },
  {
    path: '/chowance/moje/:id(\\d+)',
    component: () => import('./CorePage.vue'),
    props: withId,
    meta: { title: 'Karta chowańca' },
  },
  {
    path: '/chowance/szukaj',
    component: () => import('./SummonPage.vue'),
    meta: { title: 'Ołtarz przywoływania' },
  },
  {
    path: '/chowance/trening',
    component: () => import('./TrainingPage.vue'),
    meta: { title: 'Sala treningowa chowańców' },
  },
  {
    path: '/chowance/arena',
    component: () => import('./ArenasPage.vue'),
    meta: { title: 'Arena Chowańców' },
  },
  {
    path: '/chowance/arena/zwykla',
    component: () => import('./ArenaPage.vue'),
    props: { kind: 'normal' },
    meta: { title: 'Arena Zwykła' },
  },
  {
    path: '/chowance/arena/magiczna',
    component: () => import('./ArenaPage.vue'),
    props: { kind: 'magic' },
    meta: { title: 'Arena Magiczna' },
  },
  {
    path: '/chowance/rozrod',
    component: () => import('./BreedingPage.vue'),
    meta: { title: 'Zagroda chowańców' },
  },
  {
    path: '/chowance/najlepsze',
    component: () => import('./BestCoresPage.vue'),
    meta: { title: 'Najlepsze chowańce' },
  },
  {
    path: '/chowance/gatunki',
    component: () => import('./SpeciesPage.vue'),
    meta: { title: 'Gatunki chowańców' },
  },
  {
    path: '/chowance/gatunki/:id(\\d+)',
    component: () => import('./SpeciesDetailsPage.vue'),
    props: withId,
    meta: { title: 'Gatunek chowańca' },
  },
  {
    path: PLACES.coreMarket.path,
    component: () => import('./CoreMarketPage.vue'),
    meta: { title: 'Rynek Chowańców' },
  },
]
