import type { GameRoute } from '@/router'

export const routes: GameRoute[] = [
  {
    path: '/kreator-postaci',
    component: () => import('./CreatorPage.vue'),
    meta: { title: 'Kreator postaci', incomplete: true },
  },
  {
    path: '/wyznanie',
    component: () => import('./DeityPage.vue'),
    meta: { title: 'Wyznanie', incomplete: true },
  },
  {
    path: '/przebranie',
    component: () => import('./DisguisePage.vue'),
    meta: { title: 'Fałszywa klasa', incomplete: true },
  },
]
