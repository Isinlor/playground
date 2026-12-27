import type { GameRoute } from '@/router'

export const routes: GameRoute[] = [
  { path: '/kasyno', component: () => import('./CasinoPage.vue'), meta: { title: 'Kasyno' } },
  { path: '/kasyno/oczko', component: () => import('./BlackjackPage.vue'), meta: { title: 'Oczko' } },
  { path: '/gry', component: () => import('./GameHousePage.vue'), meta: { title: 'Rozbrykane Fircyki' } },
  { path: '/gry/loteria', component: () => import('./LotteryPage.vue'), meta: { title: 'Wielka Loteria' } },
  {
    path: '/gry/jednocyca-ladacznica',
    component: () => import('./SlotsPage.vue'),
    meta: { title: 'Jednocyca Ladacznica' },
  },
]
