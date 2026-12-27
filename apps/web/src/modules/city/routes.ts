import type { GameRoute } from '@/router'

export const routes: GameRoute[] = [
  { path: '/miasto', component: () => import('./CityPage.vue'), meta: { title: 'Miasto' } },
]
