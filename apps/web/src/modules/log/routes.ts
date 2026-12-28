import type { GameRoute } from '@/router'

export const routes: GameRoute[] = [
  {
    path: '/dziennik',
    component: () => import('./LogPage.vue'),
    meta: { title: 'Dziennik', incomplete: true },
  },
]
