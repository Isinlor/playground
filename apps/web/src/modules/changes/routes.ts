import type { GameRoute } from '@/router'

export const routes: GameRoute[] = [
  { path: '/zmiany', component: () => import('./ChangesPage.vue'), meta: { title: 'Ostatnie zmiany' } },
]
