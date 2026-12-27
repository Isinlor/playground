import type { GameRoute } from '@/router'

export const routes: GameRoute[] = [
  { path: '/', component: () => import('./HomePage.vue'), meta: { title: 'O grze', public: true } },
  {
    path: '/:rest(.*)*',
    component: () => import('./NotFoundPage.vue'),
    meta: { title: 'Nie ma takiego miejsca', public: true },
  },
]
