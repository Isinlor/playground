import type { GameRoute } from '@/router'

export const routes: GameRoute[] = [
  { path: '/sad', component: () => import('./CourtPage.vue'), meta: { title: 'Gmach Sądu' } },
  {
    path: '/sad/:shelf(przepisy|sprawy|wyroki)',
    component: () => import('./CourtTextsPage.vue'),
    props: true,
    meta: { title: 'Gmach Sądu' },
  },
  {
    path: '/sad/:id(\\d+)',
    component: () => import('./CourtTextPage.vue'),
    props: true,
    meta: { title: 'Gmach Sądu' },
  },
]
