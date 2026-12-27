import type { GameRoute } from '@/router'

export const routes: GameRoute[] = [
  { path: '/swiatynia', component: () => import('./TemplePage.vue'), meta: { title: 'Świątynia' } },
  {
    path: '/swiatynia/sluzba',
    component: () => import('./ServicePage.vue'),
    meta: { title: 'Służba w świątyni' },
  },
  { path: '/swiatynia/modlitwa', component: () => import('./PrayerPage.vue'), meta: { title: 'Modlitwa' } },
  {
    path: '/swiatynia/panteon',
    component: () => import('./PantheonPage.vue'),
    meta: { title: 'Panteon Orodlin' },
  },
]
