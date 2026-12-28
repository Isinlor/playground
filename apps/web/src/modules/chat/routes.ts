import type { GameRoute } from '@/router'

const component = () => import('./TavernPage.vue')

export const routes: GameRoute[] = [
  { path: '/tawerna', component, props: { room: 'izba' }, meta: { title: 'Tawerna', incomplete: true } },
  {
    path: '/tawerna/piwnica',
    component,
    props: { room: 'piwnica' },
    meta: { title: 'Tawerna', incomplete: true },
  },
  {
    path: '/tawerna/klan',
    component: () => import('./TribeTavernPage.vue'),
    meta: { title: 'Karczma klanowa', incomplete: true },
  },
]
