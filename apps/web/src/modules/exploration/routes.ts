import type { GameRoute } from '@/router'

const place = () => import('./PlacePage.vue')

export const routes: GameRoute[] = [
  { path: '/las', component: place, meta: { title: 'Las Krętych Ścieżek' } },
  { path: '/gory', component: place, meta: { title: 'Góry Migotliwe' } },
  { path: '/plaza', component: place, meta: { title: 'Plaża' } },
  { path: '/grota-piratow', component: place, meta: { title: 'Grota Piratów' } },
  { path: '/wyprawa', component: () => import('./ExpeditionPage.vue'), meta: { title: 'Wyprawa' } },
  { path: '/kanaly', component: () => import('./SewersPage.vue'), meta: { title: 'Kanały' } },
  {
    path: '/opuszczony-szyb',
    component: () => import('./ShaftPage.vue'),
    meta: { title: 'Opuszczony szyb' },
  },
  { path: '/stajnia', component: () => import('./StablePage.vue'), meta: { title: 'Stajnia' } },
]
