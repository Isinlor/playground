import type { GameRoute } from '@/router'

export const routes: GameRoute[] = [
  {
    path: '/ksiega-czarow',
    component: () => import('./SpellbookPage.vue'),
    meta: { title: 'Księga Czarów' },
  },
  { path: '/magiczna-wieza', component: () => import('./TowerPage.vue'), meta: { title: 'Magiczna wieża' } },
  {
    path: '/magiczna-wieza/szaty',
    component: () => import('./TowerPage.vue'),
    props: { wares: 'capes' },
    meta: { title: 'Magiczna wieża' },
  },
  {
    path: '/magiczna-wieza/rozdzki',
    component: () => import('./TowerPage.vue'),
    props: { wares: 'staffs' },
    meta: { title: 'Magiczna wieża' },
  },
]
