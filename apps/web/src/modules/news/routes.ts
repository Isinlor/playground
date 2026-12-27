import { PLACES } from '@orodlin/shared'
import type { GameRoute } from '@/router'

export const routes: GameRoute[] = [
  { path: PLACES.gossip.path, component: () => import('./GossipPage.vue'), meta: { title: 'Plotki' } },
  { path: '/plotki/dodaj', component: () => import('./NewGossipPage.vue'), meta: { title: 'Nowa plotka' } },
  {
    path: '/plotki/poczekalnia',
    component: () => import('./GossipQueuePage.vue'),
    meta: { title: 'Oczekujące plotki' },
  },
  {
    path: '/plotki/:id(\\d+)',
    component: () => import('./OneGossipPage.vue'),
    props: true,
    meta: { title: 'Plotka' },
  },
  { path: PLACES.updates.path, component: () => import('./UpdatesPage.vue'), meta: { title: 'Wieści' } },
  { path: '/wiesci/dodaj', component: () => import('./NewUpdatePage.vue'), meta: { title: 'Nowa wieść' } },
  {
    path: '/wiesci/:id(\\d+)',
    component: () => import('./OneUpdatePage.vue'),
    props: true,
    meta: { title: 'Wieść' },
  },
  {
    path: '/wiesci/:id(\\d+)/edycja',
    component: () => import('./EditUpdatePage.vue'),
    props: true,
    meta: { title: 'Edycja wieści' },
  },
]
