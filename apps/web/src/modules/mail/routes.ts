import type { GameRoute } from '@/router'

export const routes: GameRoute[] = [
  {
    path: '/wiadomosci',
    component: () => import('./ThreadsPage.vue'),
    meta: { title: 'Wiadomości', incomplete: true },
  },
  {
    path: '/wiadomosci/nowa',
    component: () => import('./ComposePage.vue'),
    meta: { title: 'Napisz wiadomość', incomplete: true },
  },
  {
    path: '/wiadomosci/zbanowani',
    component: () => import('./BlockedPage.vue'),
    meta: { title: 'Zbanowani', incomplete: true },
  },
  {
    path: '/wiadomosci/:id(\\d+)',
    component: () => import('./ThreadPage.vue'),
    props: (route) => ({ id: Number(route.params.id) }),
    meta: { title: 'Wątek', incomplete: true },
  },
]
