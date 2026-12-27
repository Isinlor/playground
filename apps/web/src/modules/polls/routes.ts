import type { GameRoute } from '@/router'

export const routes: GameRoute[] = [
  { path: '/ankiety', component: () => import('./PollPage.vue'), meta: { title: 'Hala Zgromadzeń' } },
  {
    path: '/ankiety/ostatnie',
    component: () => import('./RecentPollsPage.vue'),
    meta: { title: 'Ostatnie ankiety' },
  },
  { path: '/ankiety/nowa', component: () => import('./NewPollPage.vue'), meta: { title: 'Nowa ankieta' } },
  {
    path: '/ankiety/edycja',
    component: () => import('./EditPollPage.vue'),
    meta: { title: 'Edycja ankiety' },
  },
  {
    path: '/ankiety/:id(\\d+)',
    component: () => import('./PollCommentsPage.vue'),
    props: true,
    meta: { title: 'Ankieta' },
  },
]
