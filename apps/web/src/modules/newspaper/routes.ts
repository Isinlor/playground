import type { GameRoute } from '@/router'

export const routes: GameRoute[] = [
  { path: '/gazeta', component: () => import('./NewspaperPage.vue'), meta: { title: 'Redakcja gazety' } },
  {
    path: '/gazeta/numer/:id(\\d+)',
    component: () => import('./IssuePage.vue'),
    props: true,
    meta: { title: 'Głos Orodlinu' },
  },
  {
    path: '/gazeta/artykul/:id(\\d+)',
    component: () => import('./ArticlePage.vue'),
    props: true,
    meta: { title: 'Głos Orodlinu' },
  },
  {
    path: '/gazeta/artykul/:id(\\d+)/edycja',
    component: () => import('./EditArticlePage.vue'),
    props: true,
    meta: { title: 'Poprawianie artykułu' },
  },
  {
    path: '/gazeta/archiwum',
    component: () => import('./ArchivePage.vue'),
    meta: { title: 'Archiwum Głosu Orodlinu' },
  },
  {
    path: '/gazeta/poczta',
    component: () => import('./MailboxPage.vue'),
    meta: { title: 'Skrzynka pocztowa' },
  },
  {
    path: '/gazeta/redakcja',
    component: () => import('./EditorialPage.vue'),
    meta: { title: 'Redakcja Głosu Orodlinu' },
  },
]
