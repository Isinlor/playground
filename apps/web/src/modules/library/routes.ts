import type { GameRoute } from '@/router'

export const routes: GameRoute[] = [
  { path: '/biblioteka', component: () => import('./LibraryPage.vue'), meta: { title: 'Biblioteka' } },
  {
    path: '/biblioteka/:shelf(proza|poezja|ksiegi|warsztaty)',
    component: () => import('./ShelfPage.vue'),
    props: true,
    meta: { title: 'Biblioteka' },
  },
  {
    path: '/biblioteka/autor/:id(\\d+)',
    component: () => import('./AuthorPage.vue'),
    props: true,
    meta: { title: 'Teksty autora' },
  },
  {
    path: '/biblioteka/seria/:id(\\d+)',
    component: () => import('./SeriesPage.vue'),
    props: true,
    meta: { title: 'Seria' },
  },
  {
    path: '/biblioteka/tekst/:id(\\d+)',
    component: () => import('./TextPage.vue'),
    props: true,
    meta: { title: 'Biblioteka' },
  },
  { path: '/biblioteka/dodaj', component: () => import('./NewTextPage.vue'), meta: { title: 'Dodaj tekst' } },
  {
    path: '/biblioteka/poczekalnia',
    component: () => import('./QueuePage.vue'),
    meta: { title: 'Panel Bibliotekarza' },
  },
  {
    path: '/biblioteka/regulamin',
    component: () => import('./RulesPage.vue'),
    meta: { title: 'Regulamin Biblioteki' },
  },
]
