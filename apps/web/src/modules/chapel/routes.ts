import type { GameRoute } from '@/router'

export const routes: GameRoute[] = [
  { path: '/kaplica', component: () => import('./ChapelPage.vue'), meta: { title: 'Kaplica' } },
  { path: '/kaplica/zglos', component: () => import('./DeclarationPage.vue'), meta: { title: 'Zgłoś ślub' } },
  {
    path: '/kaplica/zarzadzaj',
    component: () => import('./PriestPage.vue'),
    meta: { title: 'Zarządzaj ślubami' },
  },
  {
    path: '/kaplica/ceremonia',
    component: () => import('./CeremonyPage.vue'),
    meta: { title: 'Ceremonia ślubna' },
  },
]
