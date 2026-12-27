import type { GameRoute } from '@/router'

export const routes: GameRoute[] = [
  { path: '/notatnik', component: () => import('./NotesPage.vue'), meta: { title: 'Notatnik' } },
]
