import { PLACES } from '@orodlin/shared'
import type { GameRoute } from '@/router'

export const routes: GameRoute[] = [
  {
    path: PLACES.quest.path,
    component: () => import('./QuestPage.vue'),
    meta: { title: 'Przygoda', incomplete: true },
  },
  {
    path: '/panel/zadania',
    component: () => import('./QuestSettingsPage.vue'),
    meta: { title: 'Panel zadań', incomplete: true },
  },
]
