import type { GameRoute } from '@/router'

export const routes: GameRoute[] = [
  { path: '/portal', component: () => import('./TreasurePage.vue'), meta: { title: 'Portal' } },
  { path: '/astralny-plan', component: () => import('./PlanePage.vue'), meta: { title: 'Astralny plan' } },
]
