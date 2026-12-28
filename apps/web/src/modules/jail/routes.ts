import type { GameRoute } from '@/router'

export const routes: GameRoute[] = [
  { path: '/lochy', component: () => import('./JailPage.vue'), meta: { title: 'Lochy' } },
]
