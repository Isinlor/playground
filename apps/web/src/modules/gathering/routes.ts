import { PLACES } from '@orodlin/shared'
import type { GameRoute } from '@/router'

export const routes: GameRoute[] = [
  { path: PLACES.farm.path, component: () => import('./FarmPage.vue'), meta: { title: PLACES.farm.label } },
  {
    path: PLACES.lumberjack.path,
    component: () => import('./LumberjackPage.vue'),
    meta: { title: PLACES.lumberjack.label },
  },
  {
    path: PLACES.mines.path,
    component: () => import('./MinesPage.vue'),
    meta: { title: PLACES.mines.label },
  },
  {
    path: PLACES.mountainMine.path,
    component: () => import('./MountainMinePage.vue'),
    meta: { title: PLACES.mountainMine.label },
  },
  {
    path: PLACES.cleanup.path,
    component: () => import('./CleanupPage.vue'),
    meta: { title: PLACES.cleanup.label },
  },
  {
    path: PLACES.poorhouse.path,
    component: () => import('./PoorhousePage.vue'),
    meta: { title: PLACES.poorhouse.label },
  },
]
