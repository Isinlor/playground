import { PLACES } from '@orodlin/shared'
import type { GameRoute } from '@/router'

export const routes: GameRoute[] = [
  {
    path: PLACES.warehouse.path,
    component: () => import('./WarehousePage.vue'),
    meta: { title: PLACES.warehouse.label },
  },
  {
    path: `${PLACES.warehouse.path}/:resource`,
    component: () => import('./GoodPage.vue'),
    props: true,
    meta: { title: PLACES.warehouse.label },
  },
]
