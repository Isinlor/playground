import type { QueryClient } from '@tanstack/vue-query'
import { createRouter, createWebHistory, type RouteRecordRaw } from 'vue-router'
import { useFlash } from './lib/flash'
import { api } from './lib/trpc'

/**
 * Trasa gry: tytuł jest obowiązkowy, bo trafia do nagłówka i karty przeglądarki.
 * `public` to strony sprzed logowania, a `open` strony gry, które widzą także goście.
 */
export type GameRoute = RouteRecordRaw & {
  meta: { title: string; public?: boolean; open?: boolean; incomplete?: boolean }
}

/** Każdy moduł eksportuje `routes` z pliku `modules/<nazwa>/routes.ts`; tu nic się nie dopisuje. */
const modules = import.meta.glob<{ routes: GameRoute[] }>('./modules/*/routes.ts', { eager: true })
export const routes: GameRoute[] = Object.values(modules).flatMap((module) => module.routes)

export function createGameRouter(client: QueryClient) {
  const router = createRouter({
    history: createWebHistory(),
    routes,
    scrollBehavior: (to, _from, saved) => saved ?? (to.hash ? { el: to.hash } : { top: 0 }),
  })
  router.beforeEach(async (to) => {
    const me = await client.ensureQueryData({
      queryKey: ['shell', 'me', undefined],
      queryFn: () => api.shell.me.query(),
      revalidateIfStale: true,
    })
    if (to.meta.public || to.meta.open) return true
    if (!me) return { path: '/logowanie', query: { powrot: to.fullPath } }
    if (!me.complete && !to.meta.incomplete && !me.permissions.includes('omitCharacterFinishing')) {
      return '/kreator-postaci'
    }
    return true
  })
  router.afterEach((to, from) => {
    document.title = `${to.meta.title} - Orodlin`
    if (to.path !== from.path) useFlash().pageChanged()
  })
  return router
}
