import { PLACES } from '@orodlin/shared'
import type { RouteComponent } from 'vue-router'
import type { GameRoute } from '@/router'

const page = (path: string, title: string, component: () => Promise<RouteComponent>): GameRoute => ({
  path,
  component,
  // Strony gracza rozpoznają go po ID z adresu.
  props: (route) => (route.params.id ? { id: Number(route.params.id) } : route.params),
  meta: { title, incomplete: true },
})
const { achievements, online, reputation, residents, staff, stats } = PLACES

export const routes: GameRoute[] = [
  page('/gracz/:id(\\d+)', 'Profil mieszkańca', () => import('./ProfilePage.vue')),
  { path: stats.path, component: () => import('./StatsPage.vue'), meta: { title: stats.label } },
  page(residents.path, residents.label, () => import('./ResidentsPage.vue')),
  page(online.path, online.label, () => import('./OnlinePage.vue')),
  page(staff.path, staff.label, () => import('./StaffPage.vue')),
  page(achievements.path, achievements.label, () => import('./AchievementsPage.vue')),
  page(
    `${achievements.path}/gracz/:id(\\d+)`,
    'Osiągnięcia gracza',
    () => import('./PlayerAchievementsPage.vue'),
  ),
  page(`${achievements.path}/krainy`, 'Osiągnięcia krainy', () => import('./LandAchievementsPage.vue')),
  page(`${achievements.path}/krainy/:name`, 'Osiągnięcie', () => import('./AchievementPage.vue')),
  page(reputation.path, reputation.label, () => import('./ReputationPage.vue')),
  page(`${reputation.path}/:id(\\d+)`, 'Lista zasług', () => import('./ReputationHistoryPage.vue')),
]
