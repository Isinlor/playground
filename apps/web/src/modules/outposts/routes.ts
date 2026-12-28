import type { GameRoute } from '@/router'

const room = (path: string, title: string, component: GameRoute['component']): GameRoute =>
  ({ path: `/straznica${path}`, component, meta: { title } }) as GameRoute

export const routes: GameRoute[] = [
  room('', 'Strażnica', () => import('./CourtyardPage.vue')),
  room('/kwatera-glowna', 'Strażnica: Kwatera Główna', () => import('./HeadquartersPage.vue')),
  room('/poborca', 'Strażnica: Poborca', () => import('./TaxesPage.vue')),
  room('/komnata-zbrojen', 'Strażnica: Komnata Zbrojeń', () => import('./ArmouryPage.vue')),
  room('/skarbiec', 'Strażnica: Skarbiec', () => import('./TreasuryPage.vue')),
  room('/sztab', 'Strażnica: Sztab', () => import('./StaffPage.vue')),
  room('/wywiad', 'Strażnica: Wywiad', () => import('./ScoutingPage.vue')),
  room('/legowiska', 'Strażnica: Legowiska', () => import('./BeastsPage.vue')),
  room('/kwatery', 'Strażnica: Kwatery', () => import('./VeteransPage.vue')),
]
