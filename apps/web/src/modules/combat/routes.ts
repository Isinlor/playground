import type { GameRoute } from '@/router'

export const routes: GameRoute[] = [
  { path: '/arena', component: () => import('./ArenaPage.vue'), meta: { title: 'Arena Walk' } },
  { path: '/arena/rywale', component: () => import('./RivalsPage.vue'), meta: { title: 'Rywale' } },
  {
    path: '/arena/potwory',
    component: () => import('./ArenaMonstersPage.vue'),
    meta: { title: 'Potwory na arenie' },
  },
  {
    path: '/arena/potwory/:id(\\d+)',
    component: () => import('./ArenaMonsterPage.vue'),
    props: (route) => ({ id: Number(route.params.id) }),
    meta: { title: 'Potwór' },
  },
  { path: '/walka', component: () => import('./TurnFightPage.vue'), meta: { title: 'Walka' } },
  { path: '/uzdrowiciel', component: () => import('./HospitalPage.vue'), meta: { title: 'Uzdrowiciel' } },
  { path: '/trening', component: () => import('./TrainingPage.vue'), meta: { title: 'Szkolenie' } },
  {
    path: '/punkty-astralne',
    component: () => import('./AstralPointsPage.vue'),
    meta: { title: 'Astralne Punkty' },
  },
  {
    path: '/bestiariusz',
    component: () => import('./BestiaryPage.vue'),
    meta: { title: 'Bestiariusz', public: true },
  },
  {
    path: '/bestiariusz/:id(\\d+)',
    component: () => import('./BeastPage.vue'),
    props: (route) => ({ id: Number(route.params.id) }),
    meta: { title: 'Bestia', public: true },
  },
  {
    path: '/historia-walk',
    component: () => import('./FightLogsPage.vue'),
    meta: { title: 'Historia walk' },
  },
  {
    path: '/historia-walk/:id(\\d+)',
    component: () => import('./FightLogsPage.vue'),
    props: (route) => ({ id: Number(route.params.id) }),
    meta: { title: 'Historia walk' },
  },
  {
    path: '/historia-walk/raport/:id(\\d+)',
    component: () => import('./FightLogPage.vue'),
    props: (route) => ({ id: Number(route.params.id) }),
    meta: { title: 'Przebieg walki' },
  },
]
