import type { GameRoute } from '@/router'

export const routes: GameRoute[] = [
  { path: '/skarbiec', component: () => import('./BankPage.vue'), meta: { title: 'Skarbiec' } },
  {
    path: '/skarbiec/astralny',
    component: () => import('./AstralVaultPage.vue'),
    meta: { title: 'Astralny skarbiec' },
  },
  {
    path: '/krasnoludzki-bank',
    component: () => import('./DwarvenBankPage.vue'),
    meta: { title: 'Krasnoludzki Bank' },
  },
]
