import type { GameRoute } from '@/router'

export const routes: GameRoute[] = [
  {
    path: '/logowanie',
    component: () => import('./LoginPage.vue'),
    meta: { title: 'Logowanie', public: true },
  },
  {
    path: '/rejestracja',
    component: () => import('./RegisterPage.vue'),
    meta: { title: 'Rejestracja', public: true },
  },
  {
    path: '/rejestracja/spolecznosciowa',
    component: () => import('./ProviderRegisterPage.vue'),
    meta: { title: 'Dokończ rejestrację', public: true },
  },
  {
    path: '/zapomniane-haslo',
    component: () => import('./ForgottenPasswordPage.vue'),
    meta: { title: 'Zapomniane hasło', public: true },
  },
  {
    path: '/nowe-haslo',
    component: () => import('./ResetPasswordPage.vue'),
    meta: { title: 'Nowe hasło', public: true },
  },
  {
    path: '/konto/polaczone',
    component: () => import('./LinkedProvidersPage.vue'),
    meta: { title: 'Połączone konta', incomplete: true },
  },
]
