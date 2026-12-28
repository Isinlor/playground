import type { RouteComponent } from 'vue-router'
import type { GameRoute } from '@/router'

const page = (
  path: string,
  title: string,
  component: () => Promise<RouteComponent>,
  meta: { public?: boolean } = {},
): GameRoute => ({
  path: `/konto${path}`,
  component,
  meta: { title, incomplete: true, ...meta },
})

export const routes: GameRoute[] = [
  page('', 'Opcje konta', () => import('./AccountPage.vue')),
  page('/imie', 'Zmień imię', () => import('./NamePage.vue')),
  page('/haslo', 'Zmień hasło', () => import('./PasswordPage.vue')),
  page('/profil', 'Edytuj profil', () => import('./ProfileSectionsPage.vue')),
  page('/rangi', 'Twoje rangi', () => import('./RolesPage.vue')),
  page('/kontakt', 'Informacje kontaktowe', () => import('./ContactPage.vue')),
  page('/potwierdz-email', 'Potwierdzenie adresu e-mail', () => import('./ConfirmEmailPage.vue'), {
    public: true,
  }),
  page('/awatar', 'Awatar', () => import('./AvatarPage.vue')),
  page('/reset', 'Resetuj postać', () => import('./ResetPage.vue')),
  page('/reset/potwierdz', 'Reset postaci', () => import('./ConfirmResetPage.vue'), { public: true }),
  page('/immunitet', 'Immunitet', () => import('./ImmunityPage.vue')),
  page('/zamrozenie', 'Zamrożenie konta', () => import('./FreezePage.vue')),
  page('/opcje', 'Dodatkowe opcje', () => import('./OptionsPage.vue')),
  page('/zakladki', 'Zakładki menu', () => import('./TabsPage.vue')),
  page('/odnosniki', 'Własne odnośniki', () => import('./LinksPage.vue')),
  page('/opis', 'Opis postaci', () => import('./DescriptionPage.vue')),
  page('/sygnatury', 'Sygnatury', () => import('./SignaturesPage.vue')),
  page('/blad', 'Zgłoś błąd', () => import('./BugReportPage.vue')),
  page('/usuniecie', 'Usunięcie konta', () => import('./DeletePage.vue')),
]
