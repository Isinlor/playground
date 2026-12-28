import type { GameRoute } from '@/router'

type PageLoader = Extract<GameRoute['component'], () => Promise<unknown>>
/** Panele otwierają się także władzom, które nie dokończyły tworzenia własnej postaci. */
const panel = (path: string, title: string, component: PageLoader): GameRoute => ({
  path: `/panel/${path}`,
  component,
  meta: { title, incomplete: true },
})

export const routes: GameRoute[] = [
  { path: '/start', component: () => import('./StartPage.vue'), meta: { title: 'Start' } },

  panel('administracja', 'Panel administracyjny', () => import('./AdministrationPage.vue')),
  panel('ksiecia', 'Panel Księcia', () => import('./PrincePage.vue')),
  panel('mistrza-gry', 'Panel Mistrza Gry', () => import('./GameMasterPage.vue')),
  panel('sedziego', 'Panel Sędziego', () => import('./JudgePage.vue')),
  panel('karczmarza', 'Panel Karczmarza', () => import('./InnkeeperPage.vue')),
  panel('techniczny', 'Panel techniczny', () => import('./TechnicalPage.vue')),
  panel('role', 'Rangi i uprawnienia', () => import('./RolesPage.vue')),
  {
    path: '/panel/role/:id(\\d+)',
    component: () => import('./RolePage.vue'),
    props: true,
    meta: { title: 'Ranga', incomplete: true },
  },

  panel('lochy', 'Więźniowie', () => import('./PrisonersPage.vue')),
  panel('grzywna', 'Grzywna', () => import('./FinePage.vue')),
  panel('blokada-poczty', 'Blokada poczty', () => import('./MailBansPage.vue')),
  panel('postac', 'Imię, profil i wizerunek gracza', () => import('./PersonPage.vue')),
  panel('blokady', 'Blokady', () => import('./BansPage.vue')),
  panel('konta', 'Konta graczy', () => import('./AccountsPage.vue')),
  panel('nagrody', 'Reputacja i dotacje', () => import('./RewardsPage.vue')),
  panel('dzienniki', 'Logi graczy', () => import('./LogsPage.vue')),
  panel('adresy-ip', 'Szpiegowanie IP', () => import('./SharedIpsPage.vue')),
  panel('wielokrotne-konta', 'Szukanie multikont', () => import('./MultiAccountsPage.vue')),
  panel('poczta-gracza', 'Poczta gracza', () => import('./PlayerMailPage.vue')),
  panel('sklepy', 'Przedmioty, plany i czary', () => import('./CataloguePage.vue')),
  panel('potwory', 'Potwory', () => import('./MonstersPage.vue')),
  panel('slowa-zabronione', 'Słowa zabronione', () => import('./BadWordsPage.vue')),
  panel('rozsylka', 'Listy do graczy', () => import('./LettersPage.vue')),
  panel('swiat', 'Ustawienia gry', () => import('./WorldPage.vue')),
]
