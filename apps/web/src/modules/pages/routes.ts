import { PLACES } from '@orodlin/shared'
import type { GameRoute } from '@/router'

/** Strony dla odwiedzających, jeszcze przed bramą królestwa. */
const outside: GameRoute[] = [
  { path: '/', component: () => import('./HomePage.vue'), meta: { title: 'O grze', public: true } },
  {
    path: '/o-grze',
    component: () => import('./AboutPage.vue'),
    meta: { title: 'Informacje o grze', public: true },
  },
  {
    path: '/aktualnosci',
    component: () => import('./PublicNewsPage.vue'),
    meta: { title: 'Wieści', public: true },
  },
  { path: '/regulamin', component: () => import('./RulesPage.vue'), meta: { title: 'Zasady', public: true } },
  {
    path: '/spolecznosc',
    component: () => import('./CommunityPage.vue'),
    meta: { title: 'Społeczność', public: true },
  },
  {
    path: '/kontakt',
    component: () => import('./ContactPage.vue'),
    meta: { title: 'Kontakt', public: true },
  },
  {
    path: '/wymagania',
    component: () => import('./RequirementsPage.vue'),
    meta: { title: 'Wymagania', public: true },
  },
  { path: '/zespol', component: () => import('./TeamPage.vue'), meta: { title: 'Zespół', public: true } },
  {
    path: '/zrzuty',
    component: () => import('./ScreensPage.vue'),
    meta: { title: 'Zrzuty ekranu', public: true },
  },
  {
    path: '/partnerzy',
    component: () => import('./PartnersPage.vue'),
    meta: { title: 'Partnerzy', public: true },
  },
  {
    path: '/materialy-promocyjne',
    component: () => import('./PromoPage.vue'),
    meta: { title: 'Promuj nas', public: true },
  },
  {
    path: '/profil/:id(\\d+)',
    component: () => import('./PublicProfilePage.vue'),
    props: true,
    meta: { title: 'Profil gracza', public: true },
  },
]
/** Wiedza o grze, dostępna dla graczy i dla gości. */
const guides: GameRoute[] = [
  { path: PLACES.help.path, component: () => import('./HelpPage.vue'), meta: { title: 'Pomoc', open: true } },
  {
    path: `${PLACES.help.path}/:topic`,
    component: () => import('./HelpTopicPage.vue'),
    props: true,
    meta: { title: 'Pomoc', open: true },
  },
  { path: PLACES.faq.path, component: () => import('./FaqPage.vue'), meta: { title: 'FAQ', open: true } },
  {
    path: PLACES.storyFaq.path,
    component: () => import('./StoryFaqPage.vue'),
    meta: { title: 'Fabularny FAQ', open: true },
  },
  {
    path: `${PLACES.encyclopedia.path}/:volume(zasoby|chowance|bostwa|klasy|rasy)?`,
    component: () => import('./EncyclopediaPage.vue'),
    props: true,
    meta: { title: 'Encyklopedia Orodlin', open: true },
  },
  { path: PLACES.map.path, component: () => import('./MapPage.vue'), meta: { title: 'Mapa', open: true } },
  {
    path: PLACES.ranking.path,
    component: () => import('./RankingPage.vue'),
    meta: { title: 'Ranking graczy', open: true },
  },
]
const places: GameRoute[] = [
  { path: PLACES.clock.path, component: () => import('./ClockPage.vue'), meta: { title: 'Zegar' } },
  { path: PLACES.monuments.path, component: () => import('./MonumentsPage.vue'), meta: { title: 'Posągi' } },
  {
    path: PLACES.landStats.path,
    component: () => import('./LandStatsPage.vue'),
    meta: { title: 'Statystyki krainy' },
  },
  {
    path: PLACES.hallOfFame.path,
    component: () => import('./HallOfFamePage.vue'),
    meta: { title: 'Hala Chwały' },
  },
  {
    path: PLACES.alley.path,
    component: () => import('./AlleyPage.vue'),
    meta: { title: 'Aleja Zasłużonych' },
  },
  { path: PLACES.vote.path, component: () => import('./VotePage.vue'), meta: { title: 'Głosuj na nas!' } },
]
export const routes: GameRoute[] = [
  ...outside,
  ...guides,
  ...places,
  {
    path: '/:rest(.*)*',
    component: () => import('./NotFoundPage.vue'),
    meta: { title: 'Nie ma takiego miejsca', public: true },
  },
]
