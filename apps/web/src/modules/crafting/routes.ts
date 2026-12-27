import { PLACES } from '@orodlin/shared'
import type { GameRoute } from '@/router'

const { smithy, sawmill, jeweller, alchemy, smelter, premium, donations } = PLACES

export const routes: GameRoute[] = [
  { path: smithy.path, component: () => import('./SmithyPage.vue'), meta: { title: 'Kuźnia' } },
  {
    path: `${smithy.path}/plany`,
    component: () => import('./SmithyPlansPage.vue'),
    meta: { title: 'Plany kowalskie' },
  },
  {
    path: `${smithy.path}/astral`,
    component: () => import('./SmithyAstralPage.vue'),
    meta: { title: 'Astralne konstrukcje' },
  },

  { path: sawmill.path, component: () => import('./SawmillPage.vue'), meta: { title: 'Tartak' } },
  {
    path: `${sawmill.path}/plany`,
    component: () => import('./SawmillPlansPage.vue'),
    meta: { title: 'Plany stolarskie' },
  },
  {
    path: `${sawmill.path}/licencje`,
    component: () => import('./LicencesPage.vue'),
    meta: { title: 'Licencje na wyrąb' },
  },
  {
    path: `${sawmill.path}/astral`,
    component: () => import('./SawmillAstralPage.vue'),
    meta: { title: 'Astralne konstrukcje' },
  },

  { path: jeweller.path, component: () => import('./JewellerPage.vue'), meta: { title: 'Jubiler' } },
  {
    path: `${jeweller.path}/artefakty`,
    component: () => import('./ArtefactsPage.vue'),
    meta: { title: 'Artefakty' },
  },
  {
    path: `${jeweller.path}/relikty`,
    component: () => import('./RelicsPage.vue'),
    meta: { title: 'Relikty' },
  },
  {
    path: `${jeweller.path}/plany`,
    component: () => import('./JewellerPlansPage.vue'),
    meta: { title: 'Plany pierścieni' },
  },
  {
    path: `${jeweller.path}/astral`,
    component: () => import('./JewellerAstralPage.vue'),
    meta: { title: 'Astralna biżuteria' },
  },

  {
    path: alchemy.path,
    component: () => import('./AlchemyPage.vue'),
    meta: { title: 'Pracownia alchemiczna' },
  },
  {
    path: `${alchemy.path}/przepisy`,
    component: () => import('./RecipesPage.vue'),
    meta: { title: 'Przepisy alchemiczne' },
  },
  {
    path: `${alchemy.path}/astral`,
    component: () => import('./AlchemyAstralPage.vue'),
    meta: { title: 'Astralne mikstury' },
  },

  { path: smelter.path, component: () => import('./SmelterPage.vue'), meta: { title: 'Huta' } },
  {
    path: `${smelter.path}/przetapianie`,
    component: () => import('./ScrapPage.vue'),
    meta: { title: 'Przetapianie ekwipunku' },
  },
  {
    path: `${smelter.path}/wzmacnianie`,
    component: () => import('./ReinforcePage.vue'),
    meta: { title: 'Wzmacnianie ekwipunku' },
  },

  { path: premium.path, component: () => import('./PremiumPage.vue'), meta: { title: 'Market Valarów' } },
  {
    path: donations.path,
    component: () => import('./DonationsPage.vue'),
    meta: { title: 'Dotacje', public: true },
  },
]
