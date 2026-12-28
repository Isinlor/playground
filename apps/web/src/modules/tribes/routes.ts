import type { GameRoute } from '@/router'

const route = (path: string, title: string, component: GameRoute['component'], props = false): GameRoute =>
  ({ path, component, props, meta: { title } }) as GameRoute

export const routes: GameRoute[] = [
  route('/klany', 'Klany', () => import('./DirectoryPage.vue')),
  route('/klany/zaloz', 'Załóż klan', () => import('./FoundPage.vue')),
  route('/klany/:id(\\d+)', 'Klan', () => import('./PublicPage.vue'), true),
  route('/moj-klan', 'Plac klanowy', () => import('./SquarePage.vue')),
  route('/moj-klan/informacje', 'Klan: informacje', () => import('./InfoPage.vue')),
  route('/moj-klan/warsztat', 'Klan: warsztat', () => import('./WorkshopPage.vue')),
  route('/moj-klan/skarbiec', 'Skarbiec klanowy', () => import('./TreasuryPage.vue')),
  route('/moj-klan/magazyn', 'Magazyn klanowy', () => import('./WarehousePage.vue')),
  route('/moj-klan/zielnik', 'Zielnik klanowy', () => import('./HerbariumPage.vue')),
  route('/moj-klan/zbrojownia', 'Zbrojownia klanowa', () => import('./ArmoryPage.vue')),
  route('/moj-klan/apteka', 'Apteka klanowa', () => import('./DrugstorePage.vue')),
  route('/moj-klan/magazyn-astralny', 'Magazyn astralny', () => import('./AstralPage.vue')),
  route('/moj-klan/swiatynia', 'Świątynia klanowa', () => import('./TemplePage.vue')),
  route('/moj-klan/magazyn-wojskowy', 'Magazyn wojskowy', () => import('./StoragePage.vue')),
  route('/moj-klan/koszary', 'Koszary', () => import('./BarracksPage.vue')),
  route('/moj-klan/kwatera-glowna', 'Kwatera Główna: pobór', () => import('./RecruitmentPage.vue')),
  route('/moj-klan/kwatera-glowna/obronnosc', 'Obronność klanu', () => import('./DefencePage.vue')),
  route('/moj-klan/kwatera-glowna/armie', 'Operacje wojskowe', () => import('./ArmiesPage.vue')),
  route('/moj-klan/kwatera-glowna/nowa-armia', 'Nowa armia', () => import('./NewArmyPage.vue')),
  route('/moj-klan/karczma', 'Karczma klanowa', () => import('./TavernPage.vue')),
  route('/moj-klan/forum', 'Forum klanu', () => import('./ForumPage.vue')),
  route('/moj-klan/forum/:id(\\d+)', 'Forum klanu', () => import('./TopicPage.vue'), true),
  route('/moj-klan/zarzadzanie', 'Profil klanu', () => import('./ProfilePage.vue')),
  route('/moj-klan/zarzadzanie/czlonkowie', 'Członkowie klanu', () => import('./MembersPage.vue')),
  route('/moj-klan/zarzadzanie/rangi', 'Rangi klanowe', () => import('./RanksPage.vue')),
  route('/moj-klan/zarzadzanie/listy', 'Listy do klanowiczów', () => import('./MailingPage.vue')),
  route('/moj-klan/akcje', 'Klan: akcje', () => import('./ActionsPage.vue')),
]
