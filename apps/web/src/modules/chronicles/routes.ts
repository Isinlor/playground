import type { GameRoute } from '@/router'

export const routes: GameRoute[] = [
  { path: '/kroniki', component: () => import('./ChroniclesPage.vue'), meta: { title: 'Kroniki Orodlin' } },
  {
    path: '/kroniki/:id(\\d+)',
    component: () => import('./EntryPage.vue'),
    props: true,
    meta: { title: 'Kroniki Orodlin' },
  },
  {
    path: '/kroniki/zdarzenia',
    component: () => import('./WorldEventsPage.vue'),
    meta: { title: 'Zdarzenia losowe' },
  },
  {
    path: '/kroniki/propozycja',
    component: () => import('./ProposePage.vue'),
    meta: { title: 'Propozycja wydarzenia' },
  },
  { path: '/kroniki/pisz', component: () => import('./WritePage.vue'), meta: { title: 'Pisz Kroniki' } },
  {
    path: '/kroniki/propozycje',
    component: () => import('./ProposalsPage.vue'),
    meta: { title: 'Nadesłane propozycje' },
  },
  {
    path: '/pradawne-kroniki',
    component: () => import('./ancient/AncientPage.vue'),
    meta: { title: 'Pradawne Kroniki' },
  },
  {
    path: '/pradawne-kroniki/:realm(wasteland|vallheru)/spis',
    component: () => import('./ancient/MembersPage.vue'),
    props: true,
    meta: { title: 'Spis powszechny' },
  },
  {
    path: '/pradawne-kroniki/:realm(wasteland|vallheru)/biblioteka',
    component: () => import('./ancient/AncientLibraryPage.vue'),
    props: true,
    meta: { title: 'Dawna biblioteka' },
  },
  {
    path: '/pradawne-kroniki/:realm(wasteland|vallheru)/bohaterowie',
    component: () => import('./ancient/FamePage.vue'),
    props: true,
    meta: { title: 'Dawni bohaterowie' },
  },
  {
    path: '/pradawne-kroniki/wasteland/kronika',
    component: () => import('./ancient/AncientChroniclePage.vue'),
    meta: { title: 'Kronika Wastelandu' },
  },
  {
    path: '/pradawne-kroniki/vallheru/vallweek',
    component: () => import('./ancient/VallweekPage.vue'),
    meta: { title: 'Vallweek' },
  },
  {
    path: '/pradawne-kroniki/zwoj/:collection(wasteland-library|wasteland-chronicle|vallheru-library|vallheru-newspaper)/:id(\\d+)',
    component: () => import('./ancient/ScrollPage.vue'),
    props: true,
    meta: { title: 'Pradawne Kroniki' },
  },
]
