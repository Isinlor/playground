import { PLACES } from '@orodlin/shared'
import type { GameRoute } from '@/router'

const place = ({ path, label }: { path: string; label: string }) => ({ path, meta: { title: label } })

export const routes: GameRoute[] = [
  { ...place(PLACES.market), component: () => import('./SquarePage.vue') },
  { ...place(PLACES.myOffers), component: () => import('./MyOffersPage.vue') },
  {
    path: `${PLACES.market.path}/gracz/:id(\\d+)`,
    component: () => import('./SellerPage.vue'),
    props: (to) => ({ id: Number(to.params.id) }),
    meta: { title: 'Oferty gracza' },
  },
  {
    ...place(PLACES.mineralMarket),
    component: () => import('./ResourceMarketPage.vue'),
    props: { market: 'minerals' },
  },
  {
    ...place(PLACES.herbMarket),
    component: () => import('./ResourceMarketPage.vue'),
    props: { market: 'herbs' },
  },
  { ...place(PLACES.itemMarket), component: () => import('./ItemMarketPage.vue') },
  { ...place(PLACES.potionMarket), component: () => import('./PotionMarketPage.vue') },
  { ...place(PLACES.astralMarket), component: () => import('./AstralMarketPage.vue') },
  { ...place(PLACES.ringMarket), component: () => import('./RingMarketPage.vue') },
]
