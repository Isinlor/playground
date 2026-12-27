import { PLACES } from '@orodlin/shared'
import { useRoute } from 'vue-router'
import type { Api, Outputs } from '@/lib/trpc'
import { useListing } from '@/ui'

/** Rynki, na których handluje się tymi samymi akcjami, oraz osobny rynek chowańców. */
export type MarketKey = keyof Outputs['market']['myOffers']
export type StallKey = Exclude<MarketKey, 'cores'>

export const MARKETS: Record<MarketKey, { path: string; label: string; text: string }> = {
  minerals: { ...PLACES.mineralMarket, text: 'Rudy, metale i drewno.' },
  herbs: { ...PLACES.herbMarket, text: 'Zioła i ich nasiona.' },
  items: { ...PLACES.itemMarket, text: 'Broń, zbroje, łuki, strzały, różdżki i szaty.' },
  potions: { ...PLACES.potionMarket, text: 'Mikstury lecznicze, many, trucizny i antidota.' },
  astral: {
    ...PLACES.astralMarket,
    text: 'Fragmenty map, planów, przepisów i wzorów oraz gotowe komponenty.',
  },
  rings: { ...PLACES.ringMarket, text: 'Pierścienie od jubilerów i ze sklepów.' },
  cores: { ...PLACES.coreMarket, text: 'Chowańce szukające nowego właściciela.' },
}
export const MARKET_KEYS = Object.keys(MARKETS) as MarketKey[]

/** Adres rynku z ofertami jednego sprzedawcy. */
export const SELLER_PARAM = 'sprzedawca'
export const offersOfSeller = (market: MarketKey, sellerId: number) =>
  `${MARKETS[market].path}?${SELLER_PARAM}=${sellerId}`
export const sellerPath = (sellerId: number) => `${PLACES.market.path}/gracz/${sellerId}`

/** Lista ofert z filtrem sprzedawcy, który może przyjść w adresie strony. */
export function useMarketListing<Filters extends object>(emptyFilters: () => Filters) {
  const wanted = Number(useRoute().query[SELLER_PARAM])
  return useListing(
    'newest',
    () => ({ ...emptyFilters(), sellerId: null as number | null }),
    (wanted ? { sellerId: wanted } : {}) as Partial<Filters & { sellerId: number | null }>,
  )
}

/** Akcje na własnej ofercie; chowańce mają je w swoim module, ale pod tą samą postacią. */
export const ownOfferApi = (api: Api, market: MarketKey) =>
  market === 'cores'
    ? {
        withdraw: {
          mutate: ({ offerId }: { offerId: number }) => api.cores.market.withdraw.mutate({ coreId: offerId }),
        },
        changePrice: {
          mutate: ({ offerId, price }: { offerId: number; price: number }) =>
            api.cores.market.changePrice.mutate({ coreId: offerId, price }),
        },
      }
    : api.market[market]
