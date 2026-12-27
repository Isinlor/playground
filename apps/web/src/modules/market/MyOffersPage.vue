<script setup lang="ts">
import { formatNumber, PLACES } from '@orodlin/shared'
import { RouterLink } from 'vue-router'
import { useAction, useGameQuery } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import { ActionButton, GamePage } from '@/ui'
import { MARKET_KEYS, MARKETS } from './markets'
import OwnOffers from './OwnOffers.vue'

const offers = useGameQuery((api) => api.market.myOffers)
const withdrawEverything = useAction((api) => api.market.withdrawEverything)
const busy = (data: Outputs['market']['myOffers']) => MARKET_KEYS.filter((market) => data[market].length)
</script>

<template>
  <GamePage v-slot="{ data }" title="Moje oferty" :query="offers">
    <ul aria-label="Liczba ofert">
      <li v-for="market in MARKET_KEYS" :key="market">
        <RouterLink :to="MARKETS[market].path">{{ MARKETS[market].label }}</RouterLink>: {{ formatNumber(data[market].length) }}
      </li>
    </ul>
    <p v-if="!busy(data).length" class="empty">Niczego teraz nie sprzedajesz.</p>
    <template v-else>
      <OwnOffers v-for="market in busy(data)" :key="market" :market="market" :offers="data[market]" />
      <ActionButton variant="danger" :action="withdrawEverything" confirm="Na pewno chcesz wycofać wszystkie oferty?">
        Wycofaj wszystkie oferty z wszystkich rynków
      </ActionButton>
    </template>
    <p><RouterLink :to="PLACES.market.path">Wróć na targowisko</RouterLink></p>
  </GamePage>
</template>
