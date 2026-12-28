<script setup lang="ts">
import { formatNumber, PLACES } from '@orodlin/shared'
import { RouterLink } from 'vue-router'
import { useGameQuery } from '@/lib/query'
import { GamePage, PlayerLink } from '@/ui'
import { MARKET_KEYS, MARKETS, offersOfSeller } from './markets'

const props = defineProps<{ id: number }>()
const seller = useGameQuery(
  (api) => api.market.seller,
  () => ({ playerId: props.id }),
)
</script>

<template>
  <GamePage v-slot="{ data }" title="Oferty gracza" :query="seller">
    <p>Sprzedający: <PlayerLink :player="data.player" /></p>
    <p v-if="MARKET_KEYS.every((key) => !data.counts[key])" class="empty">Ten gracz niczego teraz nie sprzedaje.</p>
    <ul v-else class="cards">
      <li v-for="key in MARKET_KEYS.filter((market) => data.counts[market])" :key="key" class="card">
        <h2><RouterLink :to="offersOfSeller(key, id)">{{ MARKETS[key].label }}</RouterLink></h2>
        <p>Oferty: {{ formatNumber(data.counts[key]) }}</p>
      </li>
    </ul>
    <p><RouterLink :to="PLACES.market.path">Wróć na targowisko</RouterLink></p>
  </GamePage>
</template>
