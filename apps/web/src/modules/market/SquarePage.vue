<script setup lang="ts">
import { PLACES } from '@orodlin/shared'
import { ref } from 'vue'
import { RouterLink, useRouter } from 'vue-router'
import { useGameQuery } from '@/lib/query'
import { GamePage, PageSection, PlayerField, RichText } from '@/ui'
import content from './content.json'
import { MARKET_KEYS, MARKETS, sellerPath } from './markets'

const square = useGameQuery((api) => api.market.square)
/** Plac w Meredith wygląda za każdym razem trochę inaczej. */
const mood = Math.random()
const sceneOf = (scenes: string[]) => scenes[Math.floor(mood * scenes.length)]!

const router = useRouter()
const sellerId = ref<number | null>(null)
function showSeller() {
  if (sellerId.value !== null) void router.push(sellerPath(sellerId.value))
}
</script>

<template>
  <GamePage v-slot="{ data }" title="Targowisko" :query="square">
    <RichText :source="sceneOf(content.square[data.town])" />
    <ul class="cards">
      <li v-for="key in MARKET_KEYS" :key="key" class="card">
        <h2><RouterLink :to="MARKETS[key].path">{{ MARKETS[key].label }}</RouterLink></h2>
        <p>{{ MARKETS[key].text }}</p>
      </li>
      <li class="card">
        <h2><RouterLink :to="PLACES.myOffers.path">{{ PLACES.myOffers.label }}</RouterLink></h2>
        <p>Wszystko, co wystawiasz na sprzedaż, w jednym miejscu.</p>
      </li>
    </ul>
    <PageSection title="Oferty gracza">
      <form class="form inline" novalidate @submit.prevent="showSeller">
        <PlayerField v-model="sellerId" label="Sprzedający" />
        <div class="actions"><button type="submit" class="btn">Szukaj ofert</button></div>
      </form>
    </PageSection>
  </GamePage>
</template>
