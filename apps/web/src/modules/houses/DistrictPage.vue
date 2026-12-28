<script setup lang="ts">
import { PLACES } from '@orodlin/shared'
import { RouterLink } from 'vue-router'
import { useGameQuery } from '@/lib/query'
import { GamePage, RichText } from '@/ui'
import content from './content.json'
import HouseTabs from './HouseTabs.vue'

const district = useGameQuery((api) => api.houses.overview)
const home = PLACES.houses.path
</script>

<template>
  <GamePage v-slot="{ data }" title="Domy graczy" :query="district">
    <HouseTabs />
    <RichText :source="content.district[data.town][data.variant]!" />
    <ul>
      <template v-if="data.hasHome">
        <li><RouterLink :to="`${home}/moj`">Idź do swojego domu</RouterLink></li>
        <li><RouterLink :to="`${home}/warsztat`">Zajrzyj do warsztatu budowlanego</RouterLink></li>
      </template>
      <li v-else><RouterLink :to="`${home}/ziemia`">Kup ziemię pod dom</RouterLink></li>
      <li><RouterLink :to="`${home}/lista`">Zobacz listę domów</RouterLink></li>
      <li><RouterLink :to="`${home}/na-sprzedaz`">Zobacz listę domów na sprzedaż</RouterLink></li>
    </ul>
  </GamePage>
</template>
