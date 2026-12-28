<script setup lang="ts">
import { LOCATION_LABELS, PLACES } from '@orodlin/shared'
import { RouterLink } from 'vue-router'
import { useAction, useGameQuery } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import { ActionButton, GamePage, RichText } from '@/ui'
import content from './content.json'
import HermitCare from './HermitCare.vue'

/** Las, góry, plaża i grota: strona pokazuje to miejsce, w którym gracz naprawdę jest. */
const overview = useGameQuery((api) => api.exploration.place.overview)
const walk = useAction((api) => api.exploration.place.walkToTown)

type Place = Outputs['exploration']['place']['overview']
const EXPLORE = {
  forest: 'Zwiedzaj las',
  mountains: 'Zwiedzaj góry',
  beach: 'Zwiedzaj plażę',
  cave: 'Zwiedzaj Grotę Piratów',
} as const
const PATHS = {
  altara: '',
  ardulith: 'Wąska ścieżka do Agarakar',
  town3: 'Wąska ścieżka do Pirackiej Przystani',
} as const
const description = ({ place, forest }: Place): string =>
  place === 'forest' ? content.places.forest[forest ?? 'calm'] : content.places[place]
</script>

<template>
  <GamePage v-slot="{ data }" :title="LOCATION_LABELS[overview.data.value?.place ?? 'forest']" :query="overview">
    <HermitCare v-if="data.dead" :town="data.town" :offering="data.offering ?? 0" />
    <template v-else>
      <RichText :source="description(data)" />
      <ul class="cards">
        <li v-if="data.place === 'forest' && data.forest !== 'burning'" class="card">
          <RouterLink :to="PLACES.lumberjack.path">Idź rąbać drewno</RouterLink>
        </li>
        <li v-if="data.place === 'mountains'" class="card">
          <RouterLink :to="PLACES.mountainMine.path">Idź do kopalni</RouterLink>
        </li>
        <li v-if="data.forest !== 'burning'" class="card">
          <RouterLink :to="PLACES.expedition.path">{{ EXPLORE[data.place] }}</RouterLink>
        </li>
        <li v-if="data.place !== 'forest'" class="card">
          <ActionButton :action="walk" variant="link">{{ PATHS[data.town] }}</ActionButton>
        </li>
        <li v-if="data.place === 'forest' || data.place === 'mountains'" class="card">
          <RouterLink :to="PLACES.stable.path">Stajnia</RouterLink>
        </li>
      </ul>
    </template>
  </GamePage>
</template>
