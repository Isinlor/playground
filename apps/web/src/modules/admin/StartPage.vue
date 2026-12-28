<script setup lang="ts">
import { stripBBCode } from '@orodlin/shared'
import { RouterLink } from 'vue-router'
import { useGameQuery } from '@/lib/query'
import { GamePage, PageSection } from '@/ui'

/** Tyle znaków tekstu widać, zanim trzeba kliknąć „Czytaj dalej”. */
const TEASER = 500
const teaser = (body: string) => {
  const text = stripBBCode(body)
  return text.length > TEASER ? `${text.slice(0, TEASER)}…` : text
}
const start = useGameQuery((api) => api.admin.start)
const PLACES = [
  { to: '/kroniki', label: 'Kroniki' },
  { to: '/biblioteka', label: 'Biblioteka' },
  { to: '/straznica', label: 'Strażnica' },
  { to: '/krasnoludzki-bank', label: 'Krasnoludzki Bank' },
]
</script>

<template>
  <GamePage v-slot="{ data }" title="Start" :query="start">
    <PageSection title="Wieści">
      <template v-if="data.update">
        <h3>{{ data.update.title }}</h3>
        <p class="teaser">{{ teaser(data.update.body) }}</p>
        <RouterLink :to="`/wiesci/${data.update.id}`">Czytaj dalej »</RouterLink>
      </template>
      <p v-else class="empty">Nie ma jeszcze żadnych wieści.</p>
    </PageSection>
    <PageSection title="Plotki">
      <template v-if="data.gossip">
        <h3>{{ data.gossip.title }}</h3>
        <p class="teaser">{{ teaser(data.gossip.body) }}</p>
        <RouterLink :to="`/plotki/${data.gossip.id}`">Czytaj dalej »</RouterLink>
      </template>
      <p v-else class="empty">Nikt jeszcze nie plotkuje.</p>
    </PageSection>
    <PageSection title="Na skróty">
      <ul class="plain actions">
        <li v-for="place in PLACES" :key="place.to"><RouterLink class="btn quiet" :to="place.to">{{ place.label }}</RouterLink></li>
      </ul>
    </PageSection>
  </GamePage>
</template>

<style scoped>
.teaser {
  white-space: pre-line;
  overflow-wrap: anywhere;
}
</style>
