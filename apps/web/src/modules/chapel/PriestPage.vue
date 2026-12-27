<script setup lang="ts">
import { RouterLink } from 'vue-router'
import { useGameQuery } from '@/lib/query'
import { GamePage, PageSection } from '@/ui'
import CoupleCard from './CoupleCard.vue'

const couples = useGameQuery((api) => api.chapel.couples)
</script>

<template>
  <GamePage v-slot="{ data }" title="Zarządzaj ślubami" :query="couples">
    <PageSection title="Nowe śluby">
      <ul v-if="data.some((couple) => !couple.weddingAt)" class="stack">
        <CoupleCard v-for="couple in data.filter((one) => !one.weddingAt)" :key="couple.id" :couple="couple" />
      </ul>
      <p v-else class="empty">Brak nowych ślubów.</p>
    </PageSection>
    <PageSection title="Śluby z ustaloną datą">
      <ul v-if="data.some((couple) => couple.weddingAt)" class="stack">
        <CoupleCard v-for="couple in data.filter((one) => one.weddingAt)" :key="couple.id" :couple="couple" />
      </ul>
      <p v-else class="empty">Brak ślubów z ustawioną datą.</p>
    </PageSection>
    <RouterLink to="/kaplica">Wróć do kaplicy</RouterLink>
  </GamePage>
</template>
