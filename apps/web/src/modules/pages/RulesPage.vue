<script setup lang="ts">
import { formatDate } from '@/lib/dates'
import { useGameQuery } from '@/lib/query'
import { GamePage, PageSection, RichText } from '@/ui'

const code = useGameQuery((api) => api.pages.rules)
</script>

<template>
  <GamePage v-slot="{ data }" title="Zasady" :query="code">
    <PageSection v-if="data" :title="data.title">
      <RichText :source="data.body" />
      <p class="muted">Obowiązuje w tym brzmieniu od {{ formatDate(data.updatedAt) }}.</p>
    </PageSection>
    <p v-else class="empty">Sędziowie nie ogłosili jeszcze kodeksu.</p>
  </GamePage>
</template>
