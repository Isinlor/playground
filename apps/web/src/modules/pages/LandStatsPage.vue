<script setup lang="ts">
import {
  CLASS_LABELS,
  DEITY_LABELS,
  formatDecimal,
  formatNumber,
  GENDER_LABELS,
  RACE_LABELS,
} from '@orodlin/shared'
import { computed } from 'vue'
import { useGameQuery } from '@/lib/query'
import { DataTable, GamePage, PageSection } from '@/ui'

const stats = useGameQuery((api) => api.pages.landStats)
const DIVISIONS = [
  { key: 'gender', title: 'Płeć', labels: GENDER_LABELS, none: 'Brak wybranej płci' },
  { key: 'race', title: 'Rasa', labels: RACE_LABELS, none: 'Brak wybranej rasy' },
  { key: 'class', title: 'Klasa', labels: CLASS_LABELS, none: 'Brak wybranej klasy' },
  { key: 'deity', title: 'Bóstwo', labels: DEITY_LABELS, none: 'Brak wybranego bóstwa' },
] as const
const divisions = computed(() => {
  const data = stats.data.value
  if (!data) return []
  return DIVISIONS.map(({ key, title, labels, none }) => ({
    title,
    rows: data[key].map((row) => ({
      name: row.value ? (labels as Record<string, string>)[row.value]! : none,
      count: row.count,
      percent: row.percent,
    })),
  }))
})
</script>

<template>
  <GamePage v-slot="{ data }" title="Statystyki krainy" :query="stats">
    <p>Liczba graczy: <strong>{{ formatNumber(data.population) }}</strong>. Oto podział społeczeństwa ze względu na:</p>
    <div class="columns">
      <PageSection v-for="division in divisions" :key="division.title" :title="division.title">
        <DataTable
          :label="division.title"
          :columns="[
            { key: 'name', label: 'Nazwa' },
            { key: 'count', label: 'Graczy', numeric: true },
            { key: 'percent', label: 'Populacji', numeric: true, value: (row) => `${formatDecimal(row.percent)}%` },
          ]"
          :rows="division.rows"
          :row-key="(row) => row.name"
        />
      </PageSection>
    </div>
  </GamePage>
</template>
