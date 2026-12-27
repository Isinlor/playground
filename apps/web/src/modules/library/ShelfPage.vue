<script setup lang="ts">
import { computed, ref } from 'vue'
import { RouterLink } from 'vue-router'
import { useGameQuery } from '@/lib/query'
import { DataTable, GamePage, RadioField, TabBar } from '@/ui'
import AuthorName from './AuthorName.vue'
import { KIND_LABELS, SHELVES, type Shelf, shelfTabs } from './kinds'
import TextShelf from './TextShelf.vue'

const props = defineProps<{ shelf: Shelf }>()
const kind = computed(() => SHELVES[props.shelf])
const view = ref<'texts' | 'authors' | 'series' | null>('texts')
const authors = useGameQuery(
  (api) => api.library.authors,
  () => ({ kind: kind.value }),
  { enabled: () => view.value === 'authors' },
)
const series = useGameQuery(
  (api) => api.library.series,
  () => ({ kind: kind.value }),
  { enabled: () => view.value === 'series' },
)
const NUMBERS = [
  { key: 'texts', label: 'Tekstów', numeric: true, sortable: true },
  { key: 'views', label: 'Czytań', numeric: true, sortable: true },
]
</script>

<template>
  <GamePage :title="KIND_LABELS[kind]">
    <TabBar label="Biblioteka" :tabs="shelfTabs" />
    <RadioField
      v-model="view"
      class="views"
      label="Pokaż listę"
      :options="[
        { value: 'texts', label: 'tekstów' },
        { value: 'authors', label: 'autorów' },
        { value: 'series', label: 'serii' },
      ]"
    />
    <TextShelf v-if="view === 'texts'" :kind="kind" />
    <DataTable
      v-else-if="view === 'authors' && authors.data.value"
      label="Autorzy"
      :columns="[{ key: 'authorName', label: 'Autor', sortable: true }, ...NUMBERS]"
      :rows="authors.data.value"
      :row-key="(row) => `${row.authorId}-${row.authorName}`"
      empty="Nikt tu jeszcze nie publikował."
    >
      <template #authorName="{ row }"><AuthorName :id="row.authorId" :name="row.authorName" /></template>
    </DataTable>
    <DataTable
      v-else-if="view === 'series' && series.data.value"
      label="Serie"
      :columns="[{ key: 'title', label: 'Seria', sortable: true }, { key: 'authorName', label: 'Autor', sortable: true }, ...NUMBERS]"
      :rows="series.data.value"
      :row-key="(row) => row.id"
      empty="Nie ma tu żadnej serii."
    >
      <template #title="{ row }"><RouterLink :to="`/biblioteka/seria/${row.id}`">{{ row.title }}</RouterLink></template>
      <template #authorName="{ row }"><AuthorName :id="row.authorId" :name="row.authorName" /></template>
    </DataTable>
  </GamePage>
</template>

<style scoped>
.views {
  display: flex;
  flex-wrap: wrap;
  gap: 0.25rem 1rem;
  margin: 0 0 1rem;
  padding: 0;
  border: 0;
}
</style>
