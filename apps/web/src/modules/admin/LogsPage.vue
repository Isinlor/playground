<script setup lang="ts">
import { computed, ref } from 'vue'
import { formatDateTime } from '@/lib/dates'
import { useAction, useGameQuery } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import {
  ActionButton,
  type Column,
  DataTable,
  FilterForm,
  GamePage,
  PageNav,
  PlayerLink,
  RadioField,
  RichText,
  TextField,
  useListing,
} from '@/ui'

type Entry = Outputs['admin']['investigation']['journal']['entries'][number]
type Source = 'journal' | 'playerLogs'
const SOURCES: { value: Source; label: string }[] = [
  { value: 'journal', label: 'Dziennik władz' },
  { value: 'playerLogs', label: 'Dzienniki graczy' },
]
const source = ref<Source | null>('journal')
const listing = useListing('time', () => ({ ids: '', text: '' }))
listing.sort = { key: 'time', descending: true }
const journal = useGameQuery(
  (api) => api.admin.investigation.journal,
  () => listing.input,
  { keepPrevious: true, enabled: () => source.value === 'journal' },
)
const playerLogs = useGameQuery(
  (api) => api.admin.investigation.playerLogs,
  () => listing.input,
  { keepPrevious: true, enabled: () => source.value === 'playerLogs' },
)
const logs = computed(() => (source.value === 'journal' ? journal : playerLogs))
const clear = useAction((api) => api.admin.investigation.clearJournal)

const columns = computed<Column<Entry>[]>(() => [
  { key: 'time', label: 'Data', sortable: true },
  { key: 'author', label: source.value === 'journal' ? 'Kto' : 'Gracz', sortable: true },
  ...(source.value === 'journal' ? [{ key: 'player', label: 'Kogo dotyczy' }] : []),
  { key: 'text', label: 'Treść', sortable: true },
])
</script>

<template>
  <GamePage v-slot="{ data }" title="Logi graczy" :query="logs">
    <p>Tutaj możesz przeglądać logi z niektórych akcji graczy.</p>
    <RadioField v-model="source" class="source" label="Źródło" :options="SOURCES" />
    <FilterForm :listing="listing">
      <TextField v-model="listing.filters.ids" label="ID graczy" hint="Oddzielone przecinkami, np. 1, 2, 17" autocomplete="off" />
      <TextField v-model="listing.filters.text" label="Treść" hint="Gwiazdka zastępuje dowolny tekst" autocomplete="off" />
    </FilterForm>
    <DataTable
      v-model:sort="listing.sort"
      remote
      foldable
      label="Logi"
      :columns="columns"
      :rows="data.entries"
      :row-key="(row) => row.id"
      empty="Nie ma takich wpisów."
    >
      <template #time="{ row }"><span class="date">{{ formatDateTime(row.createdAt) }}</span></template>
      <template #author="{ row }"><PlayerLink :player="row.author" /></template>
      <template #player="{ row }"><PlayerLink v-if="row.player" :player="row.player" /></template>
      <template #text="{ row }"><RichText :source="row.body" /></template>
    </DataTable>
    <PageNav v-model="listing.page" :pages="data.pages" />
    <p v-if="source === 'journal'" class="actions">
      <ActionButton :action="clear" :input="undefined" variant="danger" confirm="Na pewno chcesz wyczyścić dziennik władz?">
        Wyczyść logi
      </ActionButton>
      <span class="muted">Po czyszczeniu zostaje wpis o tym, kto je wykonał.</span>
    </p>
  </GamePage>
</template>

<style scoped>
.source {
  margin-bottom: 0.75rem;
}
.date {
  white-space: nowrap;
}
</style>
