<script setup lang="ts">
import { RACE_LABELS } from '@orodlin/shared'
import { computed } from 'vue'
import { useRoute } from 'vue-router'
import { useMe } from '@/lib/me'
import { useGameQuery } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import {
  AmountField,
  type Column,
  DataTable,
  FilterForm,
  GamePage,
  PageNav,
  PageSection,
  PlayerLink,
  RichText,
  TextField,
  useListing,
} from '@/ui'
import content from './content.json'
import { NONE } from './labels'

type Resident = Outputs['players']['residents']['residents'][number]
const { can } = useMe()
const listing = useListing('id', () => ({ name: '', playerId: null as number | null, ip: '' }))
// Profil gracza odsyła tu władze po wszystkie postacie z tego samego adresu.
const { ip } = useRoute().query
if (typeof ip === 'string') {
  listing.filters.ip = ip
  listing.apply()
}
const residents = useGameQuery(
  (api) => api.players.residents,
  () => listing.input,
  { keepPrevious: true },
)
const columns = computed<Column<Resident>[]>(() => [
  { key: 'id', label: 'ID', numeric: true, sortable: true },
  { key: 'name', label: 'Imię', sortable: true },
  { key: 'race', label: 'Rasa', value: (row) => (row.race ? RACE_LABELS[row.race] : NONE), sortable: true },
  { key: 'level', label: 'Poziom', numeric: true, sortable: true },
  ...(can('viewIP') ? [{ key: 'ip', label: 'IP', sortable: true }] : []),
])
</script>

<template>
  <GamePage v-slot="{ data }" title="Spis mieszkańców" :query="residents">
    <RichText :source="content.residents" />
    <PageSection title="Opcje wyszukiwania graczy">
      <FilterForm :listing="listing">
        <TextField
          v-model="listing.filters.name"
          label="Imię"
          hint="Jeżeli nie znasz dokładnego, użyj * zamiast liter"
          autocomplete="off"
        />
        <AmountField v-model="listing.filters.playerId" label="ID" hint="Numer gracza" />
        <TextField
          v-if="can('viewIP')"
          v-model="listing.filters.ip"
          label="IP"
          hint="Można użyć *, np. 120.0.0.*"
          autocomplete="off"
        />
      </FilterForm>
    </PageSection>
    <DataTable
      v-model:sort="listing.sort"
      remote
      label="Mieszkańcy"
      :columns="columns"
      :rows="data.residents"
      :row-key="(row) => row.id"
      empty="Brak wyników. Zmień kryteria wyszukiwania i spróbuj ponownie."
    >
      <template #name="{ row }"><PlayerLink :player="row" /></template>
    </DataTable>
    <PageNav v-model="listing.page" :pages="data.pages" />
  </GamePage>
</template>
