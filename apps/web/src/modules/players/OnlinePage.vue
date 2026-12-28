<script setup lang="ts">
import { formatNumber, plural, RACE_LABELS } from '@orodlin/shared'
import { ref } from 'vue'
import { useGameQuery } from '@/lib/query'
import { DataTable, GamePage, PageNav, PlayerLink, RichText } from '@/ui'
import { useDescriptions } from './descriptions'
import { NONE, placeLabel } from './labels'

const page = ref(1)
const all = ref(false)
const described = useDescriptions()
const online = useGameQuery(
  (api) => api.players.online,
  () => ({ page: page.value, all: all.value }),
  { keepPrevious: true, refetchInterval: 60_000 },
)
</script>

<template>
  <GamePage v-slot="{ data }" title="Przemierzający krainę" :query="online">
    <p>
      Krainę {{ plural(data.total, 'przemierza', 'przemierzają', 'przemierza') }} teraz
      <strong>{{ formatNumber(data.total) }}</strong>
      {{ plural(data.total, 'mieszkaniec', 'mieszkańców', 'mieszkańców') }}.
    </p>
    <div class="actions">
      <button type="button" class="btn quiet small" @click="all = !all">
        {{ all ? 'Dziel na strony' : 'Pokaż wszystkich' }}
      </button>
      <button type="button" class="btn quiet small" @click="described = !described">
        {{ described ? 'Ukryj opisy' : 'Pokaż opisy' }}
      </button>
    </div>
    <DataTable
      label="Przemierzający krainę"
      :columns="[
        { key: 'name', label: 'Imię', sortable: true },
        { key: 'role', label: 'Ranga', value: (row) => row.role ?? NONE, sortable: true },
        { key: 'race', label: 'Rasa', value: (row) => (row.race ? RACE_LABELS[row.race] : NONE), sortable: true },
        { key: 'alive', label: 'Status', value: (row) => (row.alive ? 'Żywy' : 'Martwy'), sortable: true },
        { key: 'place', label: 'Ostatnio widziany', value: (row) => placeLabel(row.place), sortable: true },
        { key: 'reputation', label: 'Reputacja', numeric: true, sortable: true },
      ]"
      :rows="data.players"
      :row-key="(row) => row.id"
    >
      <template #name="{ row }">
        <img v-if="row.icon" class="icon" :src="row.icon" alt="" /> <PlayerLink :player="row" />
        <RichText v-if="described && row.description" class="muted" :source="row.description" />
      </template>
    </DataTable>
    <PageNav v-model="page" :pages="data.pages" />
  </GamePage>
</template>
