<script setup lang="ts">
import { useGameQuery } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import { type Column, DataTable, GamePage, PageSection, PlayerLink } from '@/ui'
import CoreTabs from './CoreTabs.vue'
import { ARENAS, type Arena } from './labels'

const best = useGameQuery((api) => api.cores.best)
type Champion = Outputs['cores']['best']['normal'][number]
const columns: Column<Champion>[] = [
  { key: 'label', label: 'Chowaniec' },
  { key: 'wins', label: 'Zwycięstw', numeric: true },
  { key: 'owner', label: 'Właściciel', value: (core) => core.owner.name },
]
const kinds: Arena[] = ['normal', 'magic']
</script>

<template>
  <GamePage v-slot="{ data }" title="Najlepsze chowańce" :query="best">
    <CoreTabs />
    <div class="columns">
      <PageSection v-for="kind in kinds" :key="kind" :title="ARENAS[kind].label">
        <DataTable :label="ARENAS[kind].label" :columns="columns" :rows="data[kind]" :row-key="(core) => core.id" empty="Nikt tu jeszcze nie walczył.">
          <template #owner="{ row }"><PlayerLink :player="row.owner" /></template>
        </DataTable>
      </PageSection>
    </div>
  </GamePage>
</template>
