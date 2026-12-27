<script setup lang="ts">
import { RouterLink } from 'vue-router'
import { useGameQuery } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import { type Column, DataTable, GamePage, PageSection } from '@/ui'
import CoreTabs from './CoreTabs.vue'
import { type Arena, talentsLabel } from './labels'

type Species = Outputs['cores']['species'][number]
const species = useGameQuery((api) => api.cores.species)
const KINDS: { arena: Arena; title: string }[] = [
  { arena: 'normal', title: 'Zwykłe chowańce' },
  { arena: 'magic', title: 'Magiczne chowańce' },
]
const columns: Column<Species>[] = [
  { key: 'name', label: 'Gatunek', sortable: true },
  { key: 'talents', label: 'Atuty', value: (one) => talentsLabel(one.talents), sortable: true },
]
</script>

<template>
  <GamePage v-slot="{ data }" title="Gatunki chowańców" :query="species">
    <CoreTabs />
    <div class="columns">
      <PageSection v-for="kind in KINDS" :key="kind.arena" :title="kind.title">
        <DataTable :label="kind.title" :columns="columns" :rows="data.filter((one) => one.arena === kind.arena)" :row-key="(one) => one.id">
          <template #name="{ row }"><RouterLink :to="`/chowance/gatunki/${row.id}`">{{ row.name }}</RouterLink></template>
        </DataTable>
      </PageSection>
    </div>
  </GamePage>
</template>
