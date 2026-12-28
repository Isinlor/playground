<script setup lang="ts">
import { formatDateTime } from '@/lib/dates'
import { useGameQuery } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import { type Column, DataTable, PageSection, PlayerLink } from '@/ui'

type Alert = Outputs['admin']['investigation']['signupAlerts'][number]
const alerts = useGameQuery((api) => api.admin.investigation.signupAlerts)
const columns: Column<Alert>[] = [
  { key: 'createdAt', label: 'Data' },
  { key: 'player', label: 'Nowy gracz', value: (row) => row.player.name, sortable: true },
  { key: 'ip', label: 'IP', sortable: true },
  { key: 'similar', label: 'Przypomina' },
]
</script>

<template>
  <PageSection title="Podejrzane rejestracje">
    <DataTable
      v-if="alerts.data.value"
      label="Podejrzane rejestracje"
      :columns="columns"
      :rows="alerts.data.value"
      :row-key="(row) => row.id"
      empty="Żadna rejestracja nie wzbudziła podejrzeń."
    >
      <template #createdAt="{ row }">{{ formatDateTime(row.createdAt) }}</template>
      <template #player="{ row }"><PlayerLink :player="row.player" /></template>
      <template #similar="{ row }">
        <ul class="plain">
          <li v-for="player in row.similar" :key="player.id"><PlayerLink :player="player" /></li>
        </ul>
      </template>
    </DataTable>
  </PageSection>
</template>
