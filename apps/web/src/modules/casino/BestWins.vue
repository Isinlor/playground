<script setup lang="ts">
import { formatNumber } from '@orodlin/shared'
import type { Outputs } from '@/lib/trpc'
import { type Column, DataTable, PageSection, PlayerLink } from '@/ui'

/** Lista najwyższych wygranych w jednej z gier. */
defineProps<{ wins: Win[] }>()
type Win = Outputs['casino']['slots']['overview']['best'][number]
const columns: Column<Win>[] = [
  { key: 'player', label: 'Gracz', value: (win) => win.player.name },
  { key: 'gold', label: 'Wygrana', numeric: true },
]
</script>

<template>
  <PageSection title="Najwyższe wygrane">
    <DataTable label="Najwyższe wygrane" :columns="columns" :rows="wins" :row-key="(win) => win.id" empty="Nikt jeszcze nic nie wygrał.">
      <template #player="{ row }"><PlayerLink :player="row.player" /></template>
      <template #gold="{ row }">{{ formatNumber(row.gold) }}</template>
    </DataTable>
  </PageSection>
</template>
