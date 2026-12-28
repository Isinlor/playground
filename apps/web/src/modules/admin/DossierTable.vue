<script setup lang="ts">
import { formatNumber } from '@orodlin/shared'
import { formatDateTime } from '@/lib/dates'
import type { Outputs } from '@/lib/trpc'
import { type Column, DataTable, PlayerLink } from '@/ui'

/** Dane, po których można rozpoznać kilka kont jednej osoby. */
type Dossier = Outputs['admin']['investigation']['compare'][number]
defineProps<{ label: string; accounts: readonly Dossier[] }>()
const columns: Column<Dossier>[] = [
  { key: 'id', label: 'ID', value: (row) => row.player.id, numeric: true, sortable: true },
  { key: 'player', label: 'Imię', value: (row) => row.player.name, sortable: true },
  { key: 'email', label: 'E-mail', sortable: true },
  { key: 'ip', label: 'IP', sortable: true },
  { key: 'gold', label: 'Złoto', numeric: true, sortable: true },
  { key: 'age', label: 'Wiek', numeric: true, sortable: true },
  { key: 'logins', label: 'Logowania', numeric: true, sortable: true },
  { key: 'visits', label: 'Wizyty w profilu', numeric: true, sortable: true },
  { key: 'lastSeenAt', label: 'Ostatnio w grze' },
]
</script>

<template>
  <DataTable :label="label" :columns="columns" :rows="accounts" :row-key="(row) => row.player.id" empty="Nie ma takich graczy.">
    <template #player="{ row }"><PlayerLink :player="row.player" /></template>
    <template #gold="{ row }">{{ formatNumber(row.gold) }}</template>
    <template #lastSeenAt="{ row }">{{ row.lastSeenAt ? formatDateTime(row.lastSeenAt) : '-' }}</template>
  </DataTable>
</template>
