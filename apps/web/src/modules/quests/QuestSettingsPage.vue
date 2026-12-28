<script setup lang="ts">
import { formatNumber } from '@orodlin/shared'
import { ref } from 'vue'
import { useGameQuery } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import { ActionButton, DataTable, GamePage } from '@/ui'
import QuestSettingsForm from './QuestSettingsForm.vue'

type Row = Outputs['quests']['settings']['quests'][number]
const settings = useGameQuery((api) => api.quests.settings)
const edited = ref<string | null>(null)
const edit = (row: Row) => {
  edited.value = row.id
}
</script>

<template>
  <GamePage v-slot="{ data }" title="Panel zadań" :query="settings">
    <p>
      Zadanie spotyka gracza tylko raz, w wybranym miejscu i z podaną szansą przy każdych odwiedzinach. Zadania
      z zaproszeniem gracz zaczyna sam, więc szansa ich nie dotyczy. Większość to opowieści o minionych
      wydarzeniach: włącz je, gdy znów będą potrzebne.
    </p>
    <template v-for="quest in data.quests" :key="quest.id">
      <QuestSettingsForm v-if="quest.id === edited" :quest="quest" :places="data.places" @close="edited = null" />
    </template>
    <DataTable
      label="Zadania"
      :columns="[
        { key: 'title', label: 'Zadanie', sortable: true },
        { key: 'enabled', label: 'Stan', sortable: true, value: (row) => (row.enabled ? 'włączone' : 'wyłączone') },
        { key: 'place', label: 'Miejsce', sortable: true, value: (row) => data.places.find(({ value }) => value === row.place)?.label ?? null },
        { key: 'chance', label: 'Szansa', numeric: true, value: (row) => (row.voluntary ? 'zaproszenie' : `${row.chance}%`) },
        { key: 'day', label: 'Dzień', value: (row) => row.day ?? 'każdy' },
        { key: 'players', label: 'Ukończyło', numeric: true, sortable: true },
        { key: 'edit', label: 'Zmiana' },
      ]"
      :rows="data.quests"
      :row-key="(row) => row.id"
    >
      <template #players="{ row }">{{ formatNumber(row.players) }}</template>
      <template #edit="{ row }">
        <button type="button" class="btn quiet small" :aria-label="`Zmień: ${row.title}`" @click="edit(row)">Zmień</button>
      </template>
    </DataTable>
  </GamePage>
</template>
