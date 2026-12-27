<script setup lang="ts">
import { ref } from 'vue'
import { RouterLink } from 'vue-router'
import { useGameQuery } from '@/lib/query'
import { DataTable, GamePage, PageNav, PlayerLink, StatList } from '@/ui'

const props = defineProps<{ id?: number }>()
const page = ref(1)
const logs = useGameQuery(
  (api) => api.combat.fightLogs.list,
  () => ({ playerId: props.id ?? null, page: page.value }),
)
const RESULTS = {
  attacker: 'i wygrał(a).',
  defender: 'lecz przegrał(a).',
  none: 'a walka nie została rozstrzygnięta.',
} as const
const formatTime = (date: string) =>
  new Date(date).toLocaleString('pl-PL', {
    dateStyle: 'short',
    timeStyle: 'short',
    timeZone: 'Europe/Warsaw',
  })
</script>

<template>
  <GamePage v-slot="{ data }" title="Historia walk" :query="logs">
    <p>Oto historia wyników wszystkich walk, jakie stoczył(a) w trakcie obecnej ery <PlayerLink :player="data.player" />.</p>
    <StatList
      label="Bilans walk"
      :items="[
        { label: 'Wygrane', value: data.wins },
        { label: 'Przegrane', value: data.losses },
        { label: 'Nierozstrzygnięte', value: data.draws },
      ]"
    />
    <DataTable
      label="Walki"
      :columns="[
        { key: 'opponent', label: 'Przeciwnik', value: (row) => row.opponent.name, sortable: true },
        { key: 'createdAt', label: 'Czas pojedynku', sortable: true },
        { key: 'result', label: 'Wynik potyczki' },
      ]"
      :rows="data.fights"
      :row-key="(row) => row.id"
      empty="Nie ma tu jeszcze żadnej walki."
    >
      <template #opponent="{ row }"><PlayerLink :player="row.opponent" /></template>
      <template #createdAt="{ row }">{{ formatTime(row.createdAt) }}</template>
      <template #result="{ row }">
        {{ row.attacker.name }} zaatakował(a) {{ row.defender.name }} {{ RESULTS[row.winner] }}
        <RouterLink v-if="row.hasReport" :to="`/historia-walk/raport/${row.id}`">Przebieg walki</RouterLink>
      </template>
    </DataTable>
    <PageNav v-model="page" :pages="data.pages" />
  </GamePage>
</template>
