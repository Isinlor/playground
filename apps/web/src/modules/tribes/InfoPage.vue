<script setup lang="ts">
import { CLASS_LABELS, RACE_LABELS } from '@orodlin/shared'
import { useGameQuery } from '@/lib/query'
import { DataTable, PageSection, PlayerLink, StatList } from '@/ui'
import TribePage from './TribePage.vue'

const info = useGameQuery((api) => api.tribes.info)
</script>

<template>
  <TribePage v-slot="{ data }" title="Informacje o klanie" :query="info">
    <StatList
      label="Informacje o klanie"
      :items="[
        { label: 'Nazwa klanu', value: data.name },
        { label: 'Tag klanowy', value: data.tag },
        { key: 'owner', label: 'Przywódca', value: data.owner.name },
        { label: 'Liczba członków', value: data.members.length },
      ]"
    >
      <template #owner><PlayerLink :player="data.owner" /></template>
    </StatList>
    <PageSection title="Członkowie">
      <DataTable
        label="Członkowie"
        :columns="[
          { key: 'name', label: 'Imię', value: (row) => row.player.name, sortable: true },
          { key: 'race', label: 'Rasa', value: (row) => (row.race ? RACE_LABELS[row.race] : ''), sortable: true },
          { key: 'class', label: 'Klasa', value: (row) => (row.class ? CLASS_LABELS[row.class] : ''), sortable: true },
          { key: 'level', label: 'Poziom', numeric: true, sortable: true },
          { key: 'rank', label: 'Ranga', value: (row) => row.rank ?? '', sortable: true },
        ]"
        :rows="data.members"
        :row-key="(row) => row.id"
      >
        <template #name="{ row }"><PlayerLink :player="row.player" /></template>
      </DataTable>
    </PageSection>
  </TribePage>
</template>
