<script setup lang="ts">
import { useGameQuery } from '@/lib/query'
import { DataTable, GamePage, PlayerLink } from '@/ui'
import content from './content.json'
import HouseTabs from './HouseTabs.vue'

const list = useGameQuery((api) => api.houses.list)
</script>

<template>
  <GamePage v-slot="{ data }" title="Lista domów" :query="list">
    <HouseTabs />
    <p>{{ content.list }}</p>
    <DataTable
      label="Domy"
      :columns="[
        { key: 'id', label: 'Numer', numeric: true, sortable: true },
        { key: 'owner', label: 'Właściciel', value: (house) => house.owner.name, sortable: true },
        { key: 'lodger', label: 'Współlokator', value: (house) => house.lodger?.name ?? '', sortable: true },
        { key: 'name', label: 'Nazwa domu', sortable: true },
        { key: 'rooms', label: 'Rozmiar', numeric: true, sortable: true },
        { key: 'type', label: 'Typ', sortable: true },
      ]"
      :rows="data"
      :row-key="(house) => house.id"
      empty="Nikt jeszcze nie wybudował tu domu."
    >
      <template #owner="{ row }"><PlayerLink :player="row.owner" /></template>
      <template #lodger="{ row }">
        <PlayerLink v-if="row.lodger" :player="row.lodger" />
        <span v-else class="muted">Brak</span>
      </template>
    </DataTable>
  </GamePage>
</template>
