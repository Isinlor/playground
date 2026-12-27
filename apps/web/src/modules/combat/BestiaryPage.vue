<script setup lang="ts">
import { formatNumber } from '@orodlin/shared'
import { RouterLink } from 'vue-router'
import { useGameQuery } from '@/lib/query'
import { DataTable, GamePage } from '@/ui'

const beasts = useGameQuery((api) => api.combat.bestiary.list)
</script>

<template>
  <GamePage v-slot="{ data }" title="Bestiariusz" :query="beasts">
    <p>Oto lista bestii, na które można trafić w Królestwie.</p>
    <DataTable
      label="Bestie"
      :columns="[
        { key: 'name', label: 'Nazwa', sortable: true },
        { key: 'level', label: 'Poziom', numeric: true, sortable: true },
        { key: 'hp', label: 'Punkty życia', numeric: true, sortable: true },
      ]"
      :rows="data"
      :row-key="(row) => row.id"
    >
      <template #name="{ row }"><RouterLink :to="`/bestiariusz/${row.id}`">{{ row.name }}</RouterLink></template>
      <template #hp="{ row }">{{ formatNumber(row.hp) }}</template>
    </DataTable>
  </GamePage>
</template>
