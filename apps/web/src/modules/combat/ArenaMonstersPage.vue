<script setup lang="ts">
import { formatDecimal, formatNumber } from '@orodlin/shared'
import { RouterLink } from 'vue-router'
import { useGameQuery } from '@/lib/query'
import { DataTable, GamePage } from '@/ui'

const monsters = useGameQuery((api) => api.combat.arena.monsters)
</script>

<template>
  <GamePage v-slot="{ data }" title="Potwory na arenie" :query="monsters">
    <p>
      Są tutaj potwory, z którymi możesz walczyć. Ale uważaj… nie chcesz przecież atakować kogoś znacznie silniejszego od
      siebie, prawda?
    </p>
    <DataTable
      label="Potwory"
      :columns="[
        { key: 'name', label: 'Nazwa', sortable: true },
        { key: 'level', label: 'Poziom', numeric: true, sortable: true },
        { key: 'hp', label: 'Zdrowie', numeric: true, sortable: true },
        { key: 'energy', label: 'Energia', numeric: true },
        { key: 'fight', label: '' },
      ]"
      :rows="data"
      :row-key="(row) => row.id"
    >
      <template #hp="{ row }">{{ formatNumber(row.hp) }}</template>
      <template #energy="{ row }">{{ formatDecimal(row.energy) }}</template>
      <template #fight="{ row }"><RouterLink :to="`/arena/potwory/${row.id}`">Walka</RouterLink></template>
    </DataTable>
    <p><RouterLink to="/arena">Wróć na arenę</RouterLink></p>
  </GamePage>
</template>
