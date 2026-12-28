<script setup lang="ts">
import { formatNumber } from '@orodlin/shared'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionButton, DataTable, GamePage } from '@/ui'
import content from './content.json'

const shop = useGameQuery((api) => api.equipment.rings)
const buy = useAction((api) => api.equipment.buyRing)
</script>

<template>
  <GamePage v-slot="{ data }" title="Jubiler" :query="shop">
    <p>{{ content.shops.rings }}</p>
    <DataTable
      label="Pierścienie na sprzedaż"
      :columns="[
        { key: 'name', label: 'Nazwa' },
        { key: 'bonus', label: 'Premia', numeric: true, value: () => `+${data.power}` },
        { key: 'price', label: 'Cena', numeric: true, value: () => formatNumber(data.price) },
        { key: 'amount', label: 'Sztuk', numeric: true, sortable: true },
        { key: 'actions', label: '' },
      ]"
      :rows="data.rings"
      :row-key="(ring) => ring.name"
    >
      <template #actions="{ row }">
        <ActionButton variant="small" :action="buy" :input="{ name: row.name }">Kup</ActionButton>
      </template>
    </DataTable>
  </GamePage>
</template>
