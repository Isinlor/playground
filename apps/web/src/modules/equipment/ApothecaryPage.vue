<script setup lang="ts">
import { formatNumber } from '@orodlin/shared'
import { ref } from 'vue'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionButton, AmountField, DataTable, GamePage, RichText } from '@/ui'
import content from './content.json'

const shop = useGameQuery((api) => api.equipment.apothecary)
const buy = useAction((api) => api.equipment.buyPotion)
const amount = ref<number | null>(1)
</script>

<template>
  <GamePage v-slot="{ data }" title="Apteka" :query="shop">
    <RichText :source="content.shops.apothecary[data.town]" />
    <div class="form inline"><AmountField v-model="amount" label="Ile sztuk" /></div>
    <DataTable
      label="Mikstury na sprzedaż"
      :columns="[
        { key: 'name', label: 'Nazwa' },
        { key: 'effect', label: 'Działanie' },
        { key: 'power', label: 'Moc', numeric: true, sortable: true },
        { key: 'price', label: 'Cena', numeric: true, sortable: true },
        { key: 'stock', label: 'Sztuk', numeric: true, sortable: true },
        { key: 'actions', label: '' },
      ]"
      :rows="data.potions"
      :row-key="(potion) => potion.id"
    >
      <template #price="{ row }">{{ formatNumber(row.price) }}</template>
      <template #stock="{ row }">{{ formatNumber(row.stock) }}</template>
      <template #actions="{ row }">
        <ActionButton variant="small" :action="buy" :input="{ id: row.id, amount: amount ?? 0 }">Kup</ActionButton>
      </template>
    </DataTable>
  </GamePage>
</template>
