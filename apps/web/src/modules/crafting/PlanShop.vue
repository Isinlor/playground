<script setup lang="ts">
import { formatNumber } from '@orodlin/shared'
import type { GameAction } from '@/lib/query'
import { ActionButton, DataTable } from '@/ui'

interface Plan {
  id: number
  name: string
  level: number
  price: number
  owned: boolean
  /** false, gdy klasa postaci nie pozwala na zakup. */
  allowed?: boolean
}
defineProps<{ label: string; plans: readonly Plan[]; action: GameAction<{ planId: number }> }>()
</script>

<template>
  <DataTable
    :label="label"
    :columns="[
      { key: 'name', label: 'Nazwa', sortable: true },
      { key: 'level', label: 'Poziom', numeric: true, sortable: true },
      { key: 'price', label: 'Cena', numeric: true, sortable: true },
      { key: 'buy', label: '' },
    ]"
    :rows="plans"
    :row-key="(plan) => plan.id"
  >
    <template #price="{ row }">{{ formatNumber(row.price) }}</template>
    <template #buy="{ row }">
      <span v-if="row.owned" class="muted">Masz już ten plan</span>
      <span v-else-if="row.allowed === false" class="muted">Tylko dla rzemieślników</span>
      <ActionButton v-else variant="quiet small" :action="action" :input="{ planId: row.id }">Kup</ActionButton>
    </template>
  </DataTable>
</template>
