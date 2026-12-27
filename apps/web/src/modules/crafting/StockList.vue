<script setup lang="ts">
import { formatDecimal, formatNumber, RESOURCE_LABELS, type Resource } from '@orodlin/shared'
import { StatList } from '@/ui'

/** Zapasy, z których korzysta warsztat, i energia gracza. */
const props = defineProps<{ stock: Partial<Record<Resource, number>>; energy: number }>()
const items = () => [
  ...(Object.entries(props.stock) as [Resource, number][]).map(([resource, amount]) => ({
    label: RESOURCE_LABELS[resource],
    value: formatNumber(amount),
  })),
  { label: 'Energia', value: formatDecimal(props.energy) },
]
</script>

<template><StatList class="stock" label="Twoje zapasy" :items="items()" /></template>

<style scoped>
.stock {
  align-self: start;
}
</style>
