<script setup lang="ts">
import { type ItemStats, itemBonuses } from '@orodlin/shared'

defineProps<{ item: ItemStats & { name: string; amount?: number } }>()
</script>

<template>
  <span>
    <strong>{{ item.name }}</strong>
    <span class="muted"> ({{ itemBonuses(item).join(', ') }})</span>
    <template v-if="item.amount !== undefined && item.amount > 1"> × {{ item.amount }}</template>
  </span>
</template>
