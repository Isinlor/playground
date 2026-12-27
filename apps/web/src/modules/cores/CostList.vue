<script setup lang="ts">
import { formatDecimal, RESOURCES } from '@orodlin/shared'
import { ResourceAmount } from '@/ui'
import type { Cost } from './labels'

/** Koszt: energia, złoto i minerały. `times` mnoży go przez liczbę powtórzeń. */
const props = defineProps<{ cost: Cost; times?: number }>()
const total = (amount: number) => amount * (props.times ?? 1)
</script>

<template>
  <span class="cost">
    <span v-if="cost.energy"><img class="icon" src="/images/icons/energy.png" alt="energia" title="energia" /> {{ formatDecimal(total(cost.energy)) }}</span>
    <ResourceAmount v-if="cost.gold" resource="gold" :amount="total(cost.gold)" />
    <template v-for="resource in RESOURCES" :key="resource">
      <ResourceAmount v-if="cost.minerals[resource]" :resource="resource" :amount="total(cost.minerals[resource]!)" />
    </template>
  </span>
</template>

<style scoped>
.cost {
  display: inline-flex;
  flex-wrap: wrap;
  gap: 0.25rem 0.9rem;
}
</style>
