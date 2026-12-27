<script setup lang="ts">
import { RESOURCE_LABELS, type Resource } from '@orodlin/shared'
import { ResourceAmount } from '@/ui'

/** Surowce potrzebne do pracy; brakujące są wyróżnione, jeśli podano zapasy gracza. */
const props = defineProps<{
  costs: Partial<Record<Resource, number>>
  stock?: Partial<Record<Resource, number>>
}>()
const entries = () =>
  (Object.entries(props.costs) as [Resource, number][])
    .filter(([, amount]) => amount > 0)
    .map(([resource, amount]) => ({
      resource,
      amount,
      missing: props.stock !== undefined && (props.stock[resource] ?? 0) < amount,
    }))
</script>

<template>
  <span class="costs">
    <span
      v-for="{ resource, amount, missing } in entries()"
      :key="resource"
      :class="{ missing }"
      :title="missing ? 'Brakuje Ci tego surowca' : undefined"
    >
      {{ RESOURCE_LABELS[resource].toLowerCase() }}:
      <ResourceAmount :resource="resource" :amount="amount" />
    </span>
  </span>
</template>

<style scoped>
.costs {
  display: inline-flex;
  flex-wrap: wrap;
  gap: 0.15rem 0.75rem;

  > * {
    white-space: nowrap;
  }
}
.missing {
  color: var(--bad);
}
</style>
