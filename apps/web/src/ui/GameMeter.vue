<script setup lang="ts">
import { formatNumber } from '@orodlin/shared'
import { computed } from 'vue'

const props = defineProps<{
  label: string
  value: number
  max: number
  tone?: 'hp' | 'mana' | 'energy' | 'exp'
}>()
const percent = computed(() =>
  props.max > 0 ? Math.min(100, Math.max(0, (props.value / props.max) * 100)) : 0,
)
</script>

<template>
  <div class="meter" role="meter" :aria-label="label" :aria-valuenow="value" aria-valuemin="0" :aria-valuemax="max" :style="{ '--meter': `var(--${tone ?? 'exp'})` }">
    <div class="fill" :style="{ width: `${percent}%` }" />
    <span class="value">{{ formatNumber(value) }} / {{ formatNumber(max) }}</span>
  </div>
</template>
