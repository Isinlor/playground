<script setup lang="ts">
import { formatNumber } from '@orodlin/shared'
import { GameMeter } from '@/ui'

/** Pasek albo same liczby, zależnie od opcji konta gracza. */
defineProps<{
  bars: boolean
  label: string
  value: number
  max: number
  tone: 'hp' | 'mana' | 'exp'
}>()
</script>

<template>
  <GameMeter v-if="bars" :label="label" :value="value" :max="max" :tone="tone" />
  <strong v-else :aria-label="label" role="meter" :aria-valuenow="value" aria-valuemin="0" :aria-valuemax="max">
    {{ formatNumber(value) }} / {{ formatNumber(max) }}
  </strong>
</template>
