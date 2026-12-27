<script setup lang="ts">
import { formatDecimal, formatNumber } from '@orodlin/shared'
import { computed } from 'vue'
import type { Outputs } from '@/lib/trpc'
import { StatList } from '@/ui'

const props = defineProps<{ temple: Outputs['temple']['overview'] }>()
const items = computed(() => {
  const { faith, energy, blessing } = props.temple
  return [
    { label: 'Punkty Wiary', value: formatNumber(faith) },
    { label: 'Energia', value: formatDecimal(energy) },
    { label: 'Błogosławieństwo', value: blessing ? `do ${blessing.to}: +${blessing.value}` : 'brak' },
  ]
})
</script>

<template>
  <StatList label="Twoja wiara" :items="items" />
</template>
