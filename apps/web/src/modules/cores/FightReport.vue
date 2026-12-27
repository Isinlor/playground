<script setup lang="ts">
import { formatDecimal, formatNumber } from '@orodlin/shared'
import { computed } from 'vue'
import type { Outputs } from '@/lib/trpc'
import { PageSection } from '@/ui'

const props = defineProps<{ report: Outputs['cores']['fight']['report'] }>()
const sides = computed(() => ({ attacker: props.report.attacker, defender: props.report.defender }))
const other = { attacker: 'defender', defender: 'attacker' } as const
</script>

<template>
  <PageSection title="Przebieg walki">
    <p>
      <strong>{{ report.attacker.label }}</strong> ({{ report.attacker.owner }}) przeciwko
      <strong>{{ report.defender.label }}</strong> ({{ report.defender.owner }})
    </p>
    <ol class="blows">
      <li v-for="(blow, index) in report.blows" :key="index">
        <strong>{{ sides[blow.by].label }}</strong> ({{ sides[blow.by].owner }}) atakuje i zadaje
        <strong>{{ formatNumber(blow.damage) }}</strong> obrażeń. {{ sides[other[blow.by]].label }}: zostało
        {{ formatDecimal(blow.left) }} punktów życia.
      </li>
    </ol>
  </PageSection>
</template>

<style scoped>
.blows {
  overflow-y: auto;
  max-height: 24rem;
}
</style>
