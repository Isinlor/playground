<script setup lang="ts">
import type { GameAction } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import { ActionButton } from '@/ui'
import CostList from './CostList.vue'

/** Wytwarzanie astralnych komponentów; tak samo działa w kuźni, tartaku, u jubilera i alchemika. */
defineProps<{
  data: Outputs['crafting']['smithy']['astral']
  action: GameAction<{ tier: number }>
  /** Co powstaje, np. „konstrukcje”. */
  what: string
}>()
</script>

<template>
  <p>
    Tutaj możesz wykonywać {{ what }} z kompletnych planów. Potrzebujesz też surowców i energii. Nieudana
    próba niszczy część surowców, a przy odrobinie pecha także plan.
  </p>
  <p v-if="!data.plans.length" class="empty">
    Nie posiadasz żadnych kompletnych planów przedmiotów, jakie mógłbyś tu wykonywać!
  </p>
  <ul v-else class="cards">
    <li v-for="plan in data.plans" :key="plan.tier" class="card">
      <h2>{{ plan.name }}</h2>
      <p>Planów: {{ plan.amount }}. Szansa: {{ plan.chance }}%. Energia: {{ plan.energy }}.</p>
      <p><CostList :costs="plan.costs" :stock="data.resources" /></p>
      <ActionButton :action="action" :input="{ tier: plan.tier }">Wykonaj</ActionButton>
    </li>
  </ul>
</template>
