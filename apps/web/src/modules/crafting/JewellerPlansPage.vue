<script setup lang="ts">
import { useAction, useGameQuery } from '@/lib/query'
import { GamePage, RichText } from '@/ui'
import CraftTabs from './CraftTabs.vue'
import content from './content.json'
import PlanShop from './PlanShop.vue'

const plans = useGameQuery((api) => api.crafting.jeweller.plans)
const buy = useAction((api) => api.crafting.jeweller.buyPlan)
</script>

<template>
  <GamePage v-slot="{ data }" title="Plany pierścieni" :query="plans">
    <CraftTabs workshop="jeweller" />
    <RichText :source="content.jeweller.plans" />
    <PlanShop label="Plany pierścieni" :plans="data" :action="buy" />
  </GamePage>
</template>
