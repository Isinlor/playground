<script setup lang="ts">
import { useAction, useGameQuery } from '@/lib/query'
import { GamePage, RichText } from '@/ui'
import CraftTabs from './CraftTabs.vue'
import content from './content.json'
import PlanShop from './PlanShop.vue'

const plans = useGameQuery((api) => api.crafting.sawmill.plans)
const buy = useAction((api) => api.crafting.sawmill.buyPlan)
</script>

<template>
  <GamePage v-slot="{ data }" title="Plany stolarskie" :query="plans">
    <CraftTabs workshop="sawmill" />
    <RichText :source="content.sawmill.plans" />
    <PlanShop label="Plany stolarskie" :plans="data" :action="buy" />
  </GamePage>
</template>
