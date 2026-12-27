<script setup lang="ts">
import { useAction, useGameQuery } from '@/lib/query'
import { GamePage, RichText } from '@/ui'
import CraftTabs from './CraftTabs.vue'
import content from './content.json'
import PlanShop from './PlanShop.vue'

const plans = useGameQuery((api) => api.crafting.alchemy.recipes)
const buy = useAction((api) => api.crafting.alchemy.buyRecipe)
</script>

<template>
  <GamePage v-slot="{ data }" title="Przepisy alchemiczne" :query="plans">
    <CraftTabs workshop="alchemy" />
    <RichText :source="content.alchemy.plans" />
    <PlanShop label="Przepisy alchemiczne" :plans="data" :action="buy" />
  </GamePage>
</template>
