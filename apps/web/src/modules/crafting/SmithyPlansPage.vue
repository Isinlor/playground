<script setup lang="ts">
import { useAction, useGameQuery } from '@/lib/query'
import { GamePage, PageSection, RichText } from '@/ui'
import CraftTabs from './CraftTabs.vue'
import content from './content.json'
import { SMITH_GROUPS } from './groups'
import PlanShop from './PlanShop.vue'

const plans = useGameQuery((api) => api.crafting.smithy.plans)
const buy = useAction((api) => api.crafting.smithy.buyPlan)
</script>

<template>
  <GamePage v-slot="{ data }" title="Plany kowalskie" :query="plans">
    <CraftTabs workshop="smithy" />
    <RichText :source="content.smithy.plans" />
    <PageSection v-for="group in SMITH_GROUPS" :key="group.type" :title="group.label">
      <PlanShop :label="group.label" :plans="data.filter((plan) => plan.type === group.type)" :action="buy" />
    </PageSection>
  </GamePage>
</template>
