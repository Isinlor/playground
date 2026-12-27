<script setup lang="ts">
import { useAction, useGameQuery } from '@/lib/query'
import { GamePage } from '@/ui'
import AstralWorkshop from './AstralWorkshop.vue'
import CraftTabs from './CraftTabs.vue'

const astral = useGameQuery((api) => api.crafting.alchemy.astral)
const craft = useAction((api) => api.crafting.alchemy.craftAstral)
</script>

<template>
  <GamePage v-slot="{ data }" title="Astralne mikstury" :query="astral">
    <CraftTabs workshop="alchemy" />
    <AstralWorkshop :data="data" :action="craft" what="astralne mikstury" />
  </GamePage>
</template>
