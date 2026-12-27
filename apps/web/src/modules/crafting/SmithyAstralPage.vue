<script setup lang="ts">
import { useAction, useGameQuery } from '@/lib/query'
import { GamePage } from '@/ui'
import AstralWorkshop from './AstralWorkshop.vue'
import CraftTabs from './CraftTabs.vue'

const astral = useGameQuery((api) => api.crafting.smithy.astral)
const craft = useAction((api) => api.crafting.smithy.craftAstral)
</script>

<template>
  <GamePage v-slot="{ data }" title="Astralne konstrukcje" :query="astral">
    <CraftTabs workshop="smithy" />
    <AstralWorkshop :data="data" :action="craft" what="astralne konstrukcje" />
  </GamePage>
</template>
