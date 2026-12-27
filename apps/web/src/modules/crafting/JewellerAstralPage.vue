<script setup lang="ts">
import { useAction, useGameQuery } from '@/lib/query'
import { GamePage } from '@/ui'
import AstralWorkshop from './AstralWorkshop.vue'
import CraftTabs from './CraftTabs.vue'

const astral = useGameQuery((api) => api.crafting.jeweller.astral)
const craft = useAction((api) => api.crafting.jeweller.craftAstral)
</script>

<template>
  <GamePage v-slot="{ data }" title="Astralna biżuteria" :query="astral">
    <CraftTabs workshop="jeweller" />
    <AstralWorkshop :data="data" :action="craft" what="astralną biżuterię" />
  </GamePage>
</template>
