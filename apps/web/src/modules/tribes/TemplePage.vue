<script setup lang="ts">
import { useAction, useGameQuery } from '@/lib/query'
import { ActionButton, GameMeter } from '@/ui'
import TribePage from './TribePage.vue'

const temple = useGameQuery((api) => api.tribes.temple.overview)
const pray = useAction((api) => api.tribes.temple.pray)
</script>

<template>
  <TribePage v-slot="{ data }" title="Świątynia klanowa" :query="temple">
    <p>To jest świątynia. Raz dziennie możesz przywrócić połowę swoich punktów many.</p>
    <GameMeter label="Punkty many" :value="data.mana" :max="data.maxMana" />
    <p v-if="data.mana >= data.maxMana">Masz już maksymalną ilość punktów many!</p>
    <p v-else-if="!data.available">Punkty many możesz przywracać tylko raz dziennie!</p>
    <div v-else class="actions">
      <ActionButton :action="pray" :input="undefined">Przywróć punkty many</ActionButton>
    </div>
  </TribePage>
</template>
