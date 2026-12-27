<script setup lang="ts">
import { formatNumber, HOUSE_COSTS } from '@orodlin/shared'
import { ref } from 'vue'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionButton, ActionForm, AmountField, GamePage } from '@/ui'
import content from './content.json'
import { describeCost } from './cost'
import HouseTabs from './HouseTabs.vue'

const house = useGameQuery((api) => api.houses.workshop)
const buyPlot = useAction((api) => api.houses.buyPlot)
const buyLand = useAction((api) => api.houses.buyLand)
const lands = ref<number | null>(1)
</script>

<template>
  <GamePage v-slot="{ data }" title="Ziemia pod dom" :query="house">
    <HouseTabs />
    <p>{{ content.land }}</p>
    <template v-if="data">
      <p>
        Twoja działka zajmuje <strong>{{ formatNumber(data.lands) }}</strong> obszarów ziemi, z czego dom zajmuje
        <strong>{{ formatNumber(data.rooms) }}</strong>.
      </p>
      <ActionForm :action="buyLand" :input="{ amount: lands }" submit="Kup ziemię" @done="lands = 1">
        <AmountField
          v-model="lands"
          name="amount"
          label="Ile obszarów ziemi"
          :hint="`Koszt: ${describeCost(HOUSE_COSTS.land(data.lands, lands ?? 0))}`"
        />
      </ActionForm>
    </template>
    <ActionButton v-else :action="buyPlot" :input="undefined">
      Kup ziemię za {{ describeCost(HOUSE_COSTS.plot) }}
    </ActionButton>
  </GamePage>
</template>
