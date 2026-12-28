<script setup lang="ts">
import { formatDecimal } from '@orodlin/shared'
import { RouterLink } from 'vue-router'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionButton, GamePage } from '@/ui'

const overview = useGameQuery((api) => api.portal.plane.overview)
const fight = useAction((api) => api.portal.plane.fight)
</script>

<template>
  <GamePage v-slot="{ data }" title="Astralny plan" :query="overview">
    <template v-if="data.plane">
      <p>
        Przekraczasz portal i wchodzisz na <strong>{{ data.plane.name.toLowerCase() }}</strong>. Czujesz lekkie zawroty
        głowy spowodowane magiczną podróżą. Kiedy dochodzisz do siebie, twoją uwagę przykuwa szarżujący wprost na ciebie
        <strong>{{ data.plane.monster }}</strong>! Rozpoczyna się walka!
      </p>
      <p class="muted">Ta wyprawa będzie cię kosztować do {{ formatDecimal(data.plane.energy) }} energii.</p>
      <ActionButton :action="fight">Walcz</ActionButton>
    </template>
    <p v-else>Strażnik planu nie spuszcza z ciebie wzroku. <RouterLink to="/walka">Wróć do walki</RouterLink></p>
  </GamePage>
</template>
