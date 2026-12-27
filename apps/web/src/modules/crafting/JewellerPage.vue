<script setup lang="ts">
import { PLACES } from '@orodlin/shared'
import { ref } from 'vue'
import { RouterLink } from 'vue-router'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionForm, AmountField, GamePage, PageSection, RichText } from '@/ui'
import CraftTabs from './CraftTabs.vue'
import content from './content.json'
import StockList from './StockList.vue'

const jeweller = useGameQuery((api) => api.crafting.jeweller.rings)
const make = useAction((api) => api.crafting.jeweller.makeRings, { onSuccess: () => (amount.value = null) })
const amount = ref<number | null>(null)
</script>

<template>
  <GamePage v-slot="{ data }" title="Jubiler" :query="jeweller">
    <CraftTabs workshop="jeweller" />
    <RichText :source="content.jeweller.intro" />
    <PageSection title="Zwykłe pierścienie">
      <RichText :source="content.jeweller.rings" />
      <p v-if="!data.hasPlan" class="empty">
        Nie masz planu zwykłego pierścienia.
        <RouterLink :to="`${PLACES.jeweller.path}/plany`">Możesz go kupić na miejscu</RouterLink>.
      </p>
      <div v-else class="columns">
        <ActionForm :action="make" :input="{ amount }" submit="Wykonuj">
          <AmountField
            v-model="amount"
            name="amount"
            label="Liczba prób"
            :hint="`Gotowych pierścieni w plecaku: ${data.owned}`"
            :max="Math.floor(Math.min(data.energy, data.adamantium))"
          />
        </ActionForm>
        <StockList :stock="{ adamantium: data.adamantium }" :energy="data.energy" />
      </div>
    </PageSection>
  </GamePage>
</template>
