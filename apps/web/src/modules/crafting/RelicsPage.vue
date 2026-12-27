<script setup lang="ts">
import { formatDecimal } from '@orodlin/shared'
import { computed, ref } from 'vue'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionForm, AmountField, GamePage, PageSection, RichText, SelectField } from '@/ui'
import CostList from './CostList.vue'
import CraftTabs from './CraftTabs.vue'
import content from './content.json'
import StockList from './StockList.vue'
import UnfinishedWork from './UnfinishedWork.vue'

const relics = useGameQuery((api) => api.crafting.jeweller.relics)
const make = useAction((api) => api.crafting.jeweller.makeRelics, { onSuccess: () => (energy.value = null) })
const resume = useAction((api) => api.crafting.jeweller.resume)
const itemId = ref<number | null>(null)
const energy = ref<number | null>(null)
const ring = computed(() => relics.data.value?.rings.find((r) => r.id === itemId.value))
</script>

<template>
  <GamePage v-slot="{ data }" title="Relikty" :query="relics">
    <CraftTabs workshop="jeweller" />
    <RichText :source="content.jeweller.relics" />
    <p v-if="!data.artisan" class="empty">Tylko rzemieślnik może wykonywać takie pierścienie!</p>
    <UnfinishedWork v-else-if="data.work" :work="data.work" :energy="data.energy" :action="resume" />
    <p v-else-if="!data.rings.length" class="empty">
      Nie masz w plecaku pierścieni, do których znasz plan i które da się przekuć.
    </p>
    <PageSection v-else title="Przekuwanie pierścieni">
      <div class="columns">
        <ActionForm :action="make" :input="{ itemId, energy }" submit="Przekuj">
          <SelectField
            v-model="itemId"
            name="itemId"
            label="Pierścień"
            placeholder="Wybierz pierścień"
            :options="data.rings.map((r) => ({ value: r.id, label: `${r.name} (+${r.power}) × ${r.amount}` }))"
          />
          <p v-if="ring">
            Jedna próba: {{ formatDecimal(ring.costs.energy) }} energii oraz
            <CostList :costs="{ meteor: ring.costs.meteor }" :stock="{ meteor: data.meteor }" />
          </p>
          <AmountField
            v-model="energy"
            name="energy"
            label="Energia do zużycia"
            hint="Mniej niż na jedną próbę oznacza pracę na raty"
            :max="Math.floor(data.energy)"
          />
        </ActionForm>
        <div>
          <StockList :stock="{ meteor: data.meteor }" :energy="data.energy" />
          <p>Szansa powodzenia: {{ data.chance }}%</p>
        </div>
      </div>
    </PageSection>
  </GamePage>
</template>
