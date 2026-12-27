<script setup lang="ts">
import { computed, ref } from 'vue'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionForm, GamePage, SelectField } from '@/ui'
import CoreTabs from './CoreTabs.vue'
import CostList from './CostList.vue'
import content from './content.json'
import { coreOption } from './labels'

const pairs = useGameQuery((api) => api.cores.breeding)
const maleId = ref<number | null>(null)
const femaleId = ref<number | null>(null)
const chosen = computed(() => maleId.value !== null && femaleId.value !== null)
const preview = useGameQuery(
  (api) => api.cores.breedingCost,
  () => ({ maleId: maleId.value!, femaleId: femaleId.value! }),
  { enabled: chosen },
)
const breed = useAction((api) => api.cores.breed, {
  onSuccess: () => {
    maleId.value = null
    femaleId.value = null
  },
})
</script>

<template>
  <GamePage v-slot="{ data }" title="Zagroda chowańców" :query="pairs">
    <CoreTabs />
    <p>{{ content.breeding }}</p>
    <p v-if="!data.males.length" class="empty">Nie masz żadnego samca nadającego się do rozrodu.</p>
    <p v-if="!data.females.length" class="empty">Nie masz żadnej samicy nadającej się do rozrodu.</p>
    <ActionForm
      v-if="data.males.length && data.females.length"
      :action="breed"
      :input="{ maleId, femaleId }"
      submit="Skrzyżuj"
      :disabled="!chosen"
      confirm="Oba chowańce będą musiały potem odpocząć, niezależnie od wyniku. Skrzyżować je?"
    >
      <SelectField v-model="maleId" name="maleId" label="Skrzyżuj chowańca" placeholder="Wybierz samca…" :options="data.males.map(coreOption)" />
      <SelectField v-model="femaleId" name="femaleId" label="z chowańcem" placeholder="Wybierz samicę…" :options="data.females.map(coreOption)" />
      <template v-if="chosen && preview.data.value !== undefined">
        <p v-if="!preview.data.value">Laboratorium genetyczne drugie drzwi na prawo, doktorze Frankenstein.</p>
        <p v-else>
          Będzie Cię to kosztować: <CostList :cost="preview.data.value.cost" />
          <template v-if="!preview.data.value.enoughMinerals"><br />Nie stać Cię na to. Wróć, gdy zdobędziesz minerały.</template>
          <template v-if="!preview.data.value.enoughEnergy"><br />Nie masz wystarczająco energii.</template>
        </p>
      </template>
    </ActionForm>
  </GamePage>
</template>
