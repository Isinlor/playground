<script setup lang="ts">
import { formatNumber, MERCENARY_COST, plural } from '@orodlin/shared'
import { ref } from 'vue'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionForm, AmountField, PageSection, ResourceAmount } from '@/ui'
import TribePage from './TribePage.vue'

const recruitment = useGameQuery((api) => api.tribes.headquarters.recruitment)
const generals = ref<number | null>(null)
const mercenaries = ref<number | null>(null)
const hireGenerals = useAction((api) => api.tribes.headquarters.hireGenerals, {
  onSuccess: () => (generals.value = null),
})
const hireMercenaries = useAction((api) => api.tribes.headquarters.hireMercenaries, {
  onSuccess: () => (mercenaries.value = null),
})
const affordable = (gold: number, mithril: number) =>
  Math.min(Math.floor(gold / MERCENARY_COST.gold), Math.floor(mithril / MERCENARY_COST.mithril))
</script>

<template>
  <TribePage v-slot="{ data }" title="Pobór" :query="recruitment">
    <p>
      Kwatera Główna wojsk Twojego klanu! Możesz tu zaciągnąć doświadczonych dowódców armii, wyszkolić żołnierzy i wysłać
      ich do boju za prawo i sprawiedliwość ;)
    </p>
    <p class="actions">
      Zasoby klanu:
      <ResourceAmount resource="gold" :amount="data.gold" />
      <ResourceAmount resource="mithril" :amount="data.mithril" />
    </p>
    <div class="columns">
      <PageSection title="Dowódcy">
        <p>
          Posiadasz <strong>{{ data.generals }}</strong>
          {{ plural(data.generals, 'dowódcę', 'dowódców', 'dowódców') }}. Dowódca jest niezbędny do kierowania armią,
          każdy dowódca może kierować tylko jedną naraz. Zaciągnięcie pierwszego dowódcy kosztuje 10 tysięcy złota
          i 10 mithrilu. Każdy następny jest 2 razy droższy od poprzedniego.
        </p>
        <p class="actions">
          Koszt następnego:
          <ResourceAmount resource="gold" :amount="data.nextGeneral.gold" />
          <ResourceAmount resource="mithril" :amount="data.nextGeneral.mithril" />
        </p>
        <ActionForm :action="hireGenerals" :input="{ amount: generals }" submit="Zaciągnij dowódców">
          <AmountField v-model="generals" name="amount" label="Ilu dowódców" />
        </ActionForm>
      </PageSection>
      <PageSection title="Najemnicy">
        <p>
          Posiadasz <strong>{{ formatNumber(data.mercenaries) }}</strong>
          {{ plural(data.mercenaries, 'najemnika', 'najemników', 'najemników') }}, w tym
          <strong>{{ formatNumber(data.freeMercenaries) }}</strong> skoszarowanych. Armie złożone z najemników i członków
          klanu mogą być wysyłane do ataku lub wsparcia obrony sojusznika. Na wyszkolenie jednego najemnika potrzeba
          {{ MERCENARY_COST.gold }} sztuk złota i {{ MERCENARY_COST.mithril }} mithrilu, a potem trzeba go jeszcze
          uzbroić...
        </p>
        <ActionForm :action="hireMercenaries" :input="{ amount: mercenaries }" submit="Zaciągnij najemników">
          <AmountField
            v-model="mercenaries"
            name="amount"
            label="Ilu najemników"
            :max="affordable(data.gold, data.mithril)"
          />
        </ActionForm>
      </PageSection>
    </div>
  </TribePage>
</template>
