<script setup lang="ts">
import type { Blessing } from '@orodlin/shared'
import { computed, ref } from 'vue'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionForm, GamePage, PageSection, RadioField } from '@/ui'
import FaithStatus from './FaithStatus.vue'
import TempleTabs from './TempleTabs.vue'

const PRAYERS = [
  { value: 'prayer', label: 'Pacierz (1 punkt energii)' },
  { value: 'orison', label: 'Modlitwa (2 punkty energii)' },
  { value: 'psalm', label: 'Psalm (4 punkty energii)' },
  { value: 'adoration', label: 'Adoracja (6 punktów energii)' },
] as const

const temple = useGameQuery((api) => api.temple.overview)
const pray = useAction((api) => api.temple.pray)
const strengthen = useAction((api) => api.temple.strengthen)
const prayer = ref<(typeof PRAYERS)[number]['value'] | null>('prayer')
const blessing = ref<Blessing | null>(null)
const gift = ref<Blessing | null>(null)

const costs = (key: 'cost' | 'permanentCost') =>
  (temple.data.value?.blessings ?? []).map((option) => ({
    value: option.key,
    label: `${option.to} (${option[key]})`,
  }))
const blessings = computed(() => costs('cost'))
const gifts = computed(() => costs('permanentCost'))
</script>

<template>
  <GamePage v-slot="{ data }" title="Modlitwa" :query="temple">
    <TempleTabs />
    <FaithStatus :temple="data" />
    <template v-if="data.deity">
      <PageSection title="Prośba o błogosławieństwo">
        <p>
          Im żarliwsza modlitwa i im wyższy Twój poziom, tym większa premia. Pamiętaj jednak, że bóg może
          też zamilknąć albo wpaść w gniew.
        </p>
        <p v-if="data.blessing" class="empty">Posiadasz już błogosławieństwo od boga!</p>
        <ActionForm v-else :action="pray" :input="{ prayer, blessing }" submit="Módl się">
          <RadioField v-model="prayer" label="Wybierz żarliwość modlitwy" :options="PRAYERS" />
          <RadioField v-model="blessing" label="Proś o błogosławieństwo do (w nawiasie koszt w Punktach Wiary)" :options="blessings" />
        </ActionForm>
      </PageSection>
      <PageSection title="Trwała premia">
        <p>Za duży zapas Punktów Wiary bóg na zawsze wzmocni jedną z Twoich zdolności o 1.</p>
        <ActionForm :action="strengthen" :input="{ blessing: gift }" submit="Poproś o trwałą premię">
          <RadioField v-model="gift" label="Trwała premia +1 do (w nawiasie koszt w Punktach Wiary)" :options="gifts" />
        </ActionForm>
      </PageSection>
    </template>
    <p v-else class="empty">Nie możesz modlić się w świątyni, ponieważ jesteś ateistą!</p>
  </GamePage>
</template>
