<script setup lang="ts">
import { formatDecimal } from '@orodlin/shared'
import { ref } from 'vue'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionForm, AmountField, GamePage, RichText, StatList } from '@/ui'
import content from './content.json'
import OutpostTabs from './OutpostTabs.vue'

const taxes = useGameQuery((api) => api.outposts.taxes)
const times = ref<number | null>(null)
const collect = useAction((api) => api.outposts.collectTaxes, { onSuccess: () => (times.value = null) })
</script>

<template>
  <GamePage v-slot="{ data }" title="Poborca" :query="taxes">
    <OutpostTabs />
    <RichText :source="content.taxes" />
    <StatList
      label="Poborca"
      :items="[
        { label: 'Posiadane Punkty Akcji', value: formatDecimal(data.turns) },
        { label: 'Żołnierzy', value: data.soldiers },
      ]"
    />
    <ActionForm inline :action="collect" :input="{ times }" submit="Wyślij żołnierzy">
      <AmountField v-model="times" name="times" label="Ile razy do wiosek" :max="Math.ceil(data.turns)" />
    </ActionForm>
  </GamePage>
</template>
