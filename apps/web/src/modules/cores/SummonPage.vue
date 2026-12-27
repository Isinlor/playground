<script setup lang="ts">
import { formatNumber } from '@orodlin/shared'
import { ref } from 'vue'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionForm, AmountField, GamePage } from '@/ui'
import CoreTabs from './CoreTabs.vue'
import CostList from './CostList.vue'
import content from './content.json'

const altar = useGameQuery((api) => api.cores.altar)
const times = ref<number | null>(null)
const summon = useAction((api) => api.cores.summon, { onSuccess: () => (times.value = null) })
</script>

<template>
  <GamePage v-slot="{ data }" title="Ołtarz przywoływania" :query="altar">
    <CoreTabs />
    <p>{{ content.altar }}</p>
    <p>Przed każdą próbą musisz mieć przy sobie zapas na najdroższą ofiarę: <CostList :cost="{ minerals: data.reserve }" /></p>
    <p>Możesz spróbować przywołać chowańca {{ formatNumber(data.tries) }} razy.</p>
    <ActionForm v-if="data.tries > 0" inline :action="summon" :input="{ times }" submit="Przywołuj">
      <AmountField v-model="times" name="times" label="Ile razy" :max="data.tries" />
    </ActionForm>
  </GamePage>
</template>
