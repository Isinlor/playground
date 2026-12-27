<script setup lang="ts">
import { formatNumber } from '@orodlin/shared'
import { computed, ref } from 'vue'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionForm, AmountField, GamePage, SelectField } from '@/ui'
import CoreTabs from './CoreTabs.vue'
import CostList from './CostList.vue'
import content from './content.json'
import { CORE_STATS, type CoreStat, coreOption } from './labels'

const training = useGameQuery((api) => api.cores.training)
const coreId = ref<number | null>(null)
const stat = ref<CoreStat>('attack')
const times = ref<number | null>(null)
const train = useAction((api) => api.cores.train, { onSuccess: () => (times.value = null) })

const chosen = computed(() => training.data.value?.find((core) => core.id === coreId.value))
</script>

<template>
  <GamePage v-slot="{ data: trainees }" title="Sala treningowa chowańców" :query="training">
    <CoreTabs />
    <p>{{ content.training }}</p>
    <p v-if="!trainees.length" class="empty">Nie masz żadnego odpoczywającego chowańca, którego można by trenować.</p>
    <ActionForm v-else :action="train" :input="{ id: coreId, stat, times }" submit="Trenuj" :disabled="!chosen">
      <SelectField v-model="coreId" name="id" label="Wybierz chowańca do treningu" placeholder="Wybierz…" :options="trainees.map(coreOption)" />
      <template v-if="chosen">
        <p>
          Za każdy trening zapłacisz: <CostList :cost="chosen.cost" /><br />
          Maksymalnie możesz trenować chowańca {{ formatNumber(chosen.maxTimes) }} razy.
        </p>
        <SelectField v-model="stat" name="stat" label="Cecha" :options="CORE_STATS" />
        <AmountField v-model="times" name="times" label="Ile razy" :max="chosen.maxTimes" />
      </template>
    </ActionForm>
  </GamePage>
</template>
