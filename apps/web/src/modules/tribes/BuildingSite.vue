<script setup lang="ts">
import type { TribeBuildingType } from '@orodlin/shared'
import { ref } from 'vue'
import { useAction } from '@/lib/query'
import { ActionForm, AmountField } from '@/ui'

/** Wkładanie energii w jedną z trwających budów. */
defineProps<{ type: TribeBuildingType; needed: number; energy: number }>()
const amount = ref<number | null>(null)
const work = useAction((api) => api.tribes.workshop.work, { onSuccess: () => (amount.value = null) })
</script>

<template>
  <ActionForm :action="work" :input="{ type, energy: amount }" submit="Buduj" variant="small">
    <AmountField
      v-model="amount"
      name="energy"
      label="Ile energii"
      :max="Math.max(0, Math.min(needed, Math.floor(energy)))"
    />
  </ActionForm>
</template>
