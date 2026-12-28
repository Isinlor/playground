<script setup lang="ts">
import { ref } from 'vue'
import { useAction } from '@/lib/query'
import { ActionForm, AmountField } from '@/ui'
import type { StallKey } from './markets'

const props = defineProps<{ market: StallKey; offer: { id: number; label: string } }>()
const emit = defineEmits<{ close: [] }>()
const amount = ref<number | null>(1)
const restock = useAction((api) => api.market[props.market].restock)
</script>

<template>
  <ActionForm inline :action="restock" :input="{ offerId: offer.id, amount }" submit="Dołóż do oferty" @done="emit('close')">
    <AmountField v-model="amount" name="amount" :label="`Ile dodać: ${offer.label}`" />
    <template #extra><button type="button" class="btn quiet" @click="emit('close')">Anuluj</button></template>
  </ActionForm>
</template>
