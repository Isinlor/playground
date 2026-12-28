<script setup lang="ts">
import { formatNumber } from '@orodlin/shared'
import { ref, watch } from 'vue'
import { useAction } from '@/lib/query'
import { ActionForm, AmountField } from '@/ui'
import type { StallKey } from './markets'

/** Zakup części oferty: gracz podaje liczbę sztuk albo kwotę, a drugie pole liczy się samo. */
const props = defineProps<{
  market: StallKey
  offer: { id: number; label: string; amount: number; price: number }
}>()
const emit = defineEmits<{ close: [] }>()
const buy = useAction((api) => api.market[props.market].buy)

const amount = ref<number | null>(1)
const gold = ref<number | null>(props.offer.price)
function chooseAmount(pieces: number | null) {
  amount.value = pieces
  gold.value = pieces === null ? null : pieces * props.offer.price
}
function chooseGold(coins: number | null) {
  gold.value = coins
  amount.value = coins === null ? null : Math.floor(coins / props.offer.price)
}
watch(
  () => props.offer.price,
  () => chooseAmount(amount.value),
)
</script>

<template>
  <ActionForm inline :action="buy" :input="{ offerId: offer.id, amount, price: offer.price }" submit="Zapłać" @done="emit('close')">
    <AmountField
      :model-value="amount"
      name="amount"
      :label="`Ile kupić: ${offer.label}`"
      :max="offer.amount"
      :hint="`Do zapłaty: ${formatNumber((amount ?? 0) * offer.price)} sztuk złota`"
      @update:model-value="chooseAmount"
    />
    <AmountField
      :model-value="gold"
      label="Albo za ile złota"
      :hint="`Sztuka kosztuje ${formatNumber(offer.price)}`"
      @update:model-value="chooseGold"
    />
    <template #extra><button type="button" class="btn quiet" @click="emit('close')">Anuluj</button></template>
  </ActionForm>
</template>
