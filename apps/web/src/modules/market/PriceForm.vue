<script setup lang="ts">
import { ref } from 'vue'
import { useAction } from '@/lib/query'
import { ActionForm, AmountField } from '@/ui'
import { type MarketKey, ownOfferApi } from './markets'

const props = defineProps<{ market: MarketKey; offer: { id: number; label: string; price: number } }>()
const emit = defineEmits<{ close: [] }>()
const price = ref<number | null>(props.offer.price)
const changePrice = useAction((api) => ownOfferApi(api, props.market).changePrice)
</script>

<template>
  <ActionForm inline :action="changePrice" :input="{ offerId: offer.id, price }" submit="Zapisz cenę" @done="emit('close')">
    <AmountField v-model="price" name="price" :label="`Nowa cena: ${offer.label}`" />
    <template #extra><button type="button" class="btn quiet" @click="emit('close')">Anuluj</button></template>
  </ActionForm>
</template>
