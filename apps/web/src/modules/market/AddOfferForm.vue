<script setup lang="ts">
import { formatNumber, type Resource } from '@orodlin/shared'
import { computed, ref } from 'vue'
import { type ActionOutcome, useAction, useGameQuery } from '@/lib/query'
import { ActionForm, AmountField, SelectField } from '@/ui'
import type { StallKey } from './markets'

/** Surowce wskazuje się po nazwie, a wszystko inne po numerze; serwer sprawdza, czy pasują do rynku. */
type Thing = number | Resource
type NewOffer = { thing: Thing; amount: number; price: number }

const props = defineProps<{ market: StallKey }>()
const sellable = useGameQuery<undefined, { thing: Thing; label: string; amount: number }[]>(
  (api) => api.market[props.market].sellable,
)
const offer = useAction<NewOffer, ActionOutcome>((api) => api.market[props.market].offer as never)

const thing = ref<Thing | null>(null)
const amount = ref<number | null>(1)
const price = ref<number | null>(null)
const chosen = computed(() => sellable.data.value?.find((option) => option.thing === thing.value))
const options = computed(
  () =>
    sellable.data.value?.map((option) => ({
      value: option.thing,
      label: `${option.label}, sztuk: ${formatNumber(option.amount)}`,
    })) ?? [],
)
function reset() {
  thing.value = null
  amount.value = 1
  price.value = null
}
</script>

<template>
  <p v-if="!options.length" class="empty">Nie masz niczego, co można by tu wystawić.</p>
  <ActionForm v-else :action="offer" :input="{ thing, amount, price }" submit="Dodaj ofertę" @done="reset">
    <SelectField v-model="thing" name="thing" label="Towar" placeholder="Wybierz…" :options="options" />
    <AmountField v-model="amount" name="amount" label="Ilość" v-bind="chosen ? { max: chosen.amount } : {}" />
    <AmountField v-model="price" name="price" label="Cena za sztukę" />
  </ActionForm>
</template>
