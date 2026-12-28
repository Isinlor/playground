<script setup lang="ts">
import {
  exchangeValars,
  formatDecimal,
  formatNumber,
  ITEM_TYPE_LABELS,
  itemBonuses,
  PLACES,
} from '@orodlin/shared'
import { computed, ref } from 'vue'
import { RouterLink } from 'vue-router'
import { useAction, useGameQuery } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import { ActionForm, AmountField, DataTable, GamePage, PageSection, SelectField, TextField } from '@/ui'
import content from './content.json'

type Offer = Outputs['crafting']['premium']['overview']['offers'][number]['offer']
const market = useGameQuery((api) => api.crafting.premium.overview)
const exchange = useAction((api) => api.crafting.premium.exchange, { onSuccess: () => (amount.value = null) })
const rename = useAction((api) => api.crafting.premium.renameItem, {
  onSuccess: () => {
    itemId.value = null
    name.value = ''
  },
})
const offer = ref<Offer | null>('gold')
const amount = ref<number | null>(null)
const itemId = ref<number | null>(null)
const name = ref('')

const chosen = computed(() => market.data.value?.offers.find((o) => o.offer === offer.value))
const preview = computed(() => {
  if (!chosen.value || !amount.value) return ''
  const { spent, gained } = exchangeValars(amount.value, chosen.value.rate)
  return `Liczba Valarów: ${formatNumber(spent)}, otrzymasz ${formatNumber(gained)} ${chosen.value.label}`
})
</script>

<template>
  <GamePage v-slot="{ data }" title="Market Valarów" :query="market">
    <p>
      W tym miejscu możesz wymienić punkty zwane Valarami (zebrałeś ich w tej erze
      <strong>{{ formatNumber(data.points.era) }}</strong>, z czego niewymienionych jest jeszcze
      <strong>{{ formatNumber(data.points.balance) }}</strong>) na określone korzyści. Wszystko w nagrodę za to, że
      pomogłeś w <RouterLink :to="PLACES.vote.path">głoszeniu chwały</RouterLink> o naszym Królestwie.
    </p>
    <PageSection title="Wymiana Valarów">
      <DataTable
        label="Kursy wymiany"
        :columns="[
          { key: 'label', label: 'Korzyść' },
          { key: 'rate', label: 'Za 1 Valara', numeric: true },
          { key: 'max', label: 'Możesz dostać', numeric: true },
        ]"
        :rows="data.offers"
        :row-key="(row) => row.offer"
      >
        <template #rate="{ row }">{{ formatDecimal(row.rate) }}</template>
        <template #max="{ row }">{{ formatNumber(row.max) }}</template>
      </DataTable>
      <ActionForm
        :action="exchange"
        :input="{ offer, amount }"
        submit="Wymień"
        confirm="Na pewno wymienić Valary?"
      >
        <SelectField
          v-model="offer"
          name="offer"
          label="Wymień na"
          :options="data.offers.map((o) => ({ value: o.offer, label: o.label }))"
        />
        <AmountField v-model="amount" name="amount" label="Ile chcesz dostać" :hint="preview" :max="chosen?.max" />
      </ActionForm>
    </PageSection>
    <PageSection title="Zmiana nazwy przedmiotu">
      <p>Zmiana nazwy przedmiotu kosztuje {{ data.renamePrice }} Valarów. {{ content.premium.rename }}</p>
      <p v-if="!data.items.length" class="empty">Brak przedmiotów, których nazwę mógłbyś zmienić!</p>
      <ActionForm v-else :action="rename" :input="{ itemId, name }" submit="Zmień nazwę">
        <SelectField
          v-model="itemId"
          name="itemId"
          label="Przedmiot"
          placeholder="Wybierz przedmiot"
          :options="
            data.items.map((item) => ({
              value: item.id,
              label: `${item.name} (${itemBonuses(item).join(', ')}) × ${item.amount}`,
              group: ITEM_TYPE_LABELS[item.type],
            }))
          "
        />
        <TextField v-model="name" name="name" label="Nowa nazwa" />
      </ActionForm>
    </PageSection>
  </GamePage>
</template>
