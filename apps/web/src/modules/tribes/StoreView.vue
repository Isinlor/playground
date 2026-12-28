<script setup lang="ts" generic="G extends Resource | 'gold'">
import {
  formatNumber,
  RESOURCE_GROUP_LABELS,
  RESOURCE_LABELS,
  type Resource,
  resourceGroupOf,
} from '@orodlin/shared'
import { computed, type Ref, ref } from 'vue'
import type { GameAction } from '@/lib/query'
import type { GameQuery } from '@/lib/query-types'
import {
  ActionForm,
  AmountField,
  PageSection,
  PlayerField,
  ResourceAmount,
  RichText,
  SelectField,
} from '@/ui'
import TribePage from './TribePage.vue'

/** Wspólny widok skarbca, magazynu i zielnika: stan, wpłata i wypłata dla gracza. */
interface Stock {
  goods: G
  amount: number
}
const props = defineProps<{
  title: string
  prose: string
  query: GameQuery<{ canWithdraw: boolean; stock: Stock[]; mine: Stock[] }>
  donate: GameAction<{ goods: G; amount: number }>
  withdraw: GameAction<{ goods: G; amount: number; playerId: number }>
}>()

const only = computed(() => {
  const stock = props.query.data.value?.stock ?? []
  return stock.length === 1 ? stock[0]!.goods : null
})
const given = ref(null) as Ref<G | null>
const taken = ref(null) as Ref<G | null>
const donateGoods = computed({ get: () => only.value ?? given.value, set: (value) => (given.value = value) })
const withdrawGoods = computed({
  get: () => only.value ?? taken.value,
  set: (value) => (taken.value = value),
})
const donateAmount = ref<number | null>(null)
const withdrawAmount = ref<number | null>(null)
const playerId = ref<number | null>(null)

const nameOf = (goods: G) => (goods === 'gold' ? 'złoto' : RESOURCE_LABELS[goods as Resource])
const options = (stock: Stock[]) =>
  stock
    .filter(({ amount }) => amount > 0)
    .map(({ goods, amount }) => ({
      value: goods,
      label: `${nameOf(goods)} (${formatNumber(amount)})`,
      group: RESOURCE_GROUP_LABELS[resourceGroupOf(goods as Resource)],
    }))
const amountOf = (stock: Stock[], goods: G | null) => stock.find((row) => row.goods === goods)?.amount
</script>

<template>
  <TribePage v-slot="{ data }" :title="title" :query="query">
    <RichText :source="prose" />
    <PageSection title="Zasoby klanu">
      <ul class="cards">
        <li v-for="{ goods, amount } in data.stock" :key="goods" class="card">
          <ResourceAmount :resource="goods" :amount="amount" /> <span class="muted">{{ nameOf(goods) }}</span>
        </li>
      </ul>
    </PageSection>
    <div class="columns">
      <PageSection title="Wpłata">
        <p v-if="!data.mine.some(({ amount }) => amount > 0)" class="empty">Nie masz nic, co mógłbyś tu wpłacić.</p>
        <ActionForm
          v-else
          :action="donate"
          :input="{ goods: donateGoods, amount: donateAmount }"
          submit="Wpłać"
          @done="donateAmount = null"
        >
          <SelectField v-if="!only" v-model="donateGoods" name="goods" label="Co" :options="options(data.mine)" placeholder="Wybierz…" />
          <AmountField v-model="donateAmount" name="amount" label="Ilość" :max="amountOf(data.mine, donateGoods)" />
        </ActionForm>
      </PageSection>
      <PageSection v-if="data.canWithdraw" title="Wypłata">
        <p v-if="!data.stock.some(({ amount }) => amount > 0)" class="empty">Nie ma tu nic do wypłacenia.</p>
        <ActionForm
          v-else
          :action="withdraw"
          :input="{ goods: withdrawGoods, amount: withdrawAmount, playerId }"
          submit="Wypłać"
          @done="withdrawAmount = null"
        >
          <SelectField v-if="!only" v-model="withdrawGoods" name="goods" label="Co" :options="options(data.stock)" placeholder="Wybierz…" />
          <AmountField v-model="withdrawAmount" name="amount" label="Ilość" :max="amountOf(data.stock, withdrawGoods)" />
          <PlayerField v-model="playerId" name="playerId" label="Dla gracza" />
        </ActionForm>
      </PageSection>
    </div>
  </TribePage>
</template>
