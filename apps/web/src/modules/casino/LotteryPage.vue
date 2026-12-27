<script setup lang="ts">
import { formatNumber } from '@orodlin/shared'
import { computed, ref, watch } from 'vue'
import { RouterLink } from 'vue-router'
import { useMe } from '@/lib/me'
import { useAction, useGameQuery } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import {
  ActionForm,
  AmountField,
  type Column,
  DataTable,
  GamePage,
  PageSection,
  PlayerLink,
  RichText,
  StatList,
} from '@/ui'
import content from './content.json'

type Lottery = Outputs['casino']['lottery']['overview']
type Prize = NonNullable<Lottery['previous']>['prizes'][number]
const lottery = useGameQuery((api) => api.casino.lottery.overview)
const amount = ref<number | null>(1)
const buy = useAction((api) => api.casino.lottery.buy)

// Kto obejrzał tablicę loterii, tego przestaje na nią zapraszać znacznik „nowe” w mieście.
const { me } = useMe()
const visit = useAction((api) => api.casino.lottery.visit, { silent: true })
watch(
  () => lottery.data.value !== undefined && me.value?.unseen.includes('lottery'),
  (invited) => {
    if (invited) void visit.run()
  },
  { immediate: true },
)

const none = 'Brak'
const gold = (value: number) => (value ? `${formatNumber(value)} sztuk złota` : none)
const facts = computed(() => {
  const data = lottery.data.value
  if (!data) return []
  return [
    { label: 'Wykupionych losów', value: data.sold ? formatNumber(data.sold) : none },
    {
      label: 'Twoje losy',
      value: data.mine.length ? `${data.mine.length} (numery: ${data.mine.join(', ')})` : none,
    },
    { label: 'Aktualna pula', value: gold(data.pool) },
    { label: 'W tym kumulacja', value: gold(data.carriedOver) },
    { label: 'Poprzednia pula', value: gold(data.previous?.pool ?? 0) },
    { label: 'Do losowania (resetów)', value: data.resetsLeft },
    { label: 'Najwyższa wygrana', value: gold(data.highestWin) },
  ]
})
const rules = computed(() =>
  content.lottery
    .replace('{max}', String(lottery.data.value?.maxCoupons))
    .replace('{price}', formatNumber(lottery.data.value?.ticketPrice ?? 0)),
)
const PLACES_WON = ['', 'I miejsce', 'II miejsce', 'III miejsce', 'III miejsce']
const columns: Column<Prize>[] = [
  { key: 'draw', label: 'Miejsce', value: (prize) => PLACES_WON[prize.draw]! },
  { key: 'number', label: 'Numer losu', numeric: true },
  { key: 'gold', label: 'Wygrana', numeric: true },
  { key: 'winner', label: 'Zwycięzca', value: (prize) => prize.winner?.name ?? none },
]
</script>

<template>
  <GamePage v-slot="{ data }" title="Wielka Loteria" :query="lottery">
    <RichText :source="rules" />
    <StatList label="Loteria" :items="facts" />
    <PageSection title="Kup losy">
      <p v-if="data.canBuy <= 0">Masz już komplet losów na to losowanie.</p>
      <ActionForm v-else inline :action="buy" :input="{ amount }" submit="Kup">
        <AmountField v-model="amount" name="amount" label="Liczba losów" :max="data.canBuy" />
      </ActionForm>
    </PageSection>
    <PageSection title="Ostatnio wygrane losy">
      <DataTable
        label="Ostatnio wygrane losy"
        :columns="columns"
        :rows="data.previous?.prizes ?? []"
        :row-key="(prize) => prize.draw"
        empty="Nie było jeszcze żadnego losowania."
      >
        <template #gold="{ row }">{{ formatNumber(row.gold) }}</template>
        <template #winner="{ row }"><PlayerLink v-if="row.winner" :player="row.winner" /><template v-else>nikt, wygrana przeszła do kumulacji</template></template>
      </DataTable>
    </PageSection>
    <p><RouterLink to="/gry">Wróć</RouterLink></p>
  </GamePage>
</template>
