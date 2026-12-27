<script setup lang="ts">
import { formatDecimal, formatNumber } from '@orodlin/shared'
import { ref } from 'vue'
import { RouterLink } from 'vue-router'
import { useAction, useGameQuery } from '@/lib/query'
import type { Inputs, Outputs } from '@/lib/trpc'
import { ActionForm, GamePage, PageSection, RadioField, RichText } from '@/ui'
import BestWins from './BestWins.vue'
import content from './content.json'

type Ticket = Inputs['casino']['slots']['spin']['ticket']
type Spin = Outputs['casino']['slots']['spin']
const slots = useGameQuery((api) => api.casino.slots.overview)
const ticket = ref<Ticket | null>(null)
const result = ref<Spin | null>(null)
const spin = useAction((api) => api.casino.slots.spin, { onSuccess: (spun) => (result.value = spun) })

const TICKETS: { kind: Ticket; label: string }[] = [
  { kind: 'cheap', label: 'Tania' },
  { kind: 'regular', label: 'Zwykła' },
  { kind: 'expensive', label: 'Droga' },
]
const ticketOptions = (prices: Record<Ticket, number>) =>
  TICKETS.map(({ kind, label }) => ({
    value: kind,
    label: `${label} (koszt jednego rzutu: ${formatNumber(prices[kind])} sztuk złota)`,
  }))
const SYMBOLS: Record<Spin['reels'][number], string> = {
  king: 'król',
  judge: 'sędzia',
  marshal: 'marszałek',
  prince: 'książę',
  technician: 'budowniczy',
  deputy: 'radny',
  lawyer: 'prawnik',
}
</script>

<template>
  <GamePage v-slot="{ data }" title="Jednocyca Ladacznica" :query="slots">
    <RichText :source="content.slots.replace('{jackpot}', formatNumber(data.jackpot))" />
    <PageSection v-if="result" title="Wynik losowania">
      <ul class="reels" aria-label="Wylosowane symbole">
        <li v-for="(symbol, index) in result.reels" :key="index">
          <img :src="`/images/icons/ranks/large/${symbol}.png`" :alt="SYMBOLS[symbol]" :title="SYMBOLS[symbol]" />
        </li>
      </ul>
      <p>Wygrałeś <strong>{{ formatNumber(result.reward) }}</strong> sztuk złota.</p>
    </PageSection>
    <PageSection title="Zagraj">
      <ActionForm :action="spin" :input="{ ticket }" submit="Graj">
        <RadioField v-model="ticket" label="Wybierz kaucję" :options="ticketOptions(data.prices)" />
      </ActionForm>
      <p>Każdy rzut kosztuje też {{ formatDecimal(data.energy) }} energii.</p>
      <p>Pula nagród do wygrania: <strong>{{ formatNumber(data.jackpot) }}</strong> sztuk złota</p>
    </PageSection>
    <BestWins :wins="data.best" />
    <p><RouterLink to="/gry">Wróć</RouterLink></p>
  </GamePage>
</template>

<style scoped>
.reels {
  display: flex;
  gap: 0.6rem;
  padding: 0;
  list-style: none;

  li {
    padding: 0.6rem;
    border: 1px solid var(--line);
    border-radius: var(--radius);
    background: var(--surface-2);
  }
}
</style>
