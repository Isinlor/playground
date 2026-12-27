<script setup lang="ts">
import { formatNumber } from '@orodlin/shared'
import { ref } from 'vue'
import { useAction, useGameQuery } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import { ActionButton, ActionForm, AmountField, GamePage, PageSection, RichText, StatList } from '@/ui'
import BestWins from './BestWins.vue'
import content from './content.json'
import PlayingCards from './PlayingCards.vue'

type Overview = Outputs['casino']['blackjack']['overview']
const table = useGameQuery((api) => api.casino.blackjack.overview)
const stake = ref<number | null>(null)
const start = useAction((api) => api.casino.blackjack.start, { onSuccess: () => (stake.value = null) })
const draw = useAction((api) => api.casino.blackjack.draw)
const double = useAction((api) => api.casino.blackjack.double)
const stand = useAction((api) => api.casino.blackjack.stand)
const abandon = useAction((api) => api.casino.blackjack.abandon)

const TWENTY_ONE_PAYOUT = 2.5
const statItems = (stats: Overview['stats']) => [
  { label: 'Rozegranych gier', value: formatNumber(stats.played) },
  { label: 'Wygrane gry', value: formatNumber(stats.won) },
  { label: 'Przegrane gry', value: formatNumber(stats.lost) },
  { label: 'Ilość wygranego złota', value: formatNumber(stats.goldWon) },
  { label: 'Ilość przegranego złota', value: formatNumber(stats.goldLost) },
]
</script>

<template>
  <GamePage v-slot="{ data }" title="Oczko" :query="table">
    <PageSection v-if="data.game" title="Stół">
      <p v-if="!data.game.playerCards.length">{{ content.shuffle }}</p>
      <template v-else>
        <h3>Rekinowy Drewut: {{ data.game.dealerPoints }} pkt</h3>
        <PlayingCards label="Karty krupiera" :cards="data.game.dealerCards" />
        <h3>Ty: {{ data.game.playerPoints }} pkt</h3>
        <PlayingCards label="Twoje karty" :cards="data.game.playerCards" />
      </template>
      <template v-if="data.game.outcome === 'playing'">
        <StatList
          label="Stawka"
          :items="[
            { label: 'Kwota postawiona', value: formatNumber(data.game.stake) },
            { label: 'Kwota do wygrania', value: formatNumber(data.game.stake * 2) },
            { label: 'Kwota do wygrania (oczko)', value: formatNumber(Math.floor(data.game.stake * TWENTY_ONE_PAYOUT)) },
          ]"
        />
        <p class="muted">Za oczko dostaniesz więcej, jeśli Rekinowy Drewut będzie na tyle wypłacalny.</p>
        <div class="actions">
          <ActionButton :action="draw">Dobierz kartę</ActionButton>
          <template v-if="data.game.playerCards.length">
            <ActionButton variant="quiet" :action="double" confirm="Podwoić stawkę? Dostaniesz jeszcze jedną kartę, a potem dobiera już tylko Drewut.">Podbij</ActionButton>
            <ActionButton variant="quiet" :action="stand">Wstań</ActionButton>
          </template>
          <ActionButton variant="danger" :action="abandon" confirm="Odejście od stołu w trakcie rozdania to przegrana stawka. Na pewno?">Poddaj się</ActionButton>
        </div>
      </template>
      <p v-else>
        <strong>{{ data.game.outcome === 'won' ? 'Wygrałeś to rozdanie.' : 'Przegrałeś to rozdanie.' }}</strong>
        Możesz zacząć nowe.
      </p>
    </PageSection>
    <PageSection v-if="data.game?.outcome !== 'playing'" title="Nowe rozdanie">
      <RichText :source="content.stake" />
      <p>
        Najniższa stawka to <strong>{{ formatNumber(data.minStake) }}</strong> sztuk złota, natomiast maksymalna to
        <strong>{{ formatNumber(data.maxStake) }}</strong> sztuk złota. {{ content.bank }}
      </p>
      <ActionForm inline :action="start" :input="{ stake }" submit="Graj">
        <AmountField v-model="stake" name="stake" label="Stawka" :max="Math.min(data.gold, data.maxStake)" />
      </ActionForm>
    </PageSection>
    <div class="columns">
      <PageSection title="Twoje statystyki"><StatList label="Twoje statystyki" :items="statItems(data.stats)" /></PageSection>
      <PageSection title="Statystyki krainy"><StatList label="Statystyki krainy" :items="statItems(data.landStats)" /></PageSection>
      <BestWins :wins="data.best" />
    </div>
  </GamePage>
</template>
