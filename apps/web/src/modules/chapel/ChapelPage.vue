<script setup lang="ts">
import { RouterLink } from 'vue-router'
import { formatDateTime } from '@/lib/dates'
import { useMe } from '@/lib/me'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionButton, GamePage, PageSection, PlayerLink, RichText } from '@/ui'
import content from './content.json'

const chapel = useGameQuery((api) => api.chapel.overview)
const propose = useAction((api) => api.chapel.propose)
const cancel = useAction((api) => api.chapel.cancel)
const { me } = useMe()
const byGender = (male: string, female: string) => (me.value?.gender === 'female' ? female : male)
</script>

<template>
  <GamePage v-slot="{ data }" title="Kaplica" :query="chapel" help="/pomoc/kaplica">
    <RichText :source="content.registry" />
    <div class="actions links">
      <RouterLink v-if="data.ceremony" class="btn" to="/kaplica/ceremonia">Wejdź do kaplicy</RouterLink>
      <RouterLink class="btn quiet" to="/kaplica/zglos">Zgłoś ślub</RouterLink>
      <RouterLink v-if="data.isPriest" class="btn quiet" to="/kaplica/zarzadzaj">Zarządzaj ślubami</RouterLink>
    </div>

    <PageSection v-if="data.mine" title="Twój związek">
      <template v-if="data.mine.marriedAt">
        <p>
          <PlayerLink :player="data.mine.proposer" /> i <PlayerLink :player="data.mine.partner" /> są małżeństwem od
          {{ formatDateTime(data.mine.marriedAt) }}.
        </p>
      </template>
      <template v-else>
        <p v-if="data.mine.proposer.id === me?.id">
          {{ byGender('Oświadczyłeś się', 'Oświadczyłaś się') }}: <PlayerLink :player="data.mine.partner" />.
        </p>
        <p v-else><PlayerLink :player="data.mine.proposer" /> jest z Tobą po słowie.</p>
        <p>{{ data.mine.confirmedAt ? 'Oświadczyny zostały zaakceptowane.' : 'Oświadczyny nie zostały jeszcze zaakceptowane.' }}</p>
        <p v-if="data.mine.weddingAt">Ślub odbędzie się: <strong>{{ formatDateTime(data.mine.weddingAt) }}</strong></p>
        <p v-else>Data ślubu nie została jeszcze ustalona.</p>
        <ActionButton :action="cancel" variant="danger" confirm="Na pewno odwołać oświadczyny?">Anuluj oświadczyny</ActionButton>
      </template>
    </PageSection>

    <PageSection v-if="data.proposals.length && !data.mine" title="Czekają na Twoją odpowiedź">
      <ul class="stack">
        <li v-for="proposal in data.proposals" :key="proposal.id" class="card actions">
          <span><PlayerLink :player="proposal.proposer" /> prosi Cię o rękę.</span>
          <ActionButton :action="propose" :input="{ playerId: proposal.proposer.id }" variant="small" confirm="Czy na pewno chcesz się zaręczyć?">
            Przyjmij oświadczyny
          </ActionButton>
        </li>
      </ul>
    </PageSection>

    <PageSection title="Przyszłe śluby">
      <ul v-if="data.upcoming.length" class="stack">
        <li v-for="wedding in data.upcoming" :key="wedding.id" class="card">
          <p>Związek pomiędzy <PlayerLink :player="wedding.proposer" /> a <PlayerLink :player="wedding.partner" /></p>
          <p class="muted">Data zaślubin: {{ formatDateTime(wedding.weddingAt!) }}</p>
        </li>
      </ul>
      <p v-else class="empty">Nikt nie wyznaczył jeszcze daty ślubu.</p>
    </PageSection>
  </GamePage>
</template>

<style scoped>
.links {
  margin-bottom: 1rem;
}
</style>
