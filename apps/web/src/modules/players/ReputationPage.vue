<script setup lang="ts">
import { formatNumber, PLACES, plural } from '@orodlin/shared'
import { RouterLink } from 'vue-router'
import { useGameQuery } from '@/lib/query'
import { GamePage, PageSection, PlayerLink, TextField } from '@/ui'

const reputation = useGameQuery((api) => api.players.reputation)
const referralLink = (id: number) => `${window.location.origin}/rejestracja?polecil=${id}`
</script>

<template>
  <GamePage v-slot="{ data }" title="Reputacja" :query="reputation">
    <p>Tutaj znajduje się lista wszystkich zasłużonych Orodlinowi.</p>
    <p>
      Wesprzeć Orodlin możesz także poprzez dobrowolną dotację pieniężną. Wszyscy, którzy to uczynią, odnotowani zostają
      dla potomnych w alei zasłużonych. Możesz teraz do niej przejść:
      <RouterLink :to="PLACES.alley.path">{{ PLACES.alley.label }}</RouterLink>.
    </p>
    <PageSection title="Zasłużeni">
      <p v-if="!data.ranking.length" class="empty">Nikt jeszcze nie zasłużył się krainie.</p>
      <ol v-else>
        <li v-for="{ player, points } in data.ranking" :key="player.id">
          <PlayerLink :player="player" /> ({{ player.id }}) – {{ formatNumber(points) }}
          {{ plural(points, 'punkt', 'punkty', 'punktów') }}
          (<RouterLink :to="`${PLACES.reputation.path}/${player.id}`">Pokaż listę zasług</RouterLink>)
        </li>
      </ol>
    </PageSection>
    <PageSection title="Centrum poleconych">
      <p>
        Witaj w centrum poleconych. Zaproś znajomych do gry: kto zapisze się przez ten odnośnik, zostanie odnotowany w
        kronikach jako osoba, którą sprowadziłeś do krainy.
      </p>
      <TextField :model-value="referralLink(data.myId)" label="Twój odnośnik" readonly />
      <p>
        Dotychczas z Twojego polecenia {{ plural(data.referrals, 'zapisała się', 'zapisały się', 'zapisało się') }}
        <strong>{{ formatNumber(data.referrals) }}</strong>
        {{ plural(data.referrals, 'osoba', 'osoby', 'osób') }}.
      </p>
    </PageSection>
  </GamePage>
</template>
