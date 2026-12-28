<script setup lang="ts">
import { useIntervalFn } from '@vueuse/core'
import { RouterLink } from 'vue-router'
import { useMe } from '@/lib/me'
import { useGameQuery } from '@/lib/query'
import { api } from '@/lib/trpc'
import { GamePage, PageSection, PlayerLink } from '@/ui'
import ChapelRoom from './ChapelRoom.vue'
import KeeperPanel from './KeeperPanel.vue'

const REFRESH_MS = 4000
const PRESENCE_MS = 15_000
const ceremony = useGameQuery((client) => client.chapel.ceremony, undefined, { refetchInterval: REFRESH_MS })
const { me } = useMe()
// Obecność odnawia się po cichu; nieudane zgłoszenie powtórzy następne.
useIntervalFn(() => void api.chapel.attend.mutate().catch(() => undefined), PRESENCE_MS, {
  immediateCallback: true,
})
</script>

<template>
  <GamePage v-slot="{ data }" title="Ceremonia ślubna" :query="ceremony">
    <p>
      {{ data.couple.marriedAt ? 'Małżeństwem są już' : 'Przed ołtarzem stają' }}
      <strong><PlayerLink :player="data.couple.proposer" /></strong> i
      <strong><PlayerLink :player="data.couple.partner" /></strong>.
    </p>
    <div class="columns">
      <ChapelRoom
        v-for="room in data.rooms"
        :key="room.room"
        :room="room"
        :keeper="data.isKeeper"
        :refusal="
          room.room === 'inside'
            ? data.maySpeakInside
              ? ''
              : 'Nie możesz pisać w kaplicy, ponieważ nikt Cię do niej nie zaprosił.'
            : data.bannedFor
              ? `Nie możesz tutaj pisać, ponieważ masz zakaz. Resetów do końca zakazu: ${data.bannedFor}.`
              : ''
        "
      />
    </div>
    <PageSection title="Goście">
      <p v-if="data.guests.length">
        <template v-for="(guest, index) in data.guests" :key="guest.id">
          <template v-if="index">, </template><PlayerLink :player="guest" />
        </template>
      </p>
      <p v-else class="muted">Goście dopiero się schodzą.</p>
      <p v-if="data.invited.some((guest) => guest.id === me?.id)">Zaproszono Cię do środka.</p>
    </PageSection>
    <KeeperPanel v-if="data.isKeeper" :ceremony="data" />
    <RouterLink to="/kaplica">Wyjdź z kaplicy</RouterLink>
  </GamePage>
</template>
