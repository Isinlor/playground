<script setup lang="ts">
import { ref } from 'vue'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionButton, ActionForm, GamePage, PageSection, PlayerField, PlayerLink } from '@/ui'

const banned = useGameQuery((api) => api.admin.discipline.mailBans)
const ban = useAction((api) => api.admin.discipline.banFromMail)
const unban = useAction((api) => api.admin.discipline.unbanFromMail)
const playerId = ref<number | null>(null)
</script>

<template>
  <GamePage v-slot="{ data }" title="Blokada poczty" :query="banned">
    <PageSection title="Zablokuj wiadomości od gracza na poczcie">
      <ActionForm :action="ban" :input="{ playerId }" submit="Zablokuj" inline @done="playerId = null">
        <PlayerField v-model="playerId" name="playerId" label="Gracz" />
      </ActionForm>
    </PageSection>
    <PageSection title="Zablokowani">
      <ul v-if="data.length" class="plain stack" aria-label="Zablokowani">
        <li v-for="player in data" :key="player.id" class="actions">
          <PlayerLink :player="player" />
          <ActionButton :action="unban" :input="{ playerId: player.id }" variant="quiet small">Odblokuj</ActionButton>
        </li>
      </ul>
      <p v-else class="empty">Wszyscy mogą wysyłać wiadomości.</p>
    </PageSection>
  </GamePage>
</template>
