<script setup lang="ts">
import { ref } from 'vue'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionForm, BBCodeField, CheckField, PageSection, PlayerLink, TextField } from '@/ui'
import TribePage from './TribePage.vue'

const recipients = useGameQuery((api) => api.tribes.mailing.recipients)
const title = ref('')
const body = ref('')
const rankIds = ref<number[]>([])
const playerIds = ref<number[]>([])
const report = ref<{ player: { id: number; name: string }; delivered: boolean }[]>([])
const send = useAction((api) => api.tribes.mailing.send, {
  onSuccess: (result) => {
    report.value = result.report
    title.value = ''
    body.value = ''
  },
})
</script>

<template>
  <TribePage v-slot="{ data }" title="Listy do klanowiczów" :query="recipients">
    <ActionForm :action="send" :input="{ title, body, rankIds, playerIds }" submit="Wyślij">
      <fieldset>
        <legend>Rangi</legend>
        <CheckField v-for="rank in data.ranks" :key="rank.id" v-model="rankIds" :value="rank.id" :label="rank.name" />
      </fieldset>
      <fieldset>
        <legend>Klanowicze</legend>
        <CheckField v-for="player in data.players" :key="player.id" v-model="playerIds" :value="player.id" :label="player.name" />
        <p v-if="!data.players.length" class="muted">Nie ma tu nikogo poza tobą.</p>
      </fieldset>
      <TextField v-model="title" name="title" label="Tytuł wiadomości" :maxlength="60" />
      <BBCodeField v-model="body" name="body" label="Treść wiadomości" :maxlength="10000" />
    </ActionForm>
    <PageSection v-if="report.length" title="Raport z wysyłki">
      <ul>
        <li v-for="{ player, delivered } in report" :key="player.id">
          <PlayerLink :player="player" />: {{ delivered ? 'wysłano' : 'ten gracz nie przyjmuje od ciebie poczty' }}
        </li>
      </ul>
    </PageSection>
  </TribePage>
</template>
