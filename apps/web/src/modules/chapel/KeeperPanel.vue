<script setup lang="ts">
import { ref } from 'vue'
import { useAction } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import {
  ActionButton,
  ActionForm,
  AmountField,
  PageSection,
  PlayerField,
  PlayerLink,
  SelectField,
  TextAreaField,
  TextField,
} from '@/ui'

/** Narzędzia kapłana i karczmarzy, którzy pilnują porządku w kaplicy. */
defineProps<{ ceremony: Outputs['chapel']['ceremony'] }>()
const marry = useAction((api) => api.chapel.marry)
const invite = useAction((api) => api.chapel.invite)
const dismiss = useAction((api) => api.chapel.dismiss)
const ban = useAction((api) => api.chapel.ban)
const unban = useAction((api) => api.chapel.unban)
const speak = useAction((api) => api.chapel.speak)

const ROOMS = [
  { value: 'inside', label: 'Kaplica' },
  { value: 'outside', label: 'Przed kaplicą' },
] as const
const guest = ref<number | null>(null)
const troublemaker = ref<{ playerId: number | null; resets: number | null; reason: string }>({
  playerId: null,
  resets: 1,
  reason: '',
})
const line = ref<{ room: 'inside' | 'outside' | null; voice: string; body: string }>({
  room: 'inside',
  voice: '',
  body: '',
})
</script>

<template>
  <div class="columns">
    <PageSection v-if="ceremony.isPriest" title="Kapłan">
      <p v-if="!ceremony.couple.marriedAt">
        <ActionButton :action="marry" confirm="Czy udzielić ślubu tej parze?">Udziel ślubu</ActionButton>
      </p>
      <ActionForm :action="invite" :input="{ playerId: guest }" submit="Zaproś do kaplicy" @done="guest = null">
        <PlayerField v-model="guest" name="playerId" label="Kogo zaprosić" />
      </ActionForm>
      <ul v-if="ceremony.invited.length" aria-label="Zaproszeni">
        <li v-for="player in ceremony.invited" :key="player.id">
          <PlayerLink :player="player" />
          <ActionButton :action="dismiss" :input="{ playerId: player.id }" variant="danger small">Odbierz głos</ActionButton>
        </li>
      </ul>
    </PageSection>
    <PageSection title="Porządek przed kaplicą">
      <ActionForm
        :action="ban"
        :input="troublemaker"
        submit="Wyrzuć"
        variant="danger"
        @done="troublemaker = { playerId: null, resets: 1, reason: '' }"
      >
        <PlayerField v-model="troublemaker.playerId" name="playerId" label="Kogo wyrzucić" />
        <AmountField v-model="troublemaker.resets" name="resets" label="Na ile resetów" />
        <TextField v-model="troublemaker.reason" name="reason" label="Powód" :maxlength="200" />
      </ActionForm>
      <ul v-if="ceremony.banned.length" aria-label="Wyrzuceni">
        <li v-for="player in ceremony.banned" :key="player.id">
          <PlayerLink :player="player" /> (resetów: {{ player.resets }})
          <ActionButton :action="unban" :input="{ playerId: player.id }" variant="quiet small">Zdejmij zakaz</ActionButton>
        </li>
      </ul>
    </PageSection>
    <PageSection title="Głos postaci">
      <ActionForm :action="speak" :input="line" submit="Przemów" @done="line.body = ''">
        <SelectField v-model="line.room" name="room" label="Gdzie" :options="ROOMS" />
        <TextField v-model="line.voice" name="voice" label="Imię postaci" :maxlength="40" />
        <TextAreaField v-model="line.body" name="body" label="Co mówi" :rows="2" :maxlength="1000" />
      </ActionForm>
    </PageSection>
  </div>
</template>
