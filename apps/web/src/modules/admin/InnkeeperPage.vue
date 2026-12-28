<script setup lang="ts">
import { ref } from 'vue'
import { useMe } from '@/lib/me'
import { useAction, useGameQuery } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import {
  ActionButton,
  ActionForm,
  AmountField,
  type Column,
  DataTable,
  GamePage,
  PageSection,
  PlayerField,
  PlayerLink,
  TextField,
} from '@/ui'
import TavernArchive from './TavernArchive.vue'

type Ban = Outputs['admin']['discipline']['chatBans'][number]
const { can } = useMe()
const bans = useGameQuery((api) => api.admin.discipline.chatBans)
const ban = useAction((api) => api.admin.discipline.banFromChat)
const unban = useAction((api) => api.admin.discipline.unbanFromChat)
const clear = useAction((api) => api.admin.discipline.clearTavern)

const empty = () => ({ playerId: null as number | null, days: 1 as number | null, reason: '' })
const form = ref(empty())
const ROOMS: Record<string, string> = { izba: 'Główna izba', piwnica: 'Piwnica' }
const columns: Column<Ban>[] = [
  { key: 'player', label: 'Gracz', value: (row) => row.player.name },
  {
    key: 'room',
    label: 'Gdzie',
    value: (row) => (row.room === null ? 'Wszędzie' : (ROOMS[row.room] ?? row.room)),
  },
  { key: 'resets', label: 'Resety', numeric: true },
  { key: 'reason', label: 'Przyczyna' },
  { key: 'bannedBy', label: 'Kto zablokował', value: (row) => row.bannedBy?.name ?? '' },
  { key: 'actions', label: 'Akcje' },
]
</script>

<template>
  <GamePage v-slot="{ data }" title="Panel Karczmarza" :query="bans">
    <p>Witaj w Panelu Karczmarza. Co chcesz zrobić?</p>
    <PageSection title="Zablokuj wiadomości od gracza na czacie">
      <ActionForm :action="ban" :input="form" submit="Zablokuj" @done="form = empty()">
        <PlayerField v-model="form.playerId" name="playerId" label="Gracz" />
        <AmountField v-model="form.days" name="days" label="Na ile dni" />
        <TextField v-model="form.reason" name="reason" label="Przyczyna" :maxlength="250" />
      </ActionForm>
    </PageSection>
    <PageSection title="Zablokowani">
      <DataTable label="Zablokowani" :columns="columns" :rows="data" :row-key="(row) => row.id" empty="Nikt nie ma zakazu wstępu do karczmy.">
        <template #player="{ row }"><PlayerLink :player="row.player" /></template>
        <template #bannedBy="{ row }"><PlayerLink v-if="row.bannedBy" :player="row.bannedBy" /></template>
        <template #actions="{ row }">
          <ActionButton :action="unban" :input="{ playerId: row.player.id }" variant="quiet small">Odblokuj</ActionButton>
        </template>
      </DataTable>
    </PageSection>
    <PageSection v-if="can('adminStuff') || can('princeStuff')" title="Porządki">
      <p>Z obu izb karczmy znikną wszystkie rozmowy, także z archiwum.</p>
      <ActionButton :action="clear" :input="undefined" variant="danger" confirm="Na pewno chcesz wyczyścić karczmę?">Wyczyść karczmę</ActionButton>
    </PageSection>
    <TavernArchive v-if="can('innkeeperStuff')" id="archiwum" />
  </GamePage>
</template>
