<script setup lang="ts">
import { formatNumber } from '@orodlin/shared'
import { computed, ref } from 'vue'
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
  RichText,
  TextField,
} from '@/ui'

type Prisoner = Outputs['admin']['discipline']['prisoners'][number]
const { me, can } = useMe()
const prisoners = useGameQuery((api) => api.admin.discipline.prisoners)
const imprison = useAction((api) => api.admin.discipline.imprison)
const release = useAction((api) => api.admin.discipline.release)

const empty = () => ({
  playerId: null as number | null,
  days: 1 as number | null,
  bail: 1000 as number | null,
  reason: '',
})
const form = ref(empty())
const confirm = computed(() => {
  if (form.value.playerId !== me.value?.id) return undefined
  return me.value?.gender === 'female'
    ? 'Jesteś pewna, że chcesz się wrzucić do lochu?'
    : 'Jesteś pewien, że chcesz się wrzucić do lochu?'
})
const columns = computed<Column<Prisoner>[]>(() => [
  { key: 'player', label: 'Więzień', value: (row) => row.player.name, sortable: true },
  { key: 'verdict', label: 'Przyczyna' },
  { key: 'duration', label: 'Resety', numeric: true, sortable: true },
  { key: 'bail', label: 'Kaucja', numeric: true, sortable: true },
  ...(can('adminStuff') ? [{ key: 'actions', label: 'Akcje' }] : []),
])
</script>

<template>
  <GamePage v-slot="{ data }" title="Więźniowie" :query="prisoners">
    <PageSection title="Wyślij gracza do więzienia">
      <ActionForm :action="imprison" :input="form" :confirm="confirm" submit="Dodaj" @done="form = empty()">
        <PlayerField v-model="form.playerId" name="playerId" label="Gracz" />
        <AmountField v-model="form.days" name="days" label="Czas (w dniach)" />
        <AmountField v-model="form.bail" name="bail" label="Kaucja" hint="Za tyle można wykupić więźnia; przy zerze uwolni go każdy za darmo" />
        <TextField v-model="form.reason" name="reason" label="Przyczyna" :maxlength="250" />
      </ActionForm>
    </PageSection>
    <PageSection title="Siedzą w lochach">
      <DataTable label="Więźniowie" :columns="columns" :rows="data" :row-key="(row) => row.player.id" empty="Lochy są puste.">
        <template #player="{ row }"><PlayerLink :player="row.player" /></template>
        <template #verdict="{ row }"><RichText :source="row.verdict" /></template>
        <template #bail="{ row }">{{ formatNumber(row.bail) }}</template>
        <template #actions="{ row }">
          <ActionButton :action="release" :input="{ playerId: row.player.id }" variant="quiet small">Uwolnij</ActionButton>
        </template>
      </DataTable>
    </PageSection>
  </GamePage>
</template>
