<script setup lang="ts">
import { computed, ref } from 'vue'
import { formatDateTime } from '@/lib/dates'
import { useMe } from '@/lib/me'
import { useAction, useGameQuery } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import { ActionButton, type Column, DataTable, PageSection, PlayerLink, RichText, SelectField } from '@/ui'

type Requests = Outputs['admin']['verifications']
type Request = Requests['pending'][number]
const { me } = useMe()
const requests = useGameQuery((api) => api.admin.verifications)
const take = useAction((api) => api.admin.takeVerification)
const drop = useAction((api) => api.admin.dropVerification)

const LISTS: { value: keyof Requests; label: string }[] = [
  { value: 'pending', label: 'Oczekujące' },
  { value: 'accepted', label: 'Zaakceptowane' },
  { value: 'rejected', label: 'Odrzucone' },
]
const list = ref<keyof Requests>('pending')
const rows = computed(() => requests.data.value?.[list.value] ?? [])
const columns = computed<Column<Request>[]>(() => [
  { key: 'player', label: 'Gracz', value: (row) => row.player.name, sortable: true },
  { key: 'createdAt', label: 'Data zgłoszenia', sortable: true },
  { key: 'verifier', label: 'Rozpatruje', value: (row) => row.verifier?.name ?? '' },
  list.value === 'pending' ? { key: 'actions', label: 'Akcje' } : { key: 'comment', label: 'Komentarz' },
])
</script>

<template>
  <PageSection title="Zgłoszenia na graczy fabularnych">
    <p>
      W tym miejscu masz możliwość przejrzeć zgłoszenia oczekujące na weryfikację fabularną bądź listy z rozpatrzonymi
      wcześniej zgłoszeniami. Możesz przypisać zgłoszenie do siebie, jeśli jest wolne. Decyzję podejmiesz na profilu
      postaci.
    </p>
    <div class="form"><SelectField v-model="list" label="Lista zgłoszeń" :options="LISTS" /></div>
    <DataTable label="Zgłoszenia" :columns="columns" :rows="rows" :row-key="(row) => row.id" empty="Brak zgłoszeń na tej liście.">
      <template #player="{ row }"><PlayerLink :player="row.player" /></template>
      <template #createdAt="{ row }">{{ formatDateTime(row.createdAt) }}</template>
      <template #verifier="{ row }">
        <PlayerLink v-if="row.verifier" :player="row.verifier" />
        <span v-else class="muted">nikt</span>
      </template>
      <template #comment="{ row }"><RichText :source="row.comment" /></template>
      <template #actions="{ row }">
        <ActionButton v-if="!row.verifier" :action="take" :input="{ id: row.id }" variant="small">Przejmij</ActionButton>
        <ActionButton v-else-if="row.verifier.id === me?.id" :action="drop" :input="{ id: row.id }" variant="quiet small">
          Zrezygnuj
        </ActionButton>
      </template>
    </DataTable>
  </PageSection>
</template>
