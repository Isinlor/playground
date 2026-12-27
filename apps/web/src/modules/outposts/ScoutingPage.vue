<script setup lang="ts">
import { reactive, ref } from 'vue'
import { RouterLink } from 'vue-router'
import { useGameQuery } from '@/lib/query'
import { toApiError } from '@/lib/trpc'
import {
  AmountField,
  CheckField,
  DataTable,
  GamePage,
  PageSection,
  PlayerField,
  PlayerLink,
  RichText,
  TextField,
} from '@/ui'
import content from './content.json'
import OutpostTabs from './OutpostTabs.vue'

const filters = reactive({
  from: null as number | null,
  to: null as number | null,
  ownerId: null as number | null,
  tribe: '',
  onlyAvailable: false,
  skipMyTribe: false,
})
const applied = ref({})
const scouting = useGameQuery((api) => api.outposts.scouting, applied)
function search() {
  const { from, to, ownerId, ...rest } = filters
  applied.value = {
    ...rest,
    ...(from ? { from } : {}),
    ...(to ? { to } : {}),
    ...(ownerId ? { ownerId } : {}),
  }
}
</script>

<template>
  <GamePage title="Wywiad">
    <OutpostTabs />
    <RichText :source="content.scouting" />
    <form class="form" @submit.prevent="search">
      <div class="actions">
        <AmountField v-model="filters.from" label="Rozmiar od" />
        <AmountField v-model="filters.to" label="Rozmiar do" :max="scouting.data.value?.largest" />
      </div>
      <PlayerField v-model="filters.ownerId" label="Właściciel" />
      <TextField v-model="filters.tribe" label="Nazwa klanu" type="search" :maxlength="100" />
      <CheckField v-model="filters.onlyAvailable" label="Ogranicz wyniki do takich, jakie mogę zaatakować" />
      <CheckField v-model="filters.skipMyTribe" label="Pomiń strażnice członków mojego klanu" />
      <div class="actions"><button type="submit" class="btn">Szukaj</button></div>
    </form>
    <PageSection title="Strażnice">
      <p v-if="scouting.error.value" role="alert">{{ toApiError(scouting.error.value).message }}</p>
      <p v-else-if="!scouting.data.value" class="empty" role="status">Wczytywanie…</p>
      <DataTable
        v-else
        label="Strażnice"
        :columns="[
          { key: 'size', label: 'Rozmiar strażnicy', numeric: true, sortable: true },
          { key: 'owner', label: 'Właściciel', value: (row) => row.owner.name, sortable: true },
          { key: 'tribe', label: 'Klan', value: (row) => row.tribe?.name ?? '', sortable: true },
          { key: 'attack', label: 'Atakować?', value: () => null },
        ]"
        :rows="scouting.data.value.outposts"
        :row-key="(row) => row.owner.id"
        empty="Brak pasujących strażnic, spróbuj zmienić kryteria wyszukiwania."
      >
        <template #owner="{ row }"><PlayerLink :player="row.owner" /> (ID: {{ row.owner.id }})</template>
        <template #tribe="{ row }">
          <RouterLink v-if="row.tribe" :to="`/klany/${row.tribe.id}`">{{ row.tribe.name }}</RouterLink>
        </template>
        <template #attack="{ row }">
          <RouterLink v-if="row.canAttack" :to="`/straznica/sztab?cel=${row.owner.id}`">Atakuj</RouterLink>
        </template>
      </DataTable>
    </PageSection>
  </GamePage>
</template>
