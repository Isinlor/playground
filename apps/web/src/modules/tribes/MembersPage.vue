<script setup lang="ts">
import { CLASS_LABELS, RACE_LABELS } from '@orodlin/shared'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionButton, DataTable, PageSection, PlayerLink } from '@/ui'
import RankSelect from './RankSelect.vue'
import TribePage from './TribePage.vue'

const list = useGameQuery((api) => api.tribes.members.list)
const accept = useAction((api) => api.tribes.members.accept)
const refuse = useAction((api) => api.tribes.members.refuse)
const remove = useAction((api) => api.tribes.members.remove)
type Row = NonNullable<typeof list.data.value>['members'][number]
const PERSON = [
  { key: 'name', label: 'Imię', value: (row: Row) => row.player.name, sortable: true },
  {
    key: 'race',
    label: 'Rasa',
    value: (row: Row) => (row.race ? RACE_LABELS[row.race] : ''),
    sortable: true,
  },
  {
    key: 'class',
    label: 'Klasa',
    value: (row: Row) => (row.class ? CLASS_LABELS[row.class] : ''),
    sortable: true,
  },
  { key: 'level', label: 'Poziom', numeric: true, sortable: true },
]
</script>

<template>
  <TribePage v-slot="{ data }" title="Członkowie klanu" :query="list">
    <PageSection title="Podania">
      <DataTable
        label="Podania"
        :columns="[
          ...PERSON,
          { key: 'petition', label: 'Treść podania' },
          ...(data.can.membersAdd ? [{ key: 'settle', label: '', value: () => null }] : []),
        ]"
        :rows="data.petitions"
        :row-key="(row) => row.id"
        empty="Nikt nie czeka na przyjęcie do klanu."
      >
        <template #name="{ row }"><PlayerLink :player="row.player" /></template>
        <template #settle="{ row }">
          <div class="actions">
            <ActionButton :action="accept" :input="{ playerId: row.id }" variant="small">Przyjmij</ActionButton>
            <ActionButton :action="refuse" :input="{ playerId: row.id }" variant="danger small">Odrzuć</ActionButton>
          </div>
        </template>
      </DataTable>
    </PageSection>
    <PageSection title="Klanowicze">
      <DataTable
        label="Klanowicze"
        :columns="[
          ...PERSON,
          { key: 'rank', label: 'Ranga', value: (row) => row.rank ?? '', sortable: true },
          ...(data.can.membersDelete ? [{ key: 'remove', label: '', value: () => null }] : []),
        ]"
        :rows="data.members"
        :row-key="(row) => row.id"
      >
        <template #name="{ row }"><PlayerLink :player="row.player" /></template>
        <template #rank="{ row }">
          <RankSelect v-if="data.can.rankSet" :player="row.player" :rank-id="row.rankId" :ranks="data.ranks" />
          <template v-else>{{ row.rank }}</template>
        </template>
        <template #remove="{ row }">
          <ActionButton
            v-if="row.id !== data.ownerId"
            :action="remove"
            :input="{ playerId: row.id }"
            variant="danger small"
            :confirm="`Usunąć gracza ${row.player.name} z klanu?`"
          >
            Usuń
          </ActionButton>
        </template>
      </DataTable>
    </PageSection>
  </TribePage>
</template>
