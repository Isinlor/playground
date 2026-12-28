<script setup lang="ts">
import { formatNumber } from '@orodlin/shared'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionButton, DataTable, GamePage, PageSection, RichText } from '@/ui'
import content from './content.json'
import OutpostTabs from './OutpostTabs.vue'

const lairs = useGameQuery((api) => api.outposts.beasts)
const add = useAction((api) => api.outposts.addBeast)
const remove = useAction((api) => api.outposts.removeBeast)
const STATS = [
  { key: 'name', label: 'Imię', sortable: true },
  { key: 'attack', label: 'Atak', numeric: true, sortable: true },
  { key: 'defence', label: 'Obrona', numeric: true, sortable: true },
  { key: 'morale', label: 'Wzrost morale wroga po śmierci', numeric: true, sortable: true },
]
</script>

<template>
  <GamePage v-slot="{ data }" title="Legowiska" :query="lairs">
    <OutpostTabs />
    <RichText :source="content.beasts" />
    <p>
      Wolnych Legowisk Bestii: <strong>{{ Math.max(0, data.lairs - data.beasts.length) }}</strong>, złota w strażnicy:
      <strong>{{ formatNumber(data.gold) }}</strong>.
    </p>
    <PageSection title="Bestie w strażnicy">
      <DataTable
        label="Bestie w strażnicy"
        :columns="[...STATS, { key: 'remove', label: '' }]"
        :rows="data.beasts"
        :row-key="(beast) => beast.id"
        empty="Nie posiadasz żadnych Bestii w strażnicy."
      >
        <template #remove="{ row }">
          <ActionButton
            :action="remove"
            :input="{ beastId: row.id }"
            variant="danger small"
            :confirm="`Odesłać na polanę: ${row.name}? Koszt szkolenia przepadnie.`"
          >
            Wyrzuć
          </ActionButton>
        </template>
      </DataTable>
    </PageSection>
    <PageSection title="Chowańce na polanie">
      <DataTable
        label="Chowańce na polanie"
        :columns="[...STATS, { key: 'price', label: 'Koszt', numeric: true, sortable: true }, { key: 'add', label: '' }]"
        :rows="data.cores"
        :row-key="(core) => core.id"
        empty="Nie posiadasz żadnych Chowańców."
      >
        <template #name="{ row }">
          {{ row.name }} <span v-if="row.onSale" class="muted">(na rynku)</span>
        </template>
        <template #price="{ row }">{{ formatNumber(row.price) }}</template>
        <template #add="{ row }">
          <ActionButton :action="add" :input="{ coreId: row.id }" variant="small">Dodaj</ActionButton>
        </template>
      </DataTable>
    </PageSection>
  </GamePage>
</template>
