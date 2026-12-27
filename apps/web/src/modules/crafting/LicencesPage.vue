<script setup lang="ts">
import { useAction, useGameQuery } from '@/lib/query'
import { ActionButton, DataTable, GamePage, ResourceAmount, RichText } from '@/ui'
import CraftTabs from './CraftTabs.vue'
import content from './content.json'

const licences = useGameQuery((api) => api.crafting.sawmill.licences)
const buy = useAction((api) => api.crafting.sawmill.buyLicence)
</script>

<template>
  <GamePage v-slot="{ data }" title="Licencje na wyrąb" :query="licences">
    <CraftTabs workshop="sawmill" />
    <RichText :source="content.sawmill.licences" />
    <DataTable
      label="Licencje"
      :columns="[
        { key: 'name', label: 'Licencja' },
        { key: 'tree', label: 'Pozwala na wyrąb' },
        { key: 'price', label: 'Cena' },
        { key: 'buy', label: '' },
      ]"
      :rows="data"
      :row-key="(licence) => licence.name"
    >
      <template #price="{ row }">
        <ResourceAmount resource="gold" :amount="row.gold" />
        <template v-if="row.mithril">, <ResourceAmount resource="mithril" :amount="row.mithril" /></template>
      </template>
      <template #buy="{ row }">
        <ActionButton v-if="row.state === 'next'" variant="quiet small" :action="buy">Kup</ActionButton>
        <span v-else class="muted">
          {{ row.state === 'owned' ? 'Masz już tę licencję' : 'Najpierw kup poprzednią' }}
        </span>
      </template>
    </DataTable>
  </GamePage>
</template>
