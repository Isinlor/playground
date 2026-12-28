<script setup lang="ts">
import { formatNumber } from '@orodlin/shared'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionButton, DataTable, GamePage, PlayerLink } from '@/ui'
import HouseTabs from './HouseTabs.vue'

const offers = useGameQuery((api) => api.houses.offers)
const buy = useAction((api) => api.houses.buyHouse)
const withdraw = useAction((api) => api.houses.withdrawOffer)
</script>

<template>
  <GamePage v-slot="{ data }" title="Domy na sprzedaż" :query="offers">
    <HouseTabs />
    <DataTable
      label="Domy na sprzedaż"
      :columns="[
        { key: 'id', label: 'Numer', numeric: true, sortable: true },
        { key: 'seller', label: 'Sprzedający', value: (house) => house.seller.name, sortable: true },
        { key: 'name', label: 'Nazwa domu', sortable: true },
        { key: 'rooms', label: 'Rozmiar', numeric: true, sortable: true },
        { key: 'lands', label: 'Ziemia', numeric: true, sortable: true },
        { key: 'type', label: 'Typ', sortable: true },
        { key: 'price', label: 'Cena', numeric: true, sortable: true },
        { key: 'actions', label: '' },
      ]"
      :rows="data.offers"
      :row-key="(house) => house.id"
      empty="Nikt nie sprzedaje teraz domu."
    >
      <template #seller="{ row }"><PlayerLink :player="row.seller" /></template>
      <template #price="{ row }">{{ formatNumber(row.price) }}</template>
      <template #actions="{ row }">
        <ActionButton v-if="row.mine" variant="quiet small" :action="withdraw" :input="{ id: row.id }">
          Wycofaj
        </ActionButton>
        <ActionButton
          v-else-if="!data.hasHome"
          variant="small"
          :action="buy"
          :input="{ id: row.id }"
          :confirm="`Czy na pewno chcesz kupić ten dom za ${formatNumber(row.price)} sztuk złota?`"
        >
          Kup
        </ActionButton>
      </template>
    </DataTable>
    <p v-if="data.hasHome" class="muted">Masz już dom w tym mieście, więc nie możesz kupić kolejnego.</p>
  </GamePage>
</template>
