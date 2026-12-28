<script setup lang="ts">
import { formatNumber } from '@orodlin/shared'
import { computed, ref } from 'vue'
import { RouterLink } from 'vue-router'
import { useAction } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import { ActionButton, type Column, DataTable, PageSection } from '@/ui'
import { MARKETS, type MarketKey, ownOfferApi } from './markets'
import PriceForm from './PriceForm.vue'
import RestockForm from './RestockForm.vue'

/** Oferty gracza na jednym rynku. Chowańce sprzedaje się pojedynczo, więc do nich nic się nie dokłada. */
type OwnOffer = Outputs['market']['myOffers']['items'][number]
const props = defineProps<{ market: MarketKey; offers: OwnOffer[] }>()
const withdraw = useAction((api) => ownOfferApi(api, props.market).withdraw)

const opened = ref<{ form: 'price' | 'restock'; id: number } | null>(null)
const current = computed(() => props.offers.find((offer) => offer.id === opened.value?.id))
const columns: Column<OwnOffer>[] = [
  { key: 'label', label: 'Nazwa', sortable: true },
  { key: 'amount', label: 'Ilość', numeric: true, sortable: true },
  { key: 'price', label: 'Cena', numeric: true, sortable: true },
  { key: 'actions', label: '' },
]
</script>

<template>
  <PageSection :title="MARKETS[market].label">
    <DataTable :label="MARKETS[market].label" :columns="columns" :rows="offers" :row-key="(row) => row.id">
      <template #amount="{ row }">{{ formatNumber(row.amount) }}</template>
      <template #price="{ row }">{{ formatNumber(row.price) }}</template>
      <template #actions="{ row }">
        <div class="actions">
          <ActionButton
            variant="quiet small"
            :action="withdraw"
            :input="{ offerId: row.id }"
            :confirm="`Czy chcesz wycofać ofertę: ${row.label}?`"
          >
            Wycofaj
          </ActionButton>
          <button type="button" class="btn quiet small" @click="opened = { form: 'price', id: row.id }">Zmień cenę</button>
          <button v-if="market !== 'cores'" type="button" class="btn quiet small" @click="opened = { form: 'restock', id: row.id }">Dodaj</button>
        </div>
      </template>
    </DataTable>
    <template v-if="opened && current">
      <PriceForm v-if="opened.form === 'price' || market === 'cores'" :key="`cena-${current.id}`" :market="market" :offer="current" @close="opened = null" />
      <RestockForm v-else :key="`ilosc-${current.id}`" :market="market" :offer="current" @close="opened = null" />
    </template>
    <p><RouterLink :to="MARKETS[market].path">Idź na ten rynek</RouterLink></p>
  </PageSection>
</template>
