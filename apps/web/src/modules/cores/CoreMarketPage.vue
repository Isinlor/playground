<script setup lang="ts">
import { formatDecimal, formatNumber } from '@orodlin/shared'
import { computed, ref } from 'vue'
import { RouterLink, useRoute } from 'vue-router'
import { useAction, useGameQuery } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import {
  ActionButton,
  ActionForm,
  AmountField,
  type Column,
  DataTable,
  FilterForm,
  GamePage,
  PageNav,
  PageSection,
  PlayerField,
  PlayerLink,
  SelectField,
  useListing,
} from '@/ui'
import { type Core, coreLabel, coreOption, GENDERS } from './labels'

type Offer = Outputs['cores']['market']['list']['offers'][number]
/** Targowisko odsyła tu do ofert wybranego gracza. */
const wantedSeller = Number(useRoute().query.sprzedawca)
const listing = useListing(
  'species',
  () => ({
    speciesId: null as number | null,
    sellerId: null as number | null,
    gender: null as Core['gender'] | null,
    minAttack: null as number | null,
    minDefence: null as number | null,
    minSpeed: null as number | null,
    minHp: null as number | null,
  }),
  wantedSeller ? { sellerId: wantedSeller } : {},
)
const market = useGameQuery(
  (api) => api.cores.market.list,
  () => listing.input,
  { keepPrevious: true },
)
const options = useGameQuery((api) => api.cores.market.options)

const buy = useAction((api) => api.cores.market.buy)
const withdraw = useAction((api) => api.cores.market.withdraw)
const withdrawAll = useAction((api) => api.cores.market.withdrawAll)
const assassinate = useAction((api) => api.cores.market.assassinate)
const changePrice = useAction((api) => api.cores.market.changePrice, {
  onSuccess: () => (repriced.value = null),
})
const offer = useAction((api) => api.cores.market.offer, {
  onSuccess: () => {
    offered.value = null
    price.value = null
  },
})
const offered = ref<number | null>(null)
const price = ref<number | null>(null)
/** Własna oferta, której cenę gracz właśnie zmienia. */
const repriced = ref<{ coreId: number; label: string; price: number | null } | null>(null)

const anySpecies = { value: null, label: 'Wszystkie' }
const speciesOptions = computed(() => [
  anySpecies,
  ...(options.data.value?.species.map(({ id, name }) => ({ value: id, label: name })) ?? []),
])
const genderOptions = [
  { value: null, label: 'Dowolna' },
  { value: 'male' as const, label: GENDERS.male },
  { value: 'female' as const, label: GENDERS.female },
]
const columns: Column<Offer>[] = [
  { key: 'species', label: 'Gatunek', value: coreLabel, sortable: true },
  { key: 'attack', label: 'Atak', numeric: true, sortable: true },
  { key: 'defence', label: 'Obrona', numeric: true, sortable: true },
  { key: 'speed', label: 'Szybkość', numeric: true, sortable: true },
  { key: 'maxHp', label: 'Życie', numeric: true, sortable: true },
  { key: 'gender', label: 'Płeć', value: (core) => GENDERS[core.gender], sortable: true },
  { key: 'seller', label: 'Sprzedający', value: (core) => core.seller.name },
  { key: 'price', label: 'Cena', numeric: true, sortable: true },
  { key: 'actions', label: '' },
]
</script>

<template>
  <GamePage v-slot="{ data }" title="Rynek Chowańców" :query="market">
    <PageSection title="Szukaj ofert">
      <FilterForm :listing="listing">
        <SelectField v-model="listing.filters.speciesId" label="Gatunek" :options="speciesOptions" />
        <SelectField v-model="listing.filters.gender" label="Płeć" :options="genderOptions" />
        <AmountField v-model="listing.filters.minAttack" label="Min. atak" />
        <AmountField v-model="listing.filters.minDefence" label="Min. obrona" />
        <AmountField v-model="listing.filters.minSpeed" label="Min. szybkość" />
        <AmountField v-model="listing.filters.minHp" label="Min. punkty życia" />
        <PlayerField v-model="listing.filters.sellerId" label="Sprzedający" />
      </FilterForm>
    </PageSection>
    <PageSection title="Oferty">
      <p>Znalezione oferty: {{ formatNumber(data.total) }}</p>
      <DataTable
        v-model:sort="listing.sort"
        remote
        label="Oferty"
        :columns="columns"
        :rows="data.offers"
        :row-key="(core) => core.id"
        empty="Nie ma takich ofert."
      >
        <template #species="{ row }">
          <RouterLink :to="`/chowance/gatunki/${row.speciesId}`">{{ coreLabel(row) }}</RouterLink>
        </template>
        <template #attack="{ row }">{{ formatDecimal(row.attack) }}</template>
        <template #defence="{ row }">{{ formatDecimal(row.defence) }}</template>
        <template #speed="{ row }">{{ formatDecimal(row.speed) }}</template>
        <template #maxHp="{ row }">{{ formatDecimal(row.maxHp) }}</template>
        <template #seller="{ row }"><strong v-if="row.mine">Twoja oferta</strong><PlayerLink v-else :player="row.seller" /></template>
        <template #price="{ row }">{{ formatNumber(row.price) }}</template>
        <template #actions="{ row }">
          <div class="actions">
            <template v-if="row.mine">
              <ActionButton variant="quiet small" :action="withdraw" :input="{ coreId: row.id }">Wycofaj</ActionButton>
              <button type="button" class="btn quiet small" @click="repriced = { coreId: row.id, label: coreLabel(row), price: row.price }">
                Zmień cenę
              </button>
            </template>
            <template v-else>
              <ActionButton
                variant="small"
                :action="buy"
                :input="{ coreId: row.id, price: row.price }"
                :confirm="`Kupić chowańca ${coreLabel(row)} za ${formatNumber(row.price)} sztuk złota?`"
              >
                Kup
              </ActionButton>
              <ActionButton
                v-if="row.assassination"
                variant="danger small"
                :action="assassinate"
                :input="{ coreId: row.id }"
                :confirm="`Czy na pewno chcesz dokonać skrytobójstwa? Szansa: ${row.assassination.chance}.`"
              >
                Zabij
              </ActionButton>
            </template>
          </div>
        </template>
      </DataTable>
      <PageNav :model-value="data.page" :pages="data.pages" label="Strony ofert" @update:model-value="listing.page = $event" />
      <ActionForm v-if="repriced" inline :action="changePrice" :input="{ coreId: repriced.coreId, price: repriced.price }" submit="Zapisz cenę">
        <AmountField v-model="repriced.price" name="price" :label="`Nowa cena: ${repriced.label}`" />
        <template #extra><button type="button" class="btn quiet" @click="repriced = null">Anuluj</button></template>
      </ActionForm>
    </PageSection>
    <PageSection title="Twoje oferty">
      <p v-if="!options.data.value?.sellable.length" class="empty">Nie masz odpoczywających chowańców, które można by wystawić.</p>
      <ActionForm v-else :action="offer" :input="{ coreId: offered, price }" submit="Dodaj ofertę">
        <SelectField v-model="offered" name="coreId" label="Chowaniec" placeholder="Wybierz…" :options="options.data.value.sellable.map(coreOption)" />
        <AmountField v-model="price" name="price" label="Cena" />
      </ActionForm>
      <ActionButton variant="danger" :action="withdrawAll" confirm="Czy na pewno chcesz wycofać wszystkie swoje oferty?">
        Wycofaj wszystkie swoje oferty
      </ActionButton>
    </PageSection>
  </GamePage>
</template>
