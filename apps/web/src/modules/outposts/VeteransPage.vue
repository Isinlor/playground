<script setup lang="ts">
import { formatNumber, VETERAN_PRICE, VETERAN_SLOT_KEYS, VETERAN_SLOTS } from '@orodlin/shared'
import { ref } from 'vue'
import { useAction, useGameQuery } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import { DataTable, GamePage, PageSection, RichText } from '@/ui'
import content from './content.json'
import OutpostTabs from './OutpostTabs.vue'
import VeteranForm from './VeteranForm.vue'

type Veteran = Outputs['outposts']['veterans']['veterans'][number]
const quarters = useGameQuery((api) => api.outposts.veterans)
const add = useAction((api) => api.outposts.addVeteran)
const edit = useAction((api) => api.outposts.editVeteran)
const edited = ref<Veteran | null>(null)
const gearOf = (veteran: Veteran) =>
  VETERAN_SLOT_KEYS.flatMap((slot) => {
    const piece = veteran.gear[slot]
    return piece ? [`${VETERAN_SLOTS[slot].label.toLowerCase()}: ${piece.name} (+${piece.power})`] : []
  }).join(', ') || 'brak'
</script>

<template>
  <GamePage v-slot="{ data }" title="Kwatery" :query="quarters">
    <OutpostTabs />
    <RichText :source="content.veterans" />
    <p>
      Wolnych Kwater Weteranów: <strong>{{ Math.max(0, data.barracks - data.veterans.length) }}</strong>, złota w
      strażnicy: <strong>{{ formatNumber(data.gold) }}</strong>.
    </p>
    <PageSection title="Lista weteranów">
      <DataTable
        label="Lista weteranów"
        :columns="[
          { key: 'name', label: 'Imię', sortable: true },
          { key: 'attack', label: 'Atak', numeric: true, sortable: true },
          { key: 'defence', label: 'Obrona', numeric: true, sortable: true },
          { key: 'gear', label: 'Ekwipunek', value: gearOf },
          { key: 'edit', label: '' },
        ]"
        :rows="data.veterans"
        :row-key="(veteran) => veteran.id"
        empty="Nie posiadasz żadnych Weteranów."
      >
        <template #edit="{ row }">
          <button type="button" class="btn quiet small" @click="edited = row">Edytuj</button>
        </template>
      </DataTable>
    </PageSection>
    <PageSection v-if="edited" :title="`Ekwipunek: ${edited.name}`">
      <p class="muted">Uwaga, usunięty ekwipunek przepada bezpowrotnie!</p>
      <VeteranForm
        :key="edited.id"
        :action="edit"
        submit="Zapisz zmiany"
        :veteran="edited"
        :backpack="data.backpack"
        @done="edited = null"
      >
        <button type="button" class="btn quiet" @click="edited = null">Anuluj</button>
      </VeteranForm>
    </PageSection>
    <PageSection v-else title="Nowy weteran">
      <p class="muted">Rekrutacja kosztuje {{ formatNumber(VETERAN_PRICE) }} sztuk złota ze skarbca strażnicy.</p>
      <VeteranForm :action="add" submit="Zwerbuj" :backpack="data.backpack" />
    </PageSection>
  </GamePage>
</template>
