<script setup lang="ts">
import { formatDecimal, formatNumber, type ItemType, PLACES } from '@orodlin/shared'
import { computed, ref, watch } from 'vue'
import { useAction, useGameQuery } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import {
  ActionButton,
  AmountField,
  DataTable,
  GamePage,
  ItemName,
  PageSection,
  RichText,
  SelectField,
} from '@/ui'
import content from './content.json'

/** Wspólna strona zbrojmistrza, płatnerza i fleczera. */
const props = defineProps<{ shop: 'weapons' | 'armor' | 'bows' }>()

type Shop = Outputs['equipment']['shop']
const SECTIONS: Record<typeof props.shop, { type: ItemType; title: string }[]> = {
  weapons: [{ type: 'weapon', title: 'Broń' }],
  armor: [
    { type: 'armor', title: 'Zbroje' },
    { type: 'helmet', title: 'Hełmy' },
    { type: 'legs', title: 'Nagolenniki' },
    { type: 'shield', title: 'Tarcze' },
  ],
  bows: [
    { type: 'bow', title: 'Łuki' },
    { type: 'arrows', title: 'Strzały' },
  ],
}

const stock = useGameQuery(
  (api) => api.equipment.shop,
  () => ({ shop: props.shop }),
)
const buy = useAction((api) => api.equipment.buy)
const buyArrows = useAction((api) => api.equipment.buyArrows)
const steal = useAction((api) => api.equipment.steal)

const amount = ref<number | null>(1)
const unit = ref<'quiver' | 'arrow' | null>('quiver')
const type = ref<ItemType>(SECTIONS[props.shop][0]!.type)
watch(
  () => props.shop,
  (shop) => (type.value = SECTIONS[shop][0]!.type),
)
const section = computed(
  () => SECTIONS[props.shop].find((candidate) => candidate.type === type.value) ?? SECTIONS[props.shop][0]!,
)

function intro(data: Shop): string {
  if (props.shop !== 'bows') return content.shops[props.shop]
  if (data.town === 'ardulith') return content.shops.bows.ardulith
  const [before, after] = content.shops.bows.altara
  return `${before} ${data.archer ?? 'ktoś bardzo sławny'}${after}`
}
const price = (item: Shop['items'][number]) =>
  unit.value === 'arrow' && item.arrowPrice !== null ? item.arrowPrice : item.value
</script>

<template>
  <GamePage v-slot="{ data }" :title="PLACES[shop].label" :query="stock">
    <RichText :source="intro(data)" />
    <div v-if="SECTIONS[shop].length > 1" class="actions kinds" role="group" aria-label="Rodzaj towaru">
      <button
        v-for="option in SECTIONS[shop]"
        :key="option.type"
        type="button"
        class="btn"
        :class="{ quiet: option.type !== section.type }"
        :aria-pressed="option.type === section.type"
        @click="type = option.type"
      >
        {{ option.title }}
      </button>
    </div>
    <PageSection :title="section.title">
      <div class="form inline">
        <SelectField
          v-if="section.type === 'arrows'"
          v-model="unit"
          label="Kupuję"
          :options="[
            { value: 'quiver', label: 'całe kołczany (po 35 strzał)' },
            { value: 'arrow', label: 'strzały na sztuki' },
          ]"
        />
        <AmountField v-model="amount" label="Ile sztuk" />
      </div>
      <DataTable
        :label="section.title"
        :columns="[
          { key: 'name', label: 'Nazwa' },
          { key: 'minLevel', label: 'Poziom', numeric: true, sortable: true },
          { key: 'value', label: 'Cena', numeric: true, sortable: true },
          { key: 'actions', label: '' },
        ]"
        :rows="data.items.filter((item) => item.type === section.type)"
        :row-key="(item) => item.id"
      >
        <template #name="{ row }"><ItemName :item="row" /></template>
        <template #value="{ row }">{{ formatNumber(price(row)) }}</template>
        <template #actions="{ row }">
          <div class="actions">
            <ActionButton
              v-if="row.type === 'arrows'"
              variant="small"
              :action="buyArrows"
              :input="{ id: row.id, unit: unit ?? 'quiver', amount: amount ?? 0 }"
            >
              Kup
            </ActionButton>
            <ActionButton v-else variant="small" :action="buy" :input="{ id: row.id, amount: amount ?? 0 }">
              Kup
            </ActionButton>
            <template v-if="row.theft">
              <ActionButton variant="quiet small" :action="steal" :input="{ id: row.id }">Ukradnij</ActionButton>
              <span class="muted">
                ({{ row.theft.chance }}, {{ formatDecimal(row.theft.energy) }} energii)
              </span>
            </template>
          </div>
        </template>
      </DataTable>
    </PageSection>
  </GamePage>
</template>

<style scoped>
.kinds {
  margin-bottom: 1rem;
}
</style>
