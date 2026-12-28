<script setup lang="ts">
import { ITEM_TYPE_LABELS } from '@orodlin/shared'
import { computed, reactive } from 'vue'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionForm, AmountField, DataTable, ItemName, PageSection } from '@/ui'
import TribePage from './TribePage.vue'

const storage = useGameQuery((api) => api.tribes.storage.overview)
const donate = useAction((api) => api.tribes.storage.donate)
/** Ile sztuk każdego przedmiotu z plecaka oddać. */
const chosen = reactive<Record<number, number | null>>({})
const backpack = computed(() => storage.data.value?.backpack ?? [])
const input = computed(() => ({
  items: backpack.value.flatMap(({ id }) => (chosen[id] ? [{ itemId: id, amount: chosen[id] }] : [])),
}))
const setAll = (amountOf: (item: { id: number; amount: number }) => number | null) => {
  for (const item of backpack.value) chosen[item.id] = amountOf(item)
}
</script>

<template>
  <TribePage v-slot="{ data }" title="Magazyn wojskowy" :query="storage">
    <p>
      Najemnicy będą skuteczniejsi, gdy udostępnisz im uzbrojenie (nie liczy się „siła” przedmiotu, jedynie jego
      „poziom”). Sami zabiorą najlepszy sprzęt ze zbrojowni, gdy będą wyruszać. <strong>Przekazanego ekwipunku nie można
      odzyskać!</strong> Zbrojownia ma nieograniczoną pojemność.
    </p>
    <PageSection title="Uzbrojenie najemników">
      <DataTable
        label="Uzbrojenie najemników"
        :columns="[
          { key: 'type', label: 'Rodzaj', value: (pile) => ITEM_TYPE_LABELS[pile.type], sortable: true },
          { key: 'power', label: 'Poziom', numeric: true, sortable: true },
          { key: 'amount', label: 'Ilość', numeric: true, sortable: true },
        ]"
        :rows="data.gear"
        :row-key="(pile) => `${pile.type}:${pile.power}`"
        empty="Najemnicy nie mają jeszcze żadnego uzbrojenia."
      />
    </PageSection>
    <PageSection title="Twój ekwipunek">
      <p v-if="!data.backpack.length" class="empty">Nie masz w plecaku nic, co przydałoby się najemnikom.</p>
      <template v-else>
        <div class="actions">
          <button type="button" class="btn quiet small" @click="setAll((item) => item.amount)">Zaznacz wszystkie</button>
          <button type="button" class="btn quiet small" @click="setAll(() => null)">Odznacz wszystkie</button>
          <button type="button" class="btn quiet small" @click="setAll((item) => (chosen[item.id] ? null : item.amount))">
            Odwróć zaznaczenie
          </button>
        </div>
        <ActionForm
          :action="donate"
          :input="input"
          submit="Przekaż najemnikom"
          confirm="Przekazanego ekwipunku nie można odzyskać. Kontynuować?"
          @done="setAll(() => null)"
        >
          <DataTable
            label="Twój ekwipunek"
            :columns="[
              { key: 'name', label: 'Nazwa', sortable: true },
              { key: 'type', label: 'Rodzaj', value: (item) => ITEM_TYPE_LABELS[item.type], sortable: true },
              { key: 'minLevel', label: 'Poziom', numeric: true, sortable: true },
              { key: 'chosen', label: 'Ile oddać' },
            ]"
            :rows="data.backpack"
            :row-key="(item) => item.id"
          >
            <template #name="{ row }"><ItemName :item="row" /></template>
            <template #chosen="{ row }">
              <AmountField
                :model-value="chosen[row.id] ?? null"
                :label="row.name"
                :max="row.amount"
                @update:model-value="(value) => (chosen[row.id] = value)"
              />
            </template>
          </DataTable>
        </ActionForm>
      </template>
    </PageSection>
  </TribePage>
</template>
