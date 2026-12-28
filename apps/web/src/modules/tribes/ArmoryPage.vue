<script setup lang="ts">
import { ITEM_TYPE_LABELS, type ItemType, itemBonuses } from '@orodlin/shared'
import { computed, ref } from 'vue'
import { useAction, useGameQuery } from '@/lib/query'
import { AmountField, DataTable, ItemName, PageSection, SelectField } from '@/ui'
import DonateForm from './DonateForm.vue'
import GiveForm from './GiveForm.vue'
import TribePage from './TribePage.vue'

const armory = useGameQuery((api) => api.tribes.armory.overview)
const donate = useAction((api) => api.tribes.armory.donate)
const give = useAction((api) => api.tribes.armory.give)

const type = ref<ItemType | 'all' | null>('all')
const minLevel = ref<number | null>(null)
const maxLevel = ref<number | null>(null)
const types = computed(() => {
  const present = new Set((armory.data.value?.items ?? []).map((item) => item.type))
  return [
    { value: 'all' as const, label: 'Wszystko' },
    ...[...present].map((key) => ({ value: key, label: ITEM_TYPE_LABELS[key] })),
  ]
})
const shown = computed(() =>
  (armory.data.value?.items ?? []).filter(
    (item) =>
      (type.value === 'all' || item.type === type.value) &&
      item.minLevel >= (minLevel.value ?? 0) &&
      item.minLevel <= (maxLevel.value ?? Number.POSITIVE_INFINITY),
  ),
)
</script>

<template>
  <TribePage v-slot="{ data }" title="Zbrojownia klanowa" :query="armory">
    <p>
      Witaj w zbrojowni klanu. Tutaj są składowane przedmioty należące do klanu. Każdy członek klanu może ofiarować
      klanowi jakiś przedmiot, ale tylko przywódca lub osoba upoważniona przez niego może darować dany przedmiot
      członkom swojego klanu.
    </p>
    <PageSection title="Przedmioty klanu">
      <div class="form inline">
        <SelectField v-model="type" label="Rodzaj" :options="types" />
        <AmountField v-model="minLevel" label="Poziom od" />
        <AmountField v-model="maxLevel" label="Poziom do" />
      </div>
      <DataTable
        label="Przedmioty klanu"
        :columns="[
          { key: 'name', label: 'Nazwa', sortable: true },
          { key: 'type', label: 'Rodzaj', value: (item) => ITEM_TYPE_LABELS[item.type], sortable: true },
          { key: 'power', label: 'Siła', numeric: true, sortable: true },
          { key: 'minLevel', label: 'Poziom', numeric: true, sortable: true },
          { key: 'amount', label: 'Ilość', numeric: true, sortable: true },
          ...(data.canGive ? [{ key: 'give', label: '' }] : []),
        ]"
        :rows="shown"
        :row-key="(item) => item.id"
        empty="Nie ma takich przedmiotów w zbrojowni klanu!"
      >
        <template #name="{ row }"><ItemName :item="{ ...row, amount: 1 }" /></template>
        <template #give="{ row }">
          <GiveForm
            :title="`Przekaż: ${row.name}`"
            :action="give"
            :what="{ itemId: row.id }"
            :max="row.amount"
            :members="data.members"
          />
        </template>
      </DataTable>
    </PageSection>
    <DonateForm
      title="Dotuj przedmiot"
      label="Przedmiot"
      field="itemId"
      :action="donate"
      :options="
        data.backpack.map((item) => ({
          value: item.id,
          label: `${item.name} (${itemBonuses(item).join(', ')}) × ${item.amount}`,
          max: item.amount,
        }))
      "
    />
  </TribePage>
</template>
