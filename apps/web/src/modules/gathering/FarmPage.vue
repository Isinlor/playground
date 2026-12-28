<script setup lang="ts">
import { formatNumber, growingCost, LOCATION_LABELS, PLACES, RESOURCE_LABELS } from '@orodlin/shared'
import { computed, reactive, ref } from 'vue'
import { useAction, useGameQuery } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import {
  ActionButton,
  ActionForm,
  AmountField,
  DataTable,
  GamePage,
  PageSection,
  RichText,
  SelectField,
  StatList,
} from '@/ui'
import content from './content.json'

type FarmData = Outputs['gathering']['farm']
type Herb = FarmData['herbs'][number]['herb']
type Equipment = FarmData['herbs'][number]['needs'][number]

const EQUIPMENT: { kind: Equipment; label: string; owned: string }[] = [
  { kind: 'glasshouses', label: 'szklarnia', owned: 'Szklarnie' },
  { kind: 'irrigation', label: 'system nawadniający', owned: 'Systemy nawadniające' },
  { kind: 'creepers', label: 'konstrukcja na pnącza', owned: 'Konstrukcje na pnącza' },
]

const farm = useGameQuery((api) => api.gathering.farm)
const buyLand = useAction((api) => api.gathering.buyLand)
const buyEquipment = useAction((api) => api.gathering.buyFarmEquipment)
const sow = useAction((api) => api.gathering.sowHerbs)
const harvest = useAction((api) => api.gathering.harvest)
const dry = useAction((api) => api.gathering.dryHerbs)

const lands = ref<number | null>(1)
const equipment = reactive<{ kind: Equipment | null; amount: number | null }>({ kind: null, amount: 1 })
const sowing = reactive<{ herb: Herb | null; amount: number | null }>({ herb: null, amount: null })
const drying = reactive<{ herb: Herb | null; amount: number | null }>({ herb: null, amount: null })
/** Ile obszarów zebrać z poszczególnych upraw; domyślnie całą uprawę. */
const cut = reactive<Record<number, number | null>>({})

const needs = (kinds: readonly Equipment[]) =>
  kinds.length
    ? EQUIPMENT.filter(({ kind }) => kinds.includes(kind))
        .map(({ label }) => label)
        .join(', ')
    : 'brak'
const seeds = computed(() => (farm.data.value?.herbs ?? []).filter((herb) => herb.seeds > 0))
const dryable = computed(() => {
  const data = farm.data.value
  return data ? data.herbs.filter((herb) => herb.amount >= data.herbsPerPack) : []
})
</script>

<template>
  <GamePage v-slot="{ data }" :title="PLACES.farm.label" :query="farm">
    <RichText v-if="data.town === 'ardulith'" :source="content.farm.ardulith" />
    <p>{{ content.farm.intro }}</p>

    <PageSection title="Plantacja">
      <template v-if="data.farm">
        <p>Witaj na plantacji w {{ LOCATION_LABELS[data.town] }}. Tutaj możesz hodować różne zioła.</p>
        <StatList
          label="Twoja farma"
          :items="[
            { label: 'Obszary farmy', value: formatNumber(data.farm.lands) },
            { label: 'Wolne obszary', value: formatNumber(data.farm.free) },
            ...EQUIPMENT.map(({ kind, owned }) => ({ label: owned, value: formatNumber(data.farm![kind]) })),
          ]"
        />
      </template>
      <template v-else>
        <p>
          Nie masz jeszcze plantacji w {{ LOCATION_LABELS[data.town] }}. Pierwszy obszar ziemi kosztuje
          {{ data.prices.land }} sztuk mithrilu.
        </p>
        <ActionButton :action="buyLand" :input="{ amount: 1 }">Kup ziemię pod plantację</ActionButton>
      </template>
    </PageSection>

    <template v-if="data.farm">
      <PageSection title="Zbieranie ziół">
        <p>{{ content.farm.harvest }}</p>
        <DataTable
          label="Uprawy"
          :columns="[
            { key: 'herb', label: 'Zioło', value: (field) => RESOURCE_LABELS[field.herb] },
            { key: 'amount', label: 'Obszary', numeric: true, sortable: true },
            { key: 'age', label: 'Wiek', numeric: true, sortable: true },
            { key: 'ripeness', label: 'Bujność', numeric: true, sortable: true },
            { key: 'actions', label: '' },
          ]"
          :rows="data.fields"
          :row-key="(field) => field.id"
          empty="Nie hodujesz jakichkolwiek ziół!"
        >
          <template #ripeness="{ row }">{{ row.ripeness }}%</template>
          <template #actions="{ row }">
            <ActionForm
              v-if="row.age > 0"
              inline
              variant="small"
              submit="Zbieraj"
              :action="harvest"
              :input="{ fieldId: row.id, amount: cut[row.id] === undefined ? row.amount : cut[row.id]! }"
              @done="delete cut[row.id]"
            >
              <AmountField
                label="Z ilu obszarów"
                :model-value="cut[row.id] === undefined ? row.amount : cut[row.id]!"
                @update:model-value="cut[row.id] = $event"
              />
            </ActionForm>
            <span v-else class="muted">jeszcze nie wyrosły</span>
          </template>
        </DataTable>
      </PageSection>

      <PageSection title="Zasiewanie">
        <p>{{ content.farm.sow }}</p>
        <DataTable
          label="Wymagania ziół"
          :columns="[
            { key: 'herb', label: 'Zioło', value: (herb) => RESOURCE_LABELS[herb.herb] },
            { key: 'needs', label: 'Wyposażenie na każdy obszar', value: (herb) => needs(herb.needs) },
            { key: 'seeds', label: 'Nasiona', numeric: true },
          ]"
          :rows="data.herbs"
          :row-key="(herb) => herb.herb"
        />
        <p v-if="!seeds.length" class="empty">Nie masz nasion, aby hodować zioła!</p>
        <p v-else-if="!data.farm.free" class="empty">Nie masz wolnych obszarów na farmie!</p>
        <ActionForm v-else inline submit="Zasiej" :action="sow" :input="sowing" @done="sowing.amount = null">
          <SelectField
            v-model="sowing.herb"
            name="herb"
            label="Zioło"
            placeholder="Wybierz…"
            :options="
              seeds.map(({ herb, seeds: packs }) => ({
                value: herb,
                label: `${RESOURCE_LABELS[herb]} (${formatNumber(packs)})`,
              }))
            "
          />
          <AmountField v-model="sowing.amount" name="amount" label="Ile obszarów" :max="data.farm.free" />
        </ActionForm>
      </PageSection>

      <PageSection title="Rozbudowa plantacji">
        <p>{{ content.farm.upgrade }}</p>
        <div class="columns">
          <ActionForm submit="Kup ziemię" :action="buyLand" :input="{ amount: lands }" @done="lands = 1">
            <AmountField
              v-model="lands"
              name="amount"
              label="Ile obszarów ziemi"
              :hint="`Koszt: ${formatNumber(growingCost(data.farm.lands, lands ?? 0, data.prices.land))} sztuk mithrilu`"
            />
          </ActionForm>
          <ActionForm submit="Kup wyposażenie" :action="buyEquipment" :input="equipment" @done="equipment.amount = 1">
            <SelectField
              v-model="equipment.kind"
              name="kind"
              label="Wyposażenie"
              placeholder="Wybierz…"
              :options="
                EQUIPMENT.map(({ kind, label }) => ({ value: kind, label, disabled: data.farm![kind] === data.farm!.lands }))
              "
            />
            <AmountField
              v-model="equipment.amount"
              name="amount"
              label="Ile sztuk"
              :hint="
                `Koszt: ${formatNumber((equipment.amount ?? 0) * data.prices.equipment.gold)} sztuk złota ` +
                `i ${formatNumber((equipment.amount ?? 0) * data.prices.equipment.pine)} sosny`
              "
            />
          </ActionForm>
        </div>
      </PageSection>
    </template>

    <PageSection title="Chatka ogrodnika">
      <p>{{ content.farm.house }}</p>
      <p v-if="!dryable.length" class="empty">Nie masz ziół do suszenia!</p>
      <ActionForm v-else inline submit="Wysusz" :action="dry" :input="drying" @done="drying.amount = null">
        <SelectField
          v-model="drying.herb"
          name="herb"
          label="Zioło do suszenia"
          placeholder="Wybierz…"
          :options="
            dryable.map(({ herb, amount }) => ({
              value: herb,
              label: `${RESOURCE_LABELS[herb]} (${formatNumber(amount)})`,
            }))
          "
        />
        <AmountField
          v-model="drying.amount" name="amount" label="Ile paczek nasion" />
      </ActionForm>
    </PageSection>
  </GamePage>
</template>

<style scoped>
.columns {
  align-items: start;
}
</style>
