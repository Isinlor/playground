<script setup lang="ts">
import { formatNumber, itemBonuses, WARDROBE_CAPACITY } from '@orodlin/shared'
import { computed, reactive } from 'vue'
import { RouterLink } from 'vue-router'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionForm, AmountField, DataTable, GamePage, ItemName, PageSection, SelectField } from '@/ui'
import content from './content.json'
import HouseTabs from './HouseTabs.vue'
import NoHome from './NoHome.vue'

const wardrobe = useGameQuery((api) => api.houses.wardrobe)
const store = useAction((api) => api.houses.storeItem)
const take = useAction((api) => api.houses.takeItem)

const stored = computed(() => wardrobe.data.value?.stored.reduce((sum, item) => sum + item.amount, 0) ?? 0)
const hidden = reactive<{ id: number | null; amount: number | null }>({ id: null, amount: 1 })
const inHand = computed(() => wardrobe.data.value?.backpack.find((item) => item.id === hidden.id)?.amount)
/** Ile sztuk wziąć z poszczególnych stosów; domyślnie wszystkie. */
const taken = reactive<Record<number, number | null>>({})
</script>

<template>
  <GamePage v-slot="{ data }" title="Szafy" :query="wardrobe">
    <HouseTabs />
    <NoHome v-if="!data" />
    <template v-else>
      <p>
        {{ content.wardrobe }} Liczba szaf: <strong>{{ formatNumber(data.wardrobes) }}</strong
        >, a Twoich przedmiotów w nich: <strong>{{ formatNumber(stored) }}</strong> z
        {{ formatNumber(data.wardrobes * WARDROBE_CAPACITY) }}.
      </p>
      <p v-if="!data.wardrobes" class="empty">
        Nie możesz składować przedmiotów w domu, ponieważ nie masz szaf!
        <RouterLink to="/domy/warsztat">Kup je w warsztacie</RouterLink>.
      </p>
      <template v-else>
        <PageSection title="Przedmioty w domu">
          <DataTable
            label="Przedmioty w domu"
            :columns="[
              { key: 'name', label: 'Nazwa', sortable: true },
              { key: 'actions', label: '' },
            ]"
            :rows="data.stored"
            :row-key="(item) => item.id"
            empty="Szafy świecą pustkami."
          >
            <template #name="{ row }"><ItemName :item="row" /></template>
            <template #actions="{ row }">
              <ActionForm
                inline
                variant="small"
                submit="Weź"
                :action="take"
                :input="{ id: row.id, amount: taken[row.id] === undefined ? row.amount : taken[row.id]! }"
                @done="delete taken[row.id]"
              >
                <AmountField
                  label="Ile sztuk"
                  :model-value="taken[row.id] === undefined ? row.amount : taken[row.id]!"
                  @update:model-value="taken[row.id] = $event"
                />
              </ActionForm>
            </template>
          </DataTable>
        </PageSection>
        <PageSection title="Schowaj przedmiot w szafie">
          <p v-if="!data.backpack.length" class="empty">Nie masz w plecaku żadnych przedmiotów.</p>
          <ActionForm v-else inline :action="store" :input="hidden" submit="Schowaj" @done="hidden.amount = 1">
            <SelectField
              v-model="hidden.id"
              name="id"
              label="Przedmiot"
              placeholder="Wybierz…"
              :options="
                data.backpack.map((item) => ({
                  value: item.id,
                  label: `${item.name} (${itemBonuses(item).join(', ')}) × ${item.amount}`,
                }))
              "
            />
            <AmountField v-model="hidden.amount" name="amount" label="Ile sztuk schować" :max="inHand" />
          </ActionForm>
        </PageSection>
      </template>
    </template>
  </GamePage>
</template>
