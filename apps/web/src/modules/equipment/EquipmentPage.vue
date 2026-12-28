<script setup lang="ts">
import { formatNumber, ITEM_TYPE_LABELS, itemBonuses, POTION_TYPE_LABELS } from '@orodlin/shared'
import { ref } from 'vue'
import { useAction, useGameQuery } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import {
  ActionButton,
  ActionForm,
  AmountField,
  DataTable,
  GamePage,
  ItemName,
  PageSection,
  SelectField,
} from '@/ui'

type Equipment = Outputs['equipment']['overview']
type Group = Equipment['backpack'][number]['group']

/** Poniżej tej wytrzymałości przedmiot lada chwila się rozpadnie. */
const WORN_OUT = 11
const GROUP_LABELS: Record<Group, string> = {
  weapons: 'Broń i łuki',
  arrows: 'Kołczany',
  helmets: 'Hełmy',
  armors: 'Zbroje',
  shields: 'Tarcze',
  legs: 'Nagolenniki',
  staffs: 'Różdżki',
  capes: 'Szaty',
  rings: 'Pierścienie',
}

const equipment = useGameQuery((api) => api.equipment.overview)
const equip = useAction((api) => api.equipment.equip)
const takeOff = useAction((api) => api.equipment.takeOff)
const fillQuiver = useAction((api) => api.equipment.fillQuiver)
const sell = useAction((api) => api.equipment.sell)
const sellGroup = useAction((api) => api.equipment.sellGroup)
const repair = useAction((api) => api.equipment.repair)
const repairWorn = useAction((api) => api.equipment.repairWorn)
const drink = useAction((api) => api.equipment.drink)
const poison = useAction((api) => api.equipment.poison)
const sellPotion = useAction((api) => api.equipment.sellPotion)
const sellAllPotions = useAction((api) => api.equipment.sellAllPotions)

const doses = ref<number | null>(1)
const poisonId = ref<number | null>(null)
const targetId = ref<number | null>(null)

const isFragile = (item: Equipment['worn'][number]) => item.damaged && item.durability < WORN_OUT
const poisons = (data: Equipment) =>
  data.potions
    .filter((potion) => potion.type === 'poison')
    .map((potion) => ({ value: potion.id, label: `${potion.name} (moc ${potion.power}) × ${potion.amount}` }))
const poisonTargets = (data: Equipment) =>
  data.backpack
    .flatMap((group) => group.items)
    .filter((item) => (item.type === 'weapon' || item.type === 'arrows') && !item.poison)
    .map((item) => ({
      value: item.id,
      label: `${item.name} (${itemBonuses(item).join(', ')}) × ${item.amount}`,
    }))
</script>

<template>
  <GamePage v-slot="{ data }" title="Ekwipunek" :query="equipment">
    <PageSection title="Obecnie używane przedmioty">
      <DataTable
        label="Używane przedmioty"
        :columns="[
          { key: 'type', label: 'Rodzaj' },
          { key: 'name', label: 'Przedmiot' },
          { key: 'actions', label: '' },
        ]"
        :rows="data.worn"
        :row-key="(item) => item.id"
        empty="Nie masz na sobie żadnego przedmiotu."
      >
        <template #type="{ row }">{{ ITEM_TYPE_LABELS[row.type] }}</template>
        <template #name="{ row }">
          <ItemName :item="row" />
          <strong v-if="isFragile(row)" class="warning"> Zaraz się rozpadnie!</strong>
        </template>
        <template #actions="{ row }">
          <div class="actions">
            <ActionButton variant="quiet small" :action="takeOff" :input="{ id: row.id }">Zdejmij</ActionButton>
            <ActionButton v-if="row.type === 'arrows'" variant="quiet small" :action="fillQuiver" :input="undefined">
              Uzupełnij
            </ActionButton>
            <ActionButton v-if="row.damaged" variant="quiet small" :action="repair" :input="{ id: row.id }">
              Napraw za {{ formatNumber(row.repairCost) }}
            </ActionButton>
          </div>
        </template>
      </DataTable>
      <ActionButton v-if="data.repairWornCost" :action="repairWorn" :input="undefined">
        Napraw używane za {{ formatNumber(data.repairWornCost) }} sztuk złota
      </ActionButton>
    </PageSection>

    <h2>Plecak</h2>
    <p v-if="data.backpack.every((group) => !group.items.length)" class="empty">
      Nie masz w plecaku żadnych przedmiotów.
    </p>
    <template v-for="{ group, items } in data.backpack" :key="group">
      <PageSection v-if="items.length" :title="GROUP_LABELS[group]">
        <DataTable
          :label="GROUP_LABELS[group]"
          :columns="[
            { key: 'name', label: 'Przedmiot' },
            { key: 'minLevel', label: 'Poziom', numeric: true, sortable: true },
            { key: 'price', label: 'Cena skupu', numeric: true, sortable: true },
            { key: 'actions', label: '' },
          ]"
          :rows="items"
          :row-key="(item) => item.id"
        >
          <template #name="{ row }"><ItemName :item="row" /></template>
          <template #price="{ row }">{{ formatNumber(row.price) }}</template>
          <template #actions="{ row }">
            <div class="actions">
              <ActionButton variant="small" :action="equip" :input="{ id: row.id }">Załóż</ActionButton>
              <ActionButton
                variant="quiet small"
                :action="sell"
                :input="{ id: row.id }"
                confirm="Czy na pewno chcesz sprzedać wybrany przedmiot? Jeśli jest więcej niż 1 sztuka, sprzedane zostaną wszystkie."
              >
                Sprzedaj
              </ActionButton>
              <ActionButton v-if="row.damaged" variant="quiet small" :action="repair" :input="{ id: row.id }">
                Napraw za {{ formatNumber(row.repairCost) }}
              </ActionButton>
            </div>
          </template>
        </DataTable>
        <ActionButton
          variant="quiet small"
          :action="sellGroup"
          :input="{ group }"
          confirm="Czy na pewno chcesz sprzedać wszystkie zapasowe przedmioty tego rodzaju? Uszkodzone zostaną w plecaku."
        >
          Sprzedaj wszystkie zapasowe
        </ActionButton>
      </PageSection>
    </template>

    <PageSection title="Mikstury">
      <div v-if="data.potions.some((potion) => potion.type === 'healing' || potion.type === 'mana')" class="form inline">
        <AmountField v-model="doses" label="Ile mikstur wypić naraz" />
      </div>
      <DataTable
        label="Mikstury"
        :columns="[
          { key: 'name', label: 'Mikstura' },
          { key: 'type', label: 'Rodzaj' },
          { key: 'power', label: 'Moc', numeric: true, sortable: true },
          { key: 'amount', label: 'Ilość', numeric: true, sortable: true },
          { key: 'price', label: 'Cena skupu', numeric: true, sortable: true },
          { key: 'actions', label: '' },
        ]"
        :rows="data.potions"
        :row-key="(potion) => potion.id"
        empty="Nie masz żadnych mikstur."
      >
        <template #name="{ row }">
          <strong>{{ row.name }}</strong> <span class="muted">({{ row.effect }})</span>
        </template>
        <template #type="{ row }">{{ POTION_TYPE_LABELS[row.type] }}</template>
        <template #actions="{ row }">
          <div class="actions">
            <ActionButton
              v-if="row.type !== 'poison'"
              variant="small"
              :action="drink"
              :input="{ id: row.id, amount: row.type === 'antidote' ? 1 : (doses ?? 1) }"
            >
              Wypij
            </ActionButton>
            <ActionButton variant="quiet small" :action="sellPotion" :input="{ id: row.id }">Sprzedaj jedną</ActionButton>
          </div>
        </template>
      </DataTable>
      <ActionButton
        v-if="data.potions.length"
        variant="quiet small"
        :action="sellAllPotions"
        :input="undefined"
        confirm="Czy na pewno chcesz sprzedać wszystkie posiadane mikstury?"
      >
        Sprzedaj wszystkie mikstury
      </ActionButton>
    </PageSection>

    <PageSection v-if="poisons(data).length" title="Zatruwanie broni">
      <p>Porcja trucizny wystarcza na jedną broń albo jeden kołczan z plecaka.</p>
      <ActionForm
        :action="poison"
        :input="{ potionId: poisonId, itemId: targetId }"
        submit="Zatruj"
        @done="targetId = null"
      >
        <SelectField v-model="poisonId" name="potionId" label="Trucizna" :options="poisons(data)" placeholder="Wybierz…" />
        <SelectField v-model="targetId" name="itemId" label="Broń" :options="poisonTargets(data)" placeholder="Wybierz…" />
      </ActionForm>
    </PageSection>
  </GamePage>
</template>

<style scoped>
.warning {
  color: var(--bad);
}
</style>
