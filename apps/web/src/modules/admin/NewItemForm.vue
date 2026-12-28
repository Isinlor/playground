<script setup lang="ts">
import { ITEM_TYPE_LABELS } from '@orodlin/shared'
import { computed, ref } from 'vue'
import { useAction } from '@/lib/query'
import { ActionForm, AmountField, CheckField, PageSection, SelectField, TextField } from '@/ui'

const SMITH_WARE = ['weapon', 'armor', 'helmet', 'legs', 'shield', 'bow', 'arrows'] as const
const MAGIC_WARE = ['staff', 'cape'] as const
type Ware = (typeof SMITH_WARE)[number] | (typeof MAGIC_WARE)[number]
const TYPES = [...SMITH_WARE, ...MAGIC_WARE].map((type) => ({ value: type, label: ITEM_TYPE_LABELS[type] }))

const add = useAction((api) => api.admin.catalogue.addItem)
const empty = () => ({
  name: '',
  type: null as Ware | null,
  value: null as number | null,
  power: null as number | null,
  minLevel: 1 as number | null,
  speedBonus: 0 as number | null,
  durability: 100 as number | null,
  repairCost: 0 as number | null,
  twoHanded: false,
})
const form = ref(empty())
/** Kara do zręczności bywa ujemna, czyli premią, a tego `AmountField` nie przyjmuje. */
const penalty = ref('0')
const agilityPenalty = computed(() => (/^-?\d+$/.test(penalty.value.trim()) ? Number(penalty.value) : null))
const magic = computed(() => (MAGIC_WARE as readonly (Ware | null)[]).includes(form.value.type))
function clear() {
  form.value = empty()
  penalty.value = '0'
}
</script>

<template>
  <PageSection title="Dodaj przedmiot">
    <ActionForm :action="add" :input="{ ...form, agilityPenalty }" submit="Dodaj przedmiot" @done="clear">
      <TextField v-model="form.name" name="name" label="Nazwa" :maxlength="60" />
      <SelectField v-model="form.type" name="type" label="Rodzaj" :options="TYPES" placeholder="Wybierz rodzaj" />
      <AmountField v-model="form.value" name="value" label="Cena" />
      <AmountField v-model="form.power" name="power" label="Siła" />
      <AmountField v-model="form.minLevel" name="minLevel" label="Minimalny poziom" />
      <template v-if="!magic">
        <TextField v-model="penalty" name="agilityPenalty" label="Ograniczenie zręczności (%)" hint="Liczba ujemna daje premię" />
        <AmountField v-model="form.speedBonus" name="speedBonus" label="Premia do szybkości" />
        <AmountField v-model="form.durability" name="durability" label="Wytrzymałość" />
        <AmountField v-model="form.repairCost" name="repairCost" label="Koszt naprawy" />
      </template>
      <CheckField v-if="form.type === 'weapon'" v-model="form.twoHanded" name="twoHanded" label="Broń dwuręczna" />
    </ActionForm>
  </PageSection>
</template>
