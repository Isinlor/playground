<script setup lang="ts">
import { ITEM_TYPE_LABELS } from '@orodlin/shared'
import { computed, ref } from 'vue'
import { useAction } from '@/lib/query'
import type { Inputs } from '@/lib/trpc'
import { ActionForm, AmountField, CheckField, PageSection, SelectField, TextField } from '@/ui'

type NewPlan = Inputs['admin']['catalogue']['addPlan']
/** Plany każdego rzemiosła; po rodzaju przedmiotu poznać, gdzie plan trafi na sprzedaż. */
const CRAFTS = {
  smithy: {
    label: 'Kowal',
    material: 'Liczba sztabek',
    types: ['weapon', 'armor', 'helmet', 'shield', 'legs'],
  },
  sawmill: { label: 'Tartak', material: 'Liczba kłód', types: ['bow', 'arrows'] },
} as const
const TYPES = Object.values(CRAFTS).flatMap(({ label, types }) =>
  types.map((type) => ({ value: type as NewPlan['type'], label: ITEM_TYPE_LABELS[type], group: label })),
)

const add = useAction((api) => api.admin.catalogue.addPlan)
const empty = () => ({
  name: '',
  type: null as NewPlan['type'] | null,
  price: null as number | null,
  level: 1 as number | null,
  materials: null as number | null,
  twoHanded: false,
})
const form = ref(empty())
const craft = computed(() =>
  form.value.type === 'bow' || form.value.type === 'arrows' ? ('sawmill' as const) : ('smithy' as const),
)
</script>

<template>
  <PageSection title="Dodaj plan u kowala lub w tartaku">
    <ActionForm :action="add" :input="{ ...form, craft } as NewPlan" submit="Dodaj plan" @done="form = empty()">
      <TextField v-model="form.name" name="name" label="Nazwa" :maxlength="60" />
      <SelectField v-model="form.type" name="type" label="Rodzaj" :options="TYPES" placeholder="Wybierz rodzaj" />
      <AmountField v-model="form.price" name="price" label="Cena planu" />
      <AmountField v-model="form.level" name="level" label="Poziom" />
      <AmountField v-model="form.materials" name="materials" :label="CRAFTS[craft].material" />
      <CheckField v-if="form.type === 'weapon'" v-model="form.twoHanded" name="twoHanded" label="Broń dwuręczna" />
    </ActionForm>
  </PageSection>
</template>
