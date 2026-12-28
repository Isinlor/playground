<script setup lang="ts">
import { ref } from 'vue'
import { useAction } from '@/lib/query'
import { ActionForm, AmountField, PageSection, SelectField, TextField } from '@/ui'

const KINDS = [
  { value: 'battle', label: 'Bojowy' },
  { value: 'defence', label: 'Obronny' },
] as const
const add = useAction((api) => api.admin.catalogue.addSpell)
const empty = () => ({
  name: '',
  kind: null as (typeof KINDS)[number]['value'] | null,
  power: null as number | null,
  price: null as number | null,
  level: 1 as number | null,
})
const form = ref(empty())
</script>

<template>
  <PageSection title="Dodaj czar">
    <ActionForm :action="add" :input="form" submit="Dodaj czar" @done="form = empty()">
      <TextField v-model="form.name" name="name" label="Nazwa" :maxlength="60" />
      <SelectField v-model="form.kind" name="kind" label="Rodzaj" :options="KINDS" placeholder="Wybierz rodzaj" />
      <AmountField v-model="form.power" name="power" label="Siła" :step="0.05" hint="Mnożnik, np. 1,25" />
      <AmountField v-model="form.price" name="price" label="Cena" />
      <AmountField v-model="form.level" name="level" label="Poziom" />
    </ActionForm>
  </PageSection>
</template>
