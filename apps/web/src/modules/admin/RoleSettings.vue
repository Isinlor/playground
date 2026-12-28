<script setup lang="ts">
import { ref } from 'vue'
import { useAction } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import { ActionForm, AmountField, CheckField, PageSection, TextAreaField, TextField } from '@/ui'

const props = defineProps<{ role: Outputs['admin']['roles']['show'] }>()
const edit = useAction((api) => api.admin.roles.edit)
const { maleName, femaleName, pluralName, description, isDefault, showInStaffList, isFunctional, sort } =
  props.role
const form = ref({
  maleName,
  femaleName,
  pluralName,
  description,
  isDefault,
  showInStaffList,
  isFunctional,
  sort: sort as number | null,
})
</script>

<template>
  <PageSection title="Ustawienia rangi">
    <ActionForm :action="edit" :input="{ roleId: role.id, ...form }" submit="Zapisz ustawienia">
      <TextField v-model="form.maleName" name="maleName" label="Nazwa męska" :maxlength="50" />
      <TextField v-model="form.femaleName" name="femaleName" label="Nazwa żeńska" :maxlength="50" />
      <TextField v-model="form.pluralName" name="pluralName" label="Nazwa w liczbie mnogiej" :maxlength="50" />
      <TextAreaField v-model="form.description" name="description" label="Opis" :rows="3" :maxlength="5000" />
      <AmountField v-model="form.sort" name="sort" label="Kolejność" hint="Im mniejsza liczba, tym wyżej na liście" />
      <CheckField v-model="form.isDefault" name="isDefault" label="Domyślna dla nowych użytkowników" />
      <CheckField v-model="form.showInStaffList" name="showInStaffList" label="Pokazuj tę grupę w Sali Audiencyjnej" />
      <CheckField v-model="form.isFunctional" name="isFunctional" label="Grupa funkcyjna" />
    </ActionForm>
  </PageSection>
</template>
