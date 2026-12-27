<script setup lang="ts">
import { ref } from 'vue'
import type { GameAction } from '@/lib/query'
import { ActionForm, PlayerField, SelectField, TextField } from '@/ui'
import { TEAM_ROLES, type TeamRole } from './team'

interface Member {
  id: number
  name: string
  role: TeamRole
  duties: string
  contact: string
  playerId: number | null
}
const props = defineProps<{
  // biome-ignore lint/suspicious/noExplicitAny: formularz obsługuje dodawanie i edycję
  action: GameAction<any>
  submit: string
  member?: Member
}>()
const emit = defineEmits<{ done: [] }>()
const fields = ref<Omit<Member, 'id' | 'role'> & { role: TeamRole | null }>({
  name: props.member?.name ?? '',
  role: props.member?.role ?? null,
  duties: props.member?.duties ?? '',
  contact: props.member?.contact ?? '',
  playerId: props.member?.playerId ?? null,
})
</script>

<template>
  <ActionForm :action="action" :input="{ ...fields, ...(member ? { id: member.id } : {}) }" :submit="submit" @done="emit('done')">
    <TextField v-model="fields.name" name="name" label="Nick" :maxlength="50" />
    <SelectField v-model="fields.role" name="role" label="Zajmuje się" :options="TEAM_ROLES" placeholder="Wybierz" />
    <TextField v-model="fields.duties" name="duties" label="Odpowiedzialny za" :maxlength="500" />
    <TextField v-model="fields.contact" name="contact" label="Kontakt" :maxlength="100" />
    <PlayerField v-model="fields.playerId" name="playerId" label="Postać w grze" hint="Imię lub ID; można zostawić puste" />
    <template #extra><slot name="extra" /></template>
  </ActionForm>
</template>
