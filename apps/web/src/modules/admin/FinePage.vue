<script setup lang="ts">
import { ref } from 'vue'
import { useAction } from '@/lib/query'
import { ActionForm, AmountField, PlayerField, TextField } from '@/ui'
import StaffPage from './StaffPage.vue'

const fine = useAction((api) => api.admin.discipline.fine)
const empty = () => ({
  playerId: null as number | null,
  amount: null as number | null,
  reason: '',
  injuredId: null as number | null,
})
const form = ref(empty())
</script>

<template>
  <StaffPage title="Grzywna" :can="['adminStuff', 'princeStuff']">
    <p>
      Tu możesz zabrać złoto graczowi. Kwota schodzi z sakiewki, nawet jeśli wpędzi to ukaranego w długi.
      Poszkodowany dowie się z dziennika o wymierzonej karze.
    </p>
    <ActionForm :action="fine" :input="form" submit="Zabierz" variant="danger" confirm="Na pewno chcesz wykonać tę akcję?" @done="form = empty()">
      <PlayerField v-model="form.playerId" name="playerId" label="Ukarany" />
      <AmountField v-model="form.amount" name="amount" label="Ilość złota" />
      <TextField v-model="form.reason" name="reason" label="Przyczyna" :maxlength="250" />
      <PlayerField v-model="form.injuredId" name="injuredId" label="Poszkodowany" />
    </ActionForm>
  </StaffPage>
</template>
