<script setup lang="ts">
import { ref } from 'vue'
import { useAction } from '@/lib/query'
import { ActionForm, BBCodeField, GamePage, TextField } from '@/ui'

const propose = useAction((api) => api.chronicles.propose)
const days = ref('')
const title = ref('')
const body = ref('')
</script>

<template>
  <GamePage title="Propozycja wydarzenia">
    <p>
      Wydarzyło się coś, co powinno trafić do kronik? Opowiedz o tym kronikarzom. Tutaj zgłaszasz bieżące sprawy
      Królestwa, a nie teksty literackie; te przyjmuje Biblioteka.
    </p>
    <ActionForm :action="propose" :input="{ days, title, body }" submit="Wyślij">
      <TextField v-model="days" name="days" label="Dzień lub dni wydarzenia" hint="Na przykład 12 albo 12-15" :maxlength="10" />
      <TextField v-model="title" name="title" label="Krótka nazwa" :maxlength="60" />
      <BBCodeField v-model="body" name="body" label="Opis wydarzenia" :maxlength="20000" />
    </ActionForm>
  </GamePage>
</template>
