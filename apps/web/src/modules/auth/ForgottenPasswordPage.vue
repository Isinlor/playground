<script setup lang="ts">
import { ref } from 'vue'
import { useAction } from '@/lib/query'
import { ActionForm, GamePage, TextField } from '@/ui'

const request = useAction((api) => api.auth.requestPasswordReset)
const email = ref('')
</script>

<template>
  <GamePage title="Zapomniane hasło">
    <p>Podaj adres, na który założono konto. Wyślemy na niego odnośnik do ustawienia nowego hasła.</p>
    <ActionForm :action="request" :input="{ email }" submit="Wyślij odnośnik">
      <TextField v-model="email" name="email" label="E-mail" type="email" autocomplete="email" />
    </ActionForm>
  </GamePage>
</template>
