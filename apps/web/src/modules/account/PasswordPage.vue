<script setup lang="ts">
import { computed, ref } from 'vue'
import { useAction } from '@/lib/query'
import { ActionForm, TextField } from '@/ui'
import SettingsPage from './SettingsPage.vue'

const change = useAction((api) => api.account.changePassword, {
  onSuccess: () => {
    current.value = ''
    password.value = ''
    repeated.value = ''
  },
})
const current = ref('')
const password = ref('')
const repeated = ref('')
const mismatch = computed(() => repeated.value !== '' && repeated.value !== password.value)
</script>

<template>
  <SettingsPage title="Zmień hasło">
    <p>
      Hasło musi składać się z co najmniej 5 znaków, z czego <strong>musi posiadać co najmniej jedną cyfrę</strong>.
    </p>
    <ActionForm
      :action="change"
      :input="{ current, password }"
      submit="Zmień"
      :disabled="mismatch || repeated === ''"
    >
      <TextField v-model="current" name="current" label="Obecne hasło" type="password" autocomplete="current-password" />
      <TextField v-model="password" name="password" label="Nowe hasło" type="password" autocomplete="new-password" />
      <TextField v-model="repeated" label="Powtórz nowe hasło" type="password" autocomplete="new-password" />
      <p v-if="mismatch" class="error" role="alert">Wpisane hasła się nie zgadzają</p>
    </ActionForm>
  </SettingsPage>
</template>
