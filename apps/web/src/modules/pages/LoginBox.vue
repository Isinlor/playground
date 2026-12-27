<script setup lang="ts">
import { ref } from 'vue'
import { RouterLink } from 'vue-router'
import { useFlash } from '@/lib/flash'
import { useAction } from '@/lib/query'
import { ActionForm, GamePanel, TextField } from '@/ui'
import ProviderLinks from '../auth/ProviderLinks.vue'

const flash = useFlash()
const email = ref('')
const password = ref('')
const login = useAction((api) => api.auth.login, {
  onSuccess: () => {
    flash.keepForNextPage()
    // Pełne przeładowanie: żadne dane gościa nie mogą zostać w pamięci.
    window.location.assign('/miasto')
  },
})
</script>

<template>
  <GamePanel title="Brama Królestwa">
    <ActionForm :action="login" :input="{ email, password, remember: false }" submit="Wejdź">
      <TextField v-model="email" name="email" label="E-mail" type="email" autocomplete="username" />
      <TextField v-model="password" name="password" label="Hasło" type="password" autocomplete="current-password" />
      <template #extra><RouterLink to="/zapomniane-haslo">Zapomniałem hasła</RouterLink></template>
    </ActionForm>
    <ProviderLinks />
  </GamePanel>
</template>

<style scoped>
.panel {
  margin: 0;
  color: var(--text);
}
.form {
  margin-bottom: 0.75rem;
}
</style>
