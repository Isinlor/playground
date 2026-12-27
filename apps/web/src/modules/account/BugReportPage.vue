<script setup lang="ts">
import { ref } from 'vue'
import { RouterLink } from 'vue-router'
import { useAction } from '@/lib/query'
import { ActionForm, TextAreaField, TextField } from '@/ui'
import SettingsPage from './SettingsPage.vue'

const report = useAction((api) => api.account.reportBug, {
  onSuccess: () => {
    subject.value = ''
    body.value = ''
  },
})
const subject = ref('')
const body = ref('')
</script>

<template>
  <SettingsPage title="Zgłoś błąd">
    <p>
      Zanim wyślesz zgłoszenie, sprawdź w <RouterLink to="/zmiany">ostatnich zmianach</RouterLink>, czy błąd nie został
      już naprawiony. Napisz, co robiłeś, czego się spodziewałeś i co się stało zamiast tego.
    </p>
    <ActionForm :action="report" :input="{ subject, body }" submit="Wyślij zgłoszenie">
      <TextField v-model="subject" name="subject" label="Temat" :maxlength="40" autocomplete="off" />
      <TextAreaField v-model="body" name="body" label="Opis błędu" :rows="8" :maxlength="5000" />
    </ActionForm>
  </SettingsPage>
</template>
