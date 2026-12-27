<script setup lang="ts">
import { ref } from 'vue'
import { useMe } from '@/lib/me'
import { useAction } from '@/lib/query'
import { ActionForm, TextField } from '@/ui'
import SettingsPage from './SettingsPage.vue'

const { me } = useMe()
const rename = useAction((api) => api.account.rename)
const name = ref(me.value?.name ?? '')
</script>

<template>
  <SettingsPage title="Zmień imię">
    <ActionForm :action="rename" :input="{ name }" submit="Zmień">
      <TextField
        v-model="name"
        name="name"
        label="Nowe imię"
        :maxlength="25"
        autocomplete="off"
        hint="Od 3 do 25 znaków. Każdy wyraz zaczyna się wielką literą; dozwolone są litery (także polskie) i apostrof."
      />
    </ActionForm>
    <p class="muted">Władze krainy widzą historię zmian imienia.</p>
  </SettingsPage>
</template>
