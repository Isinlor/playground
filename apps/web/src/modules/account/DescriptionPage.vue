<script setup lang="ts">
import { ref } from 'vue'
import { useMe } from '@/lib/me'
import { useAction } from '@/lib/query'
import { ActionForm, TextField } from '@/ui'
import SettingsPage from './SettingsPage.vue'

const { me } = useMe()
const change = useAction((api) => api.account.setDescription)
const description = ref(me.value?.description ?? '')
</script>

<template>
  <SettingsPage title="Opis postaci">
    <p>
      Tutaj możesz zmienić opis swojej postaci. Będzie widoczny w dymku po wskazaniu Twojego imienia oraz na liście osób
      przemierzających krainę. Opis może mieć maksymalnie 100 znaków.
    </p>
    <ActionForm :action="change" :input="{ description }" submit="Zmień">
      <TextField
        v-model="description"
        name="description"
        label="Twój opis"
        :maxlength="100"
        autocomplete="off"
        hint="Zostaw puste pole, żeby usunąć opis."
      />
    </ActionForm>
  </SettingsPage>
</template>
