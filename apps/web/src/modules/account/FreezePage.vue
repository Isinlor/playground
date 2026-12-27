<script setup lang="ts">
import { ref } from 'vue'
import { useAction } from '@/lib/query'
import { ActionForm, AmountField } from '@/ui'
import SettingsPage from './SettingsPage.vue'

const freeze = useAction((api) => api.account.freeze)
const days = ref<number | null>(null)
</script>

<template>
  <SettingsPage title="Zamrożenie konta">
    <p>
      Tutaj możesz zamrozić swoje konto na określony czas. W tym czasie nie będziesz mógł na nie wejść, ale również nie
      będziesz mógł być okradziony czy też zaatakowany. Niestety, nie ma możliwości zamrożenia również Twojej
      strażnicy. Na zamrożone konto nie przychodzi energia co reset. Maksymalny czas blokady to 21 dni. Blokada
      rozpoczyna się od zaraz.
    </p>
    <ActionForm
      :action="freeze"
      :input="{ days }"
      submit="Zablokuj"
      variant="danger"
      confirm="Zostaniesz wylogowany i nie wejdziesz do gry aż do końca blokady. Zamrozić konto?"
    >
      <AmountField v-model="days" name="days" label="Na ile dni chcesz zablokować konto" />
    </ActionForm>
  </SettingsPage>
</template>
