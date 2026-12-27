<script setup lang="ts">
import { useAction } from '@/lib/query'
import { ActionButton } from '@/ui'
import SettingsPage from './SettingsPage.vue'

const request = useAction((api) => api.account.requestReset)
</script>

<template>
  <SettingsPage title="Resetuj postać">
    <p>
      Tutaj możesz zresetować swoją postać. Na Twój adres e-mail zostanie wysłany specjalny odnośnik. Dopiero po jego
      otwarciu i potwierdzeniu postać zacznie wszystko od nowa.
    </p>
    <p>
      Zostaną jej jedynie <strong>ID</strong>, <strong>imię</strong>, <strong>hasło</strong>,
      <strong>adres e-mail</strong>, <strong>profil (włącznie z zakładkami)</strong>, <strong>reputacja</strong>,
      <strong>osiągnięcia</strong>, <strong>ranga</strong>, <strong>klan</strong>, <strong>wiek</strong>,
      <strong>ekwipunek</strong>, <strong>złoto</strong> oraz <strong>zasoby</strong>.
    </p>
    <ActionButton :action="request" :input="undefined" variant="danger" confirm="Czy chcesz zresetować postać?">
      Resetuj postać
    </ActionButton>
  </SettingsPage>
</template>
