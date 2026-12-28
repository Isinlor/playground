<script setup lang="ts">
import { computed } from 'vue'
import { useRoute } from 'vue-router'
import { useAction } from '@/lib/query'
import { ActionButton, GamePage } from '@/ui'

const route = useRoute()
const token = computed(() => String(route.query.token ?? ''))
const confirm = useAction((api) => api.account.confirmEmailChange)
</script>

<template>
  <GamePage title="Potwierdzenie adresu e-mail">
    <p>Potwierdź, że chcesz używać w Orodlinie adresu, na który przyszedł ten list.</p>
    <ActionButton :action="confirm" :input="{ token }">Zmień adres e-mail</ActionButton>
  </GamePage>
</template>
