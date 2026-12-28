<script setup lang="ts">
import type { Permission } from '@orodlin/shared'
import { computed } from 'vue'
import { useMe } from '@/lib/me'
import { GamePage } from '@/ui'

/** Strona władz złożona z samych formularzy. Gdy pobiera dane, odmowę zgłasza serwer i wystarcza `GamePage`. */
const props = defineProps<{ title: string; can: readonly Permission[] }>()
const user = useMe()
const allowed = computed(() => props.can.some(user.can))
</script>

<template>
  <GamePage :title="title">
    <slot v-if="allowed" />
    <p v-else role="alert">Nie masz uprawnień, by tu wejść.</p>
  </GamePage>
</template>
