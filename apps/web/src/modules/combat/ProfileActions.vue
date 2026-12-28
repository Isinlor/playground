<script setup lang="ts">
import { ref } from 'vue'
import { useAction } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import { ActionButton } from '@/ui'
import FightReport from './FightReport.vue'

/** Atak na gracza prosto z jego profilu. */
defineProps<{ profile: Outputs['players']['profile'] }>()
const fight = ref<Outputs['combat']['arena']['attack'] | null>(null)
const attack = useAction((api) => api.combat.arena.attack, { onSuccess: (result) => (fight.value = result) })
</script>

<template>
  <p v-if="profile.canAttack">
    <ActionButton variant="danger" :action="attack" :input="{ playerId: profile.ref.id }">Atak</ActionButton>
  </p>
  <FightReport v-if="fight" :report="fight.report" :summary="fight.summary" />
</template>
