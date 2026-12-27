<script setup lang="ts">
import { RouterLink } from 'vue-router'
import { useGameQuery } from '@/lib/query'
import { GamePage, PlayerLink } from '@/ui'
import FightReport from './FightReport.vue'

const props = defineProps<{ id: number }>()
const report = useGameQuery(
  (api) => api.combat.fightLogs.report,
  () => ({ id: props.id }),
)
</script>

<template>
  <GamePage v-slot="{ data }" title="Przebieg walki" :query="report">
    <h2><PlayerLink :player="data.attacker" /> kontra <PlayerLink :player="data.defender" /></h2>
    <FightReport title="Kolejne ciosy" :report="data.lines" />
    <p v-if="data.winner === 'none'">Walka pozostała nierozstrzygnięta.</p>
    <p v-else>Zwycięża <PlayerLink :player="data.winner === 'attacker' ? data.attacker : data.defender" />!</p>
    <p><RouterLink to="/historia-walk">Wróć do historii walk</RouterLink></p>
  </GamePage>
</template>
