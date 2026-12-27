<script setup lang="ts">
import { formatDecimal } from '@orodlin/shared'
import { ref } from 'vue'
import { RouterLink } from 'vue-router'
import { useMe } from '@/lib/me'
import { useAction, useGameQuery } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import { ActionButton, AmountField, DataTable, GamePage, PlayerLink } from '@/ui'
import FightReport from './FightReport.vue'

const { me } = useMe()
const minLevel = ref<number | null>(me.value?.level ?? 1)
const maxLevel = ref<number | null>(me.value?.level ?? 1)
/** Zakres, dla którego pokazujemy listę; null = poziom gracza. */
const range = ref<{ minLevel: number; maxLevel: number } | null>(null)
const rivals = useGameQuery((api) => api.combat.arena.rivals, range)

const fight = ref<Outputs['combat']['arena']['attack'] | null>(null)
const attack = useAction((api) => api.combat.arena.attack, { onSuccess: (result) => (fight.value = result) })

function show() {
  if (minLevel.value && maxLevel.value) range.value = { minLevel: minLevel.value, maxLevel: maxLevel.value }
}
</script>

<template>
  <GamePage v-slot="{ data }" title="Rywale" :query="rivals">
    <FightReport v-if="fight" :report="fight.report" :summary="fight.summary" />
    <p>Oto osoby, które możesz spotkać na arenie. Zaatakować wolno kogoś na twoim poziomie lub wyższym.</p>
    <form class="form inline" novalidate @submit.prevent="show">
      <AmountField v-model="minLevel" label="Od poziomu" />
      <AmountField v-model="maxLevel" label="Do poziomu" />
      <div class="actions"><button type="submit" class="btn quiet">Pokaż</button></div>
    </form>
    <DataTable
      label="Rywale"
      :columns="[
        { key: 'player', label: 'Imię', value: (row) => row.player.name, sortable: true },
        { key: 'level', label: 'Poziom', numeric: true, sortable: true },
        { key: 'tribeName', label: 'Klan', sortable: true },
        { key: 'energy', label: 'Energia', numeric: true },
        { key: 'attack', label: '' },
      ]"
      :rows="data"
      :row-key="(row) => row.id"
      empty="Nikogo takiego tu teraz nie ma."
    >
      <template #player="{ row }"><PlayerLink :player="row.player" /></template>
      <template #tribeName="{ row }">{{ row.tribeName ?? '-' }}</template>
      <template #energy="{ row }">{{ formatDecimal(row.energy) }}</template>
      <template #attack="{ row }">
        <ActionButton variant="danger small" :action="attack" :input="{ playerId: row.id }">Atakuj</ActionButton>
      </template>
    </DataTable>
    <p><RouterLink to="/arena">Wróć na arenę</RouterLink></p>
  </GamePage>
</template>
