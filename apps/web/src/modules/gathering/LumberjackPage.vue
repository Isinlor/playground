<script setup lang="ts">
import { PLACES } from '@orodlin/shared'
import { reactive } from 'vue'
import { RouterLink } from 'vue-router'
import { useAction, useGameQuery } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import { ActionForm, AmountField, GamePage, RichText, SelectField } from '@/ui'

type Wood = Outputs['gathering']['lumberjack']['kinds'][number]
const WOOD_LABELS: Record<Wood, string> = {
  pine: 'sosnowe',
  hazel: 'leszczynowe',
  yew: 'cisowe',
  elm: 'wiązowe',
}

const forest = useGameQuery((api) => api.gathering.lumberjack)
const chop = useAction((api) => api.gathering.chopWood)
const work = reactive<{ kind: Wood | null; amount: number | null }>({ kind: 'pine', amount: null })
</script>

<template>
  <GamePage v-slot="{ data }" :title="PLACES.lumberjack.label" :query="forest">
    <RichText v-if="data.obstacle" :source="data.obstacle" />
    <ActionForm v-else submit="Rąb drewno" :action="chop" :input="work">
      <SelectField
        v-model="work.kind"
        name="kind"
        label="Na jakim rodzaju drewna chcesz się skupić?"
        :options="data.kinds.map((kind) => ({ value: kind, label: WOOD_LABELS[kind] }))"
      />
      <AmountField
        v-model="work.amount"
        name="amount"
        label="Ile energii przeznaczasz na wyrąb drewna"
        :max="data.energy"
      />
    </ActionForm>
    <p><RouterLink :to="PLACES.forest.path">Wróć do lasu</RouterLink></p>
  </GamePage>
</template>
