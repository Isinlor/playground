<script setup lang="ts">
import { formatDecimal } from '@orodlin/shared'
import { ref } from 'vue'
import type { GameAction } from '@/lib/query'
import { ActionForm, AmountField, GameMeter, PageSection } from '@/ui'

/** Przedmiot, nad którym gracz już pracuje; dopóki go nie skończy, nie zacznie następnego. */
defineProps<{
  work: { name: string; percent: number; energyLeft: number }
  energy: number
  action: GameAction<{ energy: number }>
}>()
const spent = ref<number | null>(null)
</script>

<template>
  <PageSection title="Zaczęta praca">
    <p>
      Obecnie wykonujesz <strong>{{ work.name }}</strong>. Aby kontynuować pracę, podaj, ile energii chcesz na nią
      przeznaczyć. Potrzeba jeszcze {{ formatDecimal(work.energyLeft) }} energii.
    </p>
    <GameMeter label="Postęp" :value="work.percent" :max="100" />
    <ActionForm inline :action="action" :input="{ energy: spent }" submit="Pracuj dalej" @done="spent = null">
      <AmountField
        v-model="spent"
        name="energy"
        label="Energia"
        :max="Math.min(Math.ceil(work.energyLeft), Math.floor(energy))"
      />
    </ActionForm>
  </PageSection>
</template>
