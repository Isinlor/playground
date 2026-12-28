<script setup lang="ts">
import {
  formatDecimal,
  formatNumber,
  OUTPOST_BONUSES,
  type OutpostBonus,
  VETERAN_MORALE,
} from '@orodlin/shared'
import { ref } from 'vue'
import { useAction, useGameQuery } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import { ActionForm, AmountField, GamePage, PageSection, RichText, SelectField, StatList } from '@/ui'
import content from './content.json'
import OutpostTabs from './OutpostTabs.vue'

type State = Outputs['outposts']['headquarters']
const state = useGameQuery((api) => api.outposts.headquarters)
const bonus = ref<OutpostBonus | null>('attack')
const by = ref<number | null>(null)
const addBonus = useAction((api) => api.outposts.addBonus, { onSuccess: () => (by.value = null) })

const BONUS_OPTIONS = Object.entries(OUTPOST_BONUSES).map(([value, label]) => ({
  value: value as OutpostBonus,
  label,
}))
const withFree = (count: number, free: number) => `${formatNumber(count)} (wolne: ${formatNumber(free)})`
const army = (data: State) => [
  { label: 'Liczba ziem', value: formatNumber(data.size) },
  { label: 'Punktów Akcji', value: formatDecimal(data.turns) },
  { label: 'Sztuk złota', value: formatNumber(data.gold) },
  { label: 'Piechurów', value: withFree(data.warriors, data.free.troops) },
  { label: 'Łuczników', value: withFree(data.archers, data.free.troops) },
  { label: 'Barykad', value: withFree(data.barricades, data.free.machines) },
  { label: 'Katapult', value: withFree(data.catapults, data.free.machines) },
  {
    label: 'Legowiska bestii',
    value: `${data.lairs} (zajęte: ${data.beasts.count}, maksymalnie: ${data.maxLairs})`,
  },
  ...(data.beasts.count
    ? [
        {
          label: 'Bestie',
          value: `łączna siła: ${data.beasts.attack}, obrona: ${data.beasts.defence}, po ich śmierci morale przeciwnika wzrośnie o ${data.beasts.morale}`,
        },
      ]
    : []),
  {
    label: 'Kwatery Weteranów',
    value: `${data.barracks} (zajęte: ${data.veterans.count}, maksymalnie: ${data.maxBarracks})`,
  },
  ...(data.veterans.count
    ? [
        {
          label: 'Weterani',
          value: `łączna siła: ${data.veterans.attack}, obrona: ${data.veterans.defence}, premia do morale Twoich wojsk: ${data.veterans.count * VETERAN_MORALE}`,
        },
      ]
    : []),
  { label: 'Zmęczenie armii', value: `${data.fatigue}%` },
  { label: 'Morale armii', value: `${formatDecimal(data.morale)} (${data.moraleName})` },
  { label: 'Koszt', value: `${formatNumber(data.upkeep)} sztuk złota na dzień` },
]
const bonuses = (data: State) => [
  { label: OUTPOST_BONUSES.attack, value: `+${data.attackBonus}%` },
  { label: OUTPOST_BONUSES.defence, value: `+${data.defenceBonus}%` },
  { label: OUTPOST_BONUSES.tax, value: `+${data.taxBonus}%` },
  { label: OUTPOST_BONUSES.losses, value: `-${data.lossesBonus}%` },
  { label: OUTPOST_BONUSES.upkeep, value: `-${data.upkeepBonus}%` },
]
</script>

<template>
  <GamePage v-slot="{ data }" title="Kwatera Główna" :query="state">
    <OutpostTabs />
    <RichText :source="content.headquarters" />
    <PageSection title="Informacje o strażnicy">
      <StatList label="Informacje o strażnicy" :items="army(data)" />
    </PageSection>
    <PageSection title="Premie dowódcy">
      <StatList label="Premie dowódcy" :items="bonuses(data)" />
      <ActionForm
        v-if="data.spareBonus > 0"
        inline
        :action="addBonus"
        :input="{ bonus, by }"
        submit="Dodaj premię"
      >
        <AmountField v-model="by" name="by" label="O ile" :max="data.spareBonus" />
        <SelectField v-model="bonus" name="bonus" label="Premia" :options="BONUS_OPTIONS" />
      </ActionForm>
      <p v-else class="muted">
        Nie możesz teraz podnieść żadnej premii. Twoja umiejętność dowodzenia:
        {{ formatDecimal(data.leadership) }}.
      </p>
    </PageSection>
  </GamePage>
</template>
