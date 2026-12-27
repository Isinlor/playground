<script setup lang="ts">
import { formatDecimal, SKILL_LABELS, STAT_LABELS } from '@orodlin/shared'
import { computed } from 'vue'
import { RouterLink } from 'vue-router'
import { useMe } from '@/lib/me'
import { useGameQuery } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import { GamePage, PageSection, PlayerLink } from '@/ui'
import content from './content/places.json'

type Monument = Outputs['pages']['monuments'][number]['key']
const GROUPS: { title: string; keys: Monument[] }[] = [
  { title: 'Ranking mieszkańców', keys: ['level', 'wins', 'gold'] },
  {
    title: 'Posągi cech',
    keys: ['strength', 'endurance', 'intelligence', 'willpower', 'speed', 'agility'],
  },
  {
    title: 'Posągi umiejętności bojowych',
    keys: ['attack', 'shooting', 'magic', 'dodge', 'leadership'],
  },
  {
    title: 'Posągi umiejętności rzemieślniczych',
    keys: [
      'smithing',
      'fletching',
      'alchemy',
      'herbalism',
      'jewelling',
      'breeding',
      'mining',
      'lumberjacking',
      'smelting',
    ],
  },
]
const LABELS: Record<Monument, string> = {
  ...STAT_LABELS,
  ...SKILL_LABELS,
  level: 'Najwyższy poziom',
  wins: 'Najwięcej zwycięstw',
  gold: 'Najwięcej złota (sakiewka, bank i lokaty)',
}
const monuments = useGameQuery((api) => api.pages.monuments)
const { me } = useMe()
const topOf = computed(() => new Map(monuments.data.value?.map(({ key, top }) => [key, top])))
</script>

<template>
  <GamePage title="Posągi" :query="monuments">
    <p>{{ me?.location === 'town3' ? content.monumentsHarbour : content.monuments }}</p>
    <p class="actions">
      <RouterLink to="/ranking">Ranking mieszkańców (zaawansowany)</RouterLink>
      <RouterLink to="/statystyki-krainy">Statystyki ogólne krainy</RouterLink>
    </p>
    <PageSection v-for="group in GROUPS" :key="group.title" :title="group.title">
      <ul class="cards">
        <li v-for="key in group.keys" :key="key" class="card">
          <h3 :id="`posag-${key}`">{{ LABELS[key] }}</h3>
          <ol :aria-labelledby="`posag-${key}`">
            <li v-for="row in topOf.get(key)" :key="row.player.id">
              <PlayerLink :player="row.player" /> <strong>{{ formatDecimal(row.value) }}</strong>
            </li>
          </ol>
        </li>
      </ul>
    </PageSection>
  </GamePage>
</template>
