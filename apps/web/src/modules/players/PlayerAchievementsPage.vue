<script setup lang="ts">
import { formatNumber } from '@orodlin/shared'
import { RouterLink } from 'vue-router'
import { formatDateTime } from '@/lib/dates'
import { useGameQuery } from '@/lib/query'
import { GameMeter, GamePage, PageSection, PlayerLink } from '@/ui'
import { medalImage } from './labels'

const props = defineProps<{ id: number }>()
const achievements = useGameQuery(
  (api) => api.players.achievements,
  () => ({ id: props.id }),
)
</script>

<template>
  <GamePage v-slot="{ data }" title="Osiągnięcia gracza" :query="achievements">
    <p>
      <template v-if="data.isMe">Przeglądasz swoje osiągnięcia.</template>
      <template v-else>Przeglądasz osiągnięcia gracza <PlayerLink :player="data.player" />.</template>
      Możesz wrócić <RouterLink to="/osiagniecia">do menu głównego</RouterLink> lub
      <RouterLink to="/osiagniecia/krainy">przejrzeć osiągnięcia całej krainy</RouterLink>.
    </p>
    <PageSection v-for="section in data.sections" :key="section.key" :title="section.name">
      <article v-for="group in section.groups" :key="group.name" class="card group" :aria-label="group.name">
        <h3>{{ group.name }}</h3>
        <p>{{ group.hint }}:</p>
        <ul class="medals">
          <li v-for="level in group.levels" :key="level.key" :class="{ earned: level.earnedAt }">
            <RouterLink :to="`/osiagniecia/krainy/${level.key}`">
              <img
                :src="level.earnedAt ? medalImage(level.icon) : '/images/achievments/rewers.png'"
                alt=""
              />
              {{ level.title }}
            </RouterLink>
            <span v-if="level.earnedAt">Data otrzymania: {{ formatDateTime(level.earnedAt) }}</span>
            <GameMeter
              v-else-if="level.progress !== null"
              :label="level.title"
              :value="level.progress"
              :max="level.goal"
            />
            <span v-else>{{ formatNumber(level.goal) }}</span>
          </li>
        </ul>
      </article>
    </PageSection>
  </GamePage>
</template>

<style scoped>
.group {
  margin-bottom: 0.75rem;
}
.medals {
  display: grid;
  grid-template-columns: repeat(auto-fit, minmax(11rem, 1fr));
  gap: 0.75rem;
  margin: 0;
  padding: 0;
  list-style: none;
  text-align: center;

  a,
  img {
    display: block;
  }
  img {
    height: 4rem;
    margin: 0 auto 0.25rem;
  }
}
</style>
