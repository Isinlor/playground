<script setup lang="ts">
import { formatDecimal, formatNumber, LOCATION_LABELS } from '@orodlin/shared'
import { ref } from 'vue'
import { RouterLink } from 'vue-router'
import { useAction, useGameQuery } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import { ActionButton, GamePage, PageSection, RichText } from '@/ui'
import content from './content.json'

const stable = useGameQuery((api) => api.exploration.stable.overview)
const travel = useAction((api) => api.exploration.stable.travel)
const followOldMan = useAction((api) => api.exploration.stable.followOldMan)
const enterPlane = useAction((api) => api.portal.plane.enter)
const refused = ref(false)

type Stable = Outputs['exploration']['stable']['overview']
const description = ({ location }: Stable): string =>
  location === 'altara' || location === 'town3' ? content.stable[location] : content.stable.outside
</script>

<template>
  <GamePage
    v-slot="{ data }"
    :title="stable.data.value?.location === 'town3' ? 'Port' : 'Stajnia'"
    :query="stable"
  >
    <p v-if="data.location === 'travel'">
      Podróż trwa, a na drodze czekają bandyci. <RouterLink to="/walka">Wróć do walki</RouterLink>
    </p>
    <p v-else-if="data.dead">Nie możesz podróżować, bo nie ma w tobie życia.</p>
    <template v-else>
      <RichText :source="description(data)" />
      <PageSection title="Dokąd jedziesz?">
        <p class="muted">
          Masz {{ formatDecimal(data.energy) }} energii i {{ formatNumber(data.gold) }} sztuk złota. Na drogach grasują
          bandyci, tylko portal prowadzi prosto do celu.
        </p>
        <ul class="cards">
          <li v-for="route in data.departures" :key="route.to" class="card">
            <h3>{{ LOCATION_LABELS[route.to] }}</h3>
            <ul class="fares">
              <li v-if="route.caravan">
                <ActionButton :action="travel" :input="{ to: route.to, means: 'caravan' }" variant="link">
                  {{ route.bySea ? 'Płyń na statku handlowym' : 'Podróżuj z karawaną' }}
                </ActionButton>
                <span class="muted">
                  {{ formatNumber(route.caravan.gold) }} sztuk złota i {{ route.caravan.energy }} energii
                </span>
              </li>
              <li v-if="route.walk">
                <ActionButton :action="travel" :input="{ to: route.to, means: 'walk' }" variant="link">
                  {{ route.bySea ? 'Pracuj na statku rybackim' : 'Idź na piechotę' }}
                </ActionButton>
                <span class="muted">{{ formatDecimal(route.walk.energy) }} energii</span>
              </li>
              <li>
                <ActionButton :action="travel" :input="{ to: route.to, means: 'teleport' }" variant="link">
                  Teleportacja
                </ActionButton>
                <span class="muted">{{ formatNumber(route.teleport) }} sztuk złota</span>
              </li>
            </ul>
          </li>
        </ul>
      </PageSection>
      <PageSection v-if="data.oldMan" title="Dziwny starzec">
        <RichText :source="refused ? content.stable.oldManLeaves : content.stable.oldMan" />
        <div v-if="!refused" class="actions">
          <ActionButton :action="followOldMan">Tak</ActionButton>
          <button type="button" class="btn quiet" @click="refused = true">Nie</button>
        </div>
      </PageSection>
      <PageSection v-if="data.planes.length" title="Magiczne portale">
        <RichText :source="content.stable.planes" />
        <div class="actions">
          <ActionButton
            v-for="plane in data.planes"
            :key="plane.tier"
            :action="enterPlane"
            :input="{ tier: plane.tier }"
            :confirm="`${plane.name}: przejście zużyje mapę, a po drugiej stronie czeka strażnik. Wchodzisz?`"
            variant="quiet"
          >
            {{ plane.name }}{{ plane.amount > 1 ? ` (${plane.amount})` : '' }}
          </ActionButton>
        </div>
      </PageSection>
    </template>
  </GamePage>
</template>

<style scoped>
.fares {
  display: grid;
  gap: 0.5rem;
  margin: 0;
  padding: 0;
  list-style: none;

  .muted {
    display: block;
  }
}
</style>
