<script setup lang="ts">
import { type Resource, TRIBE_BUILDINGS, type TribeBuildingType } from '@orodlin/shared'
import { useAction, useGameQuery } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import { ActionButton, GameMeter, PageSection, ResourceAmount } from '@/ui'
import BuildingSite from './BuildingSite.vue'
import TribePage from './TribePage.vue'

type Workshop = Outputs['tribes']['workshop']['overview']
const workshop = useGameQuery((api) => api.tribes.workshop.overview)
const start = useAction((api) => api.tribes.workshop.start)

const costOf = (type: TribeBuildingType) => {
  const { gold, resources } = TRIBE_BUILDINGS[type]
  return Object.entries({ gold, ...resources }).filter(([, amount]) => amount > 0) as [
    Resource | 'gold',
    number,
  ][]
}
const requirementsOf = (type: TribeBuildingType) =>
  Object.entries(TRIBE_BUILDINGS[type].requires).map(([required, level]) => ({
    key: required,
    label: TRIBE_BUILDINGS[required as TribeBuildingType].label,
    level,
  }))
const affordable = (data: Workshop, type: TribeBuildingType) =>
  costOf(type).every(([goods, amount]) => data.stock[goods] >= amount)
</script>

<template>
  <TribePage v-slot="{ data }" title="Warsztat" :query="workshop">
    <p>
      Warsztat jest budynkiem, w którym przeprowadza się niezbędne działania do budowy pozostałych budowli. Poniżej
      wyświetlona jest lista budynków, jakie są aktualnie możliwe do postawienia. Za każdy poświęcony punkt energii
      dostaniesz punkty doświadczenia.
    </p>
    <PageSection title="Trwające budowy">
      <p v-if="!data.inProgress.length" class="empty">Klan niczego teraz nie buduje.</p>
      <ul v-else class="cards">
        <li v-for="site in data.inProgress" :key="site.type" class="card">
          <h3>{{ TRIBE_BUILDINGS[site.type].label }}</h3>
          <GameMeter
            :label="`Postęp budowy: ${TRIBE_BUILDINGS[site.type].label}`"
            :value="TRIBE_BUILDINGS[site.type].energy - site.energyNeeded"
            :max="TRIBE_BUILDINGS[site.type].energy"
          />
          <p>Potrzebna energia: {{ site.energyNeeded }}</p>
          <BuildingSite :type="site.type" :needed="site.energyNeeded" :energy="data.energy" />
        </li>
      </ul>
    </PageSection>
    <PageSection title="Dostępne budynki">
      <p v-if="!data.available.length" class="empty">Klan ma już wszystko, co można teraz zbudować.</p>
      <ul v-else class="cards">
        <li v-for="{ type, level } in data.available" :key="type" class="card">
          <h3>
            {{ TRIBE_BUILDINGS[type].label }}
            <span v-if="TRIBE_BUILDINGS[type].max > 1" class="badge">{{ level }} / {{ TRIBE_BUILDINGS[type].max }}</span>
          </h3>
          <p>{{ TRIBE_BUILDINGS[type].description }}</p>
          <p v-if="requirementsOf(type).length" class="muted">
            Wymagania:
            {{ requirementsOf(type).map(({ label, level: needed }) => (needed > 1 ? `${label} (poziom ${needed})` : label)).join(', ') }}
          </p>
          <p class="actions">
            <ResourceAmount v-for="[goods, amount] in costOf(type)" :key="goods" :resource="goods" :amount="amount" />
          </p>
          <p>Potrzebna energia: {{ TRIBE_BUILDINGS[type].energy }}</p>
          <ActionButton
            v-if="data.canStart"
            :action="start"
            :input="{ type }"
            :variant="affordable(data, type) ? 'small' : 'quiet small'"
            confirm="Jesteś pewien, że chcesz rozpocząć budowę tego budynku?"
          >
            Rozpocznij budowę
          </ActionButton>
        </li>
      </ul>
    </PageSection>
  </TribePage>
</template>
