<script setup lang="ts">
import {
  formatNumber,
  RESOURCE_GROUP_LABELS,
  RESOURCE_GROUPS,
  RESOURCE_LABELS,
  type Resource,
  type ResourceGroup,
  resourceIcon,
} from '@orodlin/shared'
import { useGameQuery } from '@/lib/query'
import { GamePage, PageSection, StatList } from '@/ui'
import RichesTabs from './RichesTabs.vue'

const riches = useGameQuery((api) => api.equipment.riches)
const groups = Object.entries(RESOURCE_GROUPS) as [ResourceGroup, readonly Resource[]][]
</script>

<template>
  <GamePage v-slot="{ data }" title="Bogactwa" :query="riches">
    <RichesTabs />
    <p>Tutaj znajduje się spis posiadanego przez Ciebie złota oraz różnych minerałów.</p>
    <div class="columns">
      <PageSection title="Bogactwa">
        <StatList
          label="Bogactwa"
          :items="[
            { label: 'Sztuki złota', value: formatNumber(data.gold) },
            { label: 'Sztuki złota w Skarbcu', value: formatNumber(data.bank) },
            { label: 'Fragmenty map', value: formatNumber(data.mapPieces) },
          ]"
        />
      </PageSection>
      <PageSection v-for="[group, resources] in groups" :key="group" :title="RESOURCE_GROUP_LABELS[group]">
        <dl class="stats" :aria-label="RESOURCE_GROUP_LABELS[group]">
          <template v-for="resource in resources" :key="resource">
            <dt>
              <img class="icon" :src="`/images/icons/minerals/medium/${resourceIcon(resource)}`" alt="" />
              {{ RESOURCE_LABELS[resource] }}
            </dt>
            <dd>{{ formatNumber(data.resources[resource]) }}</dd>
          </template>
        </dl>
      </PageSection>
    </div>
  </GamePage>
</template>
