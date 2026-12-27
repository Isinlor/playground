<script setup lang="ts">
import { computed } from 'vue'
import { useGameQuery } from '@/lib/query'
import { GamePage, PageSection, PlayerLink, RichText, TabBar } from '@/ui'
import content from './content.json'
import { shelfTabs } from './shelves'

const court = useGameQuery((api) => api.court.home)
const world = useGameQuery((api) => api.shell.world)
const scenery = computed(() => content.approach[(world.data.value?.day ?? 0) % content.approach.length]!)
</script>

<template>
  <GamePage v-slot="{ data }" title="Gmach Sądu" :query="court">
    <TabBar label="Sąd" :tabs="shelfTabs" />
    <RichText :source="scenery" />
    <PageSection title="Skład Sądu">
      <div class="columns">
        <div v-for="group in [
          { name: 'Sędziowie', people: data.judges },
          { name: 'Ławnicy', people: data.aldermen },
          { name: 'Prawnicy', people: data.lawyers },
        ]" :key="group.name">
          <h3>{{ group.name }}</h3>
          <ul v-if="group.people.length" :aria-label="group.name">
            <li v-for="player in group.people" :key="player.id"><PlayerLink :player="player" /></li>
          </ul>
          <p v-else class="muted">Nikt nie pełni teraz tej funkcji.</p>
        </div>
      </div>
    </PageSection>
  </GamePage>
</template>
