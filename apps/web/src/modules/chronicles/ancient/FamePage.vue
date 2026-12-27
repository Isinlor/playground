<script setup lang="ts">
import { RouterLink } from 'vue-router'
import { useGameQuery } from '@/lib/query'
import { GamePage, PageSection } from '@/ui'
import { REALMS, type Realm } from './realms'

const props = defineProps<{ realm: Realm }>()
const fame = useGameQuery((api) => api.chronicles.ancient.fame, { realm: props.realm })
</script>

<template>
  <GamePage v-slot="{ data }" :title="`Bohaterowie ${REALMS[realm].genitive}`" :query="fame">
    <PageSection title="Galeria Bohaterów">
      <ul class="cards">
        <li v-for="hero in data.heroes" :key="hero.name" class="card">
          <h3>{{ hero.name }}</h3>
          <p>{{ hero.fame }}</p>
        </li>
      </ul>
    </PageSection>
    <PageSection title="Budowniczy Astralnej Machiny">
      <dl class="stats">
        <template v-for="era in data.astral" :key="era.era">
          <dt>Era {{ era.era }}</dt>
          <dd>{{ era.tribes.join(', ') }}</dd>
        </template>
      </dl>
    </PageSection>
    <RouterLink to="/pradawne-kroniki">Wróć do pulpitu</RouterLink>
  </GamePage>
</template>
