<script setup lang="ts">
import { RouterLink } from 'vue-router'
import { useGameQuery } from '@/lib/query'
import { GamePage, PageSection } from '@/ui'
import { REALMS, type Realm } from './realms'
import ScrollList from './ScrollList.vue'

const props = defineProps<{ realm: Realm }>()
const library = useGameQuery((api) => api.chronicles.ancient.library, { realm: props.realm })
</script>

<template>
  <GamePage v-slot="{ data }" :title="`Biblioteka ${REALMS[realm].genitive}`" :query="library">
    <div class="columns">
      <PageSection title="Opowiadania">
        <ScrollList :collection="`${realm}-library`" :scrolls="data.tales" label="Opowiadania" />
      </PageSection>
      <PageSection title="Poezja">
        <ScrollList :collection="`${realm}-library`" :scrolls="data.poetry" label="Poezja" />
      </PageSection>
    </div>
    <RouterLink to="/pradawne-kroniki">Wróć do pulpitu</RouterLink>
  </GamePage>
</template>
