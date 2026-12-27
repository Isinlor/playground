<script setup lang="ts">
import { computed } from 'vue'
import { RouterLink } from 'vue-router'
import { useGameQuery } from '@/lib/query'
import { GamePage, RichText } from '@/ui'
import content from './content.json'
import FaithStatus from './FaithStatus.vue'
import TempleTabs from './TempleTabs.vue'

const temple = useGameQuery((api) => api.temple.overview)
const scenery = computed(() => {
  const { town, genitive } = temple.data.value ?? {}
  if (town !== 'altara') return content.ardulith
  return genitive
    ? `Witaj w świątyni. Możesz tutaj modlić się do ${genitive}. ${content.rule}`
    : `Witaj w świątyni. ${content.rule}`
})
</script>

<template>
  <GamePage title="Świątynia" :query="temple" v-slot="{ data }">
    <TempleTabs />
    <RichText :source="scenery" />
    <FaithStatus :temple="data" />
    <p>
      W bocznej nawie znajduje się <RouterLink to="/kaplica">kaplica ślubów</RouterLink>.
    </p>
  </GamePage>
</template>
