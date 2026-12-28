<script setup lang="ts">
import { OUTPOST_PRICE } from '@orodlin/shared'
import { RouterLink } from 'vue-router'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionButton, GamePage, PageSection, RichText } from '@/ui'
import content from './content.json'
import OutpostTabs from './OutpostTabs.vue'

const gate = useGameQuery((api) => api.outposts.gate)
const buy = useAction((api) => api.outposts.buy)
</script>

<template>
  <GamePage v-slot="{ data }" title="Strażnica" :query="gate">
    <template v-if="data.owned">
      <OutpostTabs />
      <RichText :source="content.welcome" />
      <PageSection title="Dziedziniec"><RichText :source="content.guide" /></PageSection>
    </template>
    <template v-else>
      <p>
        Nie masz dostępu do strażnicy! Za {{ OUTPOST_PRICE }} sztuk złota możesz wykupić kawałek ziemi pod nią.
      </p>
      <div class="actions">
        <ActionButton :action="buy" :input="undefined">Kupuję</ActionButton>
        <RouterLink to="/miasto">Nie, dzięki</RouterLink>
      </div>
    </template>
  </GamePage>
</template>
