<script setup lang="ts">
import { formatNumber, PLACES } from '@orodlin/shared'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionButton, GamePage, RichText } from '@/ui'
import content from './content.json'

const poorhouse = useGameQuery((api) => api.gathering.poorhouse)
const sleep = useAction((api) => api.gathering.sleepInPoorhouse, {
  onSuccess: () => window.location.assign('/'),
})
const [before, after] = content.poorhouse
</script>

<template>
  <GamePage v-slot="{ data }" :title="PLACES.poorhouse.label" :query="poorhouse">
    <RichText :source="`${before} ${formatNumber(data.price)} ${after}`" />
    <div class="actions">
      <ActionButton :action="sleep" :input="undefined">Odpocznij</ActionButton>
    </div>
  </GamePage>
</template>
