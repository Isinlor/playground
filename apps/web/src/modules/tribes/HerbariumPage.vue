<script setup lang="ts">
import { useAction, useGameQuery } from '@/lib/query'
import content from './content.json'
import StoreView from './StoreView.vue'

const store = useGameQuery((api) => api.tribes.herbarium.overview)
const donate = useAction((api) => api.tribes.herbarium.donate)
const withdraw = useAction((api) => api.tribes.herbarium.withdraw)
</script>

<template>
  <StoreView title="Zielnik klanowy" :prose="content.herbarium" :query="store" :donate="donate" :withdraw="withdraw" />
</template>
