<script setup lang="ts">
import { useAction, useGameQuery } from '@/lib/query'
import content from './content.json'
import StoreView from './StoreView.vue'

const store = useGameQuery((api) => api.tribes.treasury.overview)
const donate = useAction((api) => api.tribes.treasury.donate)
const withdraw = useAction((api) => api.tribes.treasury.withdraw)
</script>

<template>
  <StoreView title="Skarbiec klanowy" :prose="content.treasury" :query="store" :donate="donate" :withdraw="withdraw" />
</template>
