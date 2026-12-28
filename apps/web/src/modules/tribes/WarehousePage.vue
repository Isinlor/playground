<script setup lang="ts">
import { useAction, useGameQuery } from '@/lib/query'
import content from './content.json'
import StoreView from './StoreView.vue'

const store = useGameQuery((api) => api.tribes.warehouse.overview)
const donate = useAction((api) => api.tribes.warehouse.donate)
const withdraw = useAction((api) => api.tribes.warehouse.withdraw)
</script>

<template>
  <StoreView title="Magazyn klanowy" :prose="content.warehouse" :query="store" :donate="donate" :withdraw="withdraw" />
</template>
