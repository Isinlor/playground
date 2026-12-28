<script setup lang="ts">
import { useGameQuery } from '@/lib/query'
import MonsterForm from './MonsterForm.vue'

const props = defineProps<{ id: number }>()
const monster = useGameQuery((api) => api.admin.catalogue.monster, { id: props.id })
</script>

<template>
  <MonsterForm v-if="monster.data.value" :monster="monster.data.value" />
</template>
