<script setup lang="ts">
import { formatNumber } from '@orodlin/shared'
import { RichText, StatList } from '@/ui'

defineProps<{
  beast: { name: string; level: number; hp: number; description: string; avatar: string | null }
}>()
</script>

<template>
  <article class="beast" :aria-label="beast.name">
    <img v-if="beast.avatar" :src="`/images/beasts/${beast.avatar}`" :alt="beast.name" />
    <StatList
      label="Cechy potwora"
      :items="[
        { label: 'Poziom potwora', value: beast.level },
        { label: 'Punkty życia', value: formatNumber(beast.hp) },
      ]"
    />
    <RichText v-if="beast.description" :source="beast.description" />
  </article>
</template>

<style scoped>
.beast::after {
  display: block;
  clear: both;
  content: '';
}
img {
  float: right;
  max-width: min(45%, 16rem);
  margin: 0 0 1rem 1rem;
}
</style>
