<script setup lang="ts">
import type { Listing } from './listing'

/** Filtry listy z `useListing`: pola w slocie, pod nimi „Pokaż” i „Resetuj”. */
defineProps<{ listing: Listing; label?: string }>()
</script>

<template>
  <form class="form inline" :aria-label="label ?? 'Filtry'" novalidate @submit.prevent="listing.apply()">
    <slot />
    <div class="actions">
      <button type="submit" class="btn">Pokaż</button>
      <button type="button" class="btn quiet" @click="listing.clear()">Resetuj</button>
    </div>
  </form>
</template>
