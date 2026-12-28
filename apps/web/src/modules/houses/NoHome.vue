<script setup lang="ts">
import { PLACES } from '@orodlin/shared'
import { RouterLink } from 'vue-router'
</script>

<template>
  <p class="empty">
    Nie masz domu w tym mieście! Możesz <RouterLink :to="`${PLACES.houses.path}/ziemia`">kupić ziemię</RouterLink> i go
    wybudować albo poszukać czegoś wśród
    <RouterLink :to="`${PLACES.houses.path}/na-sprzedaz`">domów na sprzedaż</RouterLink>.
  </p>
</template>
