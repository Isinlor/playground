<script setup lang="ts">
import { TabBar } from '@/ui'

const TABS = [
  { to: '/swiatynia', label: 'Nawa główna' },
  { to: '/swiatynia/sluzba', label: 'Pracuj dla świątyni' },
  { to: '/swiatynia/modlitwa', label: 'Módl się do boga' },
  { to: '/swiatynia/panteon', label: 'Panteon Orodlin' },
]
</script>

<template>
  <TabBar label="Świątynia" :tabs="TABS" />
</template>
