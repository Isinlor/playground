<script setup lang="ts">
import { TabBar } from '@/ui'

const TABS = [
  { to: '/chowance', label: 'Polana' },
  { to: '/chowance/moje', label: 'Moje chowańce' },
  { to: '/chowance/arena', label: 'Arena' },
  { to: '/chowance/trening', label: 'Sala treningowa' },
  { to: '/chowance/szukaj', label: 'Szukaj' },
  { to: '/chowance/rozrod', label: 'Zagroda' },
  { to: '/chowance/najlepsze', label: 'Najlepsze' },
  { to: '/chowance/gatunki', label: 'Gatunki' },
]
</script>

<template><TabBar label="Polana Chowańców" :tabs="TABS" /></template>
