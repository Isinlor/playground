<script setup lang="ts">
import { TabBar } from '@/ui'

const TABS = [
  { to: '/straznica', label: 'Dziedziniec' },
  { to: '/straznica/kwatera-glowna', label: 'Kwatera Główna' },
  { to: '/straznica/poborca', label: 'Poborca' },
  { to: '/straznica/komnata-zbrojen', label: 'Komnata Zbrojeń' },
  { to: '/straznica/skarbiec', label: 'Skarbiec' },
  { to: '/straznica/sztab', label: 'Sztab' },
  { to: '/straznica/wywiad', label: 'Wywiad' },
  { to: '/straznica/legowiska', label: 'Legowiska' },
  { to: '/straznica/kwatery', label: 'Kwatery' },
]
</script>

<template><TabBar label="Strażnica" :tabs="TABS" /></template>
