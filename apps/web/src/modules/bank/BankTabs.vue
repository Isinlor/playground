<script setup lang="ts">
import { TabBar } from '@/ui'

const TABS = [
  { to: '/skarbiec', label: 'Skarbiec' },
  { to: '/skarbiec/astralny', label: 'Astralny skarbiec' },
]
</script>

<template><TabBar label="Skarbiec" :tabs="TABS" /></template>
