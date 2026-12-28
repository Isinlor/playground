<script setup lang="ts">
import { PLACES } from '@orodlin/shared'
import { TabBar } from '@/ui'

const TABS = [
  { to: PLACES.riches.path, label: 'Bogactwa' },
  { to: `${PLACES.riches.path}/encyklopedia`, label: 'Encyklopedia surowców' },
]
</script>

<template><TabBar label="Bogactwa" :tabs="TABS" /></template>
