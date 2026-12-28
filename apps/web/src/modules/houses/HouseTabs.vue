<script setup lang="ts">
import { PLACES } from '@orodlin/shared'
import { TabBar } from '@/ui'

const home = PLACES.houses.path
const TABS = [
  { to: home, label: 'Dzielnica' },
  { to: `${home}/moj`, label: 'Twój dom' },
  { to: `${home}/moj/szafy`, label: 'Szafy' },
  { to: `${home}/warsztat`, label: 'Warsztat' },
  { to: `${home}/ziemia`, label: 'Kup ziemię' },
  { to: `${home}/lista`, label: 'Lista domów' },
  { to: `${home}/na-sprzedaz`, label: 'Na sprzedaż' },
]
</script>

<template><TabBar label="Dzielnica mieszkalna" :tabs="TABS" /></template>
