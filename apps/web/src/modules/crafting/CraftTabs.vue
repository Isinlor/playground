<script setup lang="ts">
import { PLACES } from '@orodlin/shared'
import { TabBar } from '@/ui'

type Workshop = 'smithy' | 'sawmill' | 'jeweller' | 'alchemy' | 'smelter'
const SUBPAGES: Record<Workshop, { index: string; pages: readonly [slug: string, label: string][] }> = {
  smithy: {
    index: 'Kuźnia',
    pages: [
      ['plany', 'Plany'],
      ['astral', 'Astralne konstrukcje'],
    ],
  },
  sawmill: {
    index: 'Tartak',
    pages: [
      ['plany', 'Plany'],
      ['licencje', 'Licencje na wyrąb'],
      ['astral', 'Astralne konstrukcje'],
    ],
  },
  jeweller: {
    index: 'Zwykłe pierścienie',
    pages: [
      ['artefakty', 'Artefakty'],
      ['relikty', 'Relikty'],
      ['plany', 'Plany'],
      ['astral', 'Astralna biżuteria'],
    ],
  },
  alchemy: {
    index: 'Pracownia',
    pages: [
      ['przepisy', 'Przepisy'],
      ['astral', 'Astralne mikstury'],
    ],
  },
  smelter: {
    index: 'Wytapianie sztabek',
    pages: [
      ['przetapianie', 'Przetapianie ekwipunku'],
      ['wzmacnianie', 'Wzmacnianie ekwipunku'],
    ],
  },
}
const props = defineProps<{ workshop: Workshop }>()
const { path, label } = PLACES[props.workshop]
const { index, pages } = SUBPAGES[props.workshop]
const tabs = [
  { to: path, label: index },
  ...pages.map(([slug, name]) => ({ to: `${path}/${slug}`, label: name })),
]
</script>

<template><TabBar :label="label" :tabs="tabs" /></template>
