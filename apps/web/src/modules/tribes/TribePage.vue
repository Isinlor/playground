<script setup lang="ts" generic="T">
import type { TribePermission } from '@orodlin/shared'
import { computed } from 'vue'
import { useRoute } from 'vue-router'
import { useGameQuery } from '@/lib/query'
import type { GameQuery } from '@/lib/query-types'
import { GamePage, TabBar } from '@/ui'
import { MANAGEMENT_TABS } from './navigation'

/** Strona wewnątrz klanu: wspólne zakładki zależne od budynków i uprawnień klanowicza. */
defineProps<{ title: string; query: GameQuery<T> }>()
defineSlots<{ default(props: { data: T }): unknown }>()

const HEADQUARTERS = '/moj-klan/kwatera-glowna'
const MANAGEMENT = '/moj-klan/zarzadzanie'
const route = useRoute()
const home = useGameQuery((api) => api.tribes.home)
const can = (needs: readonly TribePermission[]) =>
  needs.some((permission) => home.data.value?.permissions.includes(permission))
const management = computed(() => MANAGEMENT_TABS.filter((tab) => can(tab.needs)))

const tabs = computed(() => {
  const army =
    can(['headquartersManage']) &&
    home.data.value?.buildings.some((building) => building.type === 'headquarters')
  return [
    { to: '/moj-klan', label: 'Plac klanowy' },
    { to: '/moj-klan/informacje', label: 'Informacje' },
    { to: '/moj-klan/warsztat', label: 'Warsztat' },
    ...(army ? [{ to: HEADQUARTERS, label: 'Armia' }] : []),
    ...(management.value[0]
      ? [
          {
            to: management.value[0].to,
            label: 'Zarządzanie',
            count: can(['membersAdd']) ? (home.data.value?.petitions ?? 0) : 0,
          },
        ]
      : []),
    { to: '/moj-klan/forum', label: 'Forum' },
    { to: '/moj-klan/akcje', label: 'Akcje' },
  ]
})
const MILITARY_TABS = [
  { to: HEADQUARTERS, label: 'Pobór' },
  { to: `${HEADQUARTERS}/obronnosc`, label: 'Obronność klanu' },
  { to: `${HEADQUARTERS}/armie`, label: 'Operacje wojskowe' },
  { to: `${HEADQUARTERS}/nowa-armia`, label: 'Nowa armia' },
]
</script>

<template>
  <GamePage v-slot="{ data }" :title="title" :query="query">
    <TabBar label="Klan" :tabs="tabs" />
    <TabBar v-if="route.path.startsWith(HEADQUARTERS)" label="Kwatera Główna" :tabs="MILITARY_TABS" />
    <TabBar v-if="route.path.startsWith(MANAGEMENT)" label="Zarządzanie klanem" :tabs="management" />
    <slot :data="data" />
  </GamePage>
</template>
