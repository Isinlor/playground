<script setup lang="ts">
import { LOCATION_LABELS, LOCATION_PATHS, PLACES } from '@orodlin/shared'
import { computed } from 'vue'
import { RouterLink, useRoute } from 'vue-router'
import { useMe } from '@/lib/me'
import { useGameQuery } from '@/lib/query'
import { GamePanel } from '@/ui'
import FlashMessage from './FlashMessage.vue'
import MastHead from './MastHead.vue'
import NewsToast from './NewsToast.vue'
import QuestTeasers from './QuestTeasers.vue'
import SideMenu from './SideMenu.vue'
import SideOnline from './SideOnline.vue'
import SiteFooter from './SiteFooter.vue'
import VitalsBar from './VitalsBar.vue'

const route = useRoute()
const { me } = useMe()
const announcements = useGameQuery((api) => api.shell.announcements)
const tabs = computed(() =>
  me.value
    ? [
        { to: LOCATION_PATHS[me.value.location], label: LOCATION_LABELS[me.value.location] },
        ...me.value.preferences.tabs.map((tab) => ({ to: PLACES[tab].path, label: PLACES[tab].label })),
      ]
    : [],
)
</script>

<template>
  <div v-if="me" class="shell">
    <MastHead />
    <nav aria-label="Menu główne">
      <ul class="nav">
        <li v-for="tab in tabs" :key="tab.to">
          <RouterLink :to="tab.to" :aria-current="route.path === tab.to ? 'page' : undefined">{{ tab.label }}</RouterLink>
        </li>
      </ul>
    </nav>
    <VitalsBar :me="me" />
    <div class="frame">
      <aside aria-label="Postać"><SideMenu :me="me" /></aside>
      <main>
        <div v-if="me.encounter && route.path !== me.encounter.path" class="flash info" role="status">
          Masz niedokończoną przygodę. <RouterLink :to="me.encounter.path">Wróć do niej</RouterLink>
        </div>
        <div v-if="me.jail && route.path !== PLACES.jail.path" class="flash info" role="status">
          Siedzisz w lochach. <RouterLink :to="PLACES.jail.path">Zobacz swoją celę</RouterLink>
        </div>
        <GamePanel v-if="announcements.data.value?.length && route.path !== PLACES.city.path" title="Ogłoszenia">
          <p v-for="item in announcements.data.value" :key="item.id"><strong>{{ item.title }}</strong> {{ item.body }}</p>
        </GamePanel>
        <FlashMessage />
        <QuestTeasers v-if="!me.encounter && route.path !== PLACES.quest.path" :complete="me.complete" />
        <slot />
      </main>
      <aside class="side-right" aria-label="Kraina"><SideOnline /></aside>
    </div>
    <SiteFooter />
    <NewsToast :me="me" />
  </div>
</template>
