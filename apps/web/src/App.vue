<script setup lang="ts">
import { computed, watchEffect } from 'vue'
import { RouterView, useRoute } from 'vue-router'
import InsideLayout from './layouts/InsideLayout.vue'
import OutsideLayout from './layouts/OutsideLayout.vue'
import { useLiveUpdates } from './lib/live'
import { useMe } from './lib/me'

const route = useRoute()
const { me } = useMe()
useLiveUpdates()

const ready = computed(() => route.matched.length > 0)
const inside = computed(() => !route.meta.public && me.value !== null)
watchEffect(() => {
  document.documentElement.dataset.theme = me.value?.preferences.theme ?? 'light'
})
</script>

<template>
  <component :is="inside ? InsideLayout : OutsideLayout" v-if="ready">
    <RouterView v-slot="{ Component }">
      <component :is="Component" :key="route.path" />
    </RouterView>
  </component>
</template>
