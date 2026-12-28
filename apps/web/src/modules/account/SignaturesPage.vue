<script setup lang="ts">
import { PageSection, TextField } from '@/ui'
import SettingsPage from './SettingsPage.vue'

const site = window.location.origin
const STYLES = [
  { id: 1, title: 'Ognisko' },
  { id: 2, title: 'Noc' },
  { id: 3, title: 'Las' },
]
const imageUrl = (playerId: number, style: number) => `${site}/podpis/${playerId}?styl=${style}`
const codes = (image: string) => [
  { label: 'BBCode (1)', code: `[URL=${site}][IMG]${image}[/IMG][/URL]` },
  { label: 'BBCode (2)', code: `[url=${site}][img=${image}][/url]` },
  { label: 'HTML', code: `<a href="${site}"><img src="${image}" alt="Orodlin"></a>` },
  { label: 'URL', code: image },
]
</script>

<template>
  <SettingsPage v-slot="{ data }" title="Sygnatury">
    <p>
      W tym miejscu możesz wybrać styl swojej spersonalizowanej sygnatury, którą możesz wstawić na ulubione forum czy
      stronę internetową. Jest to bardzo ciekawy sposób na informowanie innych o Twojej przygodzie w Królestwie Orodlin.
    </p>
    <p>Oto dostępne sygnatury wraz z gotowym kodem do wklejenia:</p>
    <PageSection v-for="style in STYLES" :key="style.id" :title="style.title">
      <p><img :src="imageUrl(data.id, style.id)" width="300" height="100" :alt="`Sygnatura: ${style.title}`" /></p>
      <TextField
        v-for="item in codes(imageUrl(data.id, style.id))"
        :key="item.label"
        :model-value="item.code"
        :label="item.label"
        readonly
      />
    </PageSection>
  </SettingsPage>
</template>
