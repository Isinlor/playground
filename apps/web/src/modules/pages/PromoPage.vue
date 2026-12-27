<script setup lang="ts">
import { computed } from 'vue'
import { GamePage, PageSection, TextField } from '@/ui'

const BANNERS = [
  { file: 'antypix', name: 'Antypix', size: '80×15' },
  { file: 'button88x31', name: 'Przycisk', size: '88×31' },
  { file: 'button100x30', name: 'Przycisk', size: '100×30' },
  { file: 'button120x50', name: 'Przycisk', size: '120×50' },
  { file: 'userbar', name: 'Userbar', size: '350×19' },
  { file: 'banner250x80', name: 'Baner', size: '250×80' },
  { file: 'banner468x60', name: 'Baner', size: '468×60' },
]
const site = window.location.origin
const banners = computed(() =>
  BANNERS.map((banner) => {
    const image = `${site}/images/promo/${banner.file}.png`
    return {
      ...banner,
      title: `${banner.name} ${banner.size}`,
      codes: [
        { label: 'BBCode', value: `[url=${site}][img]${image}[/img][/url]` },
        { label: 'HTML', value: `<a href="${site}"><img src="${image}" alt="Orodlin"></a>` },
        { label: 'Adres obrazka', value: image },
      ],
    }
  }),
)
</script>

<template>
  <GamePage title="Promuj nas">
    <p>
      Najlepszą reklamą Orodlinu są jego gracze. Wklej któryś z poniższych obrazków na swoją stronę albo forum i zaproś
      do wspólnej gry znajomych. Za wszelką pomoc serdecznie dziękujemy.
    </p>
    <PageSection v-for="banner in banners" :key="banner.file" :title="banner.title">
      <p><img :src="`/images/promo/${banner.file}.png`" :alt="`Orodlin, ${banner.title}`" /></p>
      <div class="columns">
        <TextField v-for="code in banner.codes" :key="code.label" :model-value="code.value" :label="code.label" readonly />
      </div>
    </PageSection>
  </GamePage>
</template>
