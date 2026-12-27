<script setup lang="ts">
import { computed } from 'vue'
import { GamePage, PageSection, RichText, TabBar } from '@/ui'
import { classOptions, deityOptions, raceOptions } from '../character/options'
import library from './content/encyclopedia.json'

interface Entry {
  slug: string
  name: string
  body: string
  image?: string
}
interface Chapter {
  slug: string
  name: string
  entries: Entry[]
}
const props = defineProps<{ volume?: string }>()
const people = (options: { value: string; label: string; text: string; image?: string }[]): Entry[] =>
  options.map(({ value, label, text, image }) => ({
    slug: value,
    name: label,
    body: text,
    ...(image ? { image } : {}),
  }))
const single = (name: string, entries: Entry[]): Chapter[] => [{ slug: '', name, entries }]
const VOLUMES: Record<string, { name: string; chapters: Chapter[] }> = {
  zasoby: { name: 'Zasoby', chapters: library.resources },
  chowance: { name: 'Chowańce', chapters: library.cores },
  bostwa: { name: 'Bóstwa', chapters: single('Bóstwa', people(deityOptions)) },
  klasy: { name: 'Klasy', chapters: single('Klasy', people(classOptions)) },
  rasy: { name: 'Rasy', chapters: single('Rasy', people(raceOptions.map(({ image, ...race }) => race))) },
}
const tabs = [
  { to: '/encyklopedia', label: 'Wstęp' },
  ...Object.entries(VOLUMES).map(([path, { name }]) => ({ to: `/encyklopedia/${path}`, label: name })),
]
const chapters = computed(() => VOLUMES[props.volume ?? '']?.chapters)
</script>

<template>
  <GamePage title="Encyklopedia Orodlin">
    <TabBar label="Tomy encyklopedii" :tabs="tabs" />
    <template v-if="chapters">
      <PageSection v-for="chapter in chapters" :key="chapter.slug" :title="chapter.name">
        <p v-if="chapter.entries.length > 1" class="index">
          <a v-for="entry in chapter.entries" :key="entry.slug" :href="`#${entry.slug}`">{{ entry.name }}</a>
        </p>
        <article v-for="entry in chapter.entries" :id="entry.slug" :key="entry.slug" class="entry" :aria-label="entry.name">
          <img v-if="entry.image" :src="entry.image" alt="" loading="lazy" />
          <div>
            <h3>{{ entry.name }}</h3>
            <RichText :source="entry.body" />
          </div>
        </article>
      </PageSection>
    </template>
    <p v-else>
      Stoisz przed regałem, nad którym widnieje napis „Encyklopedia Orodlin”. Na półkach stoją liczne egzemplarze ksiąg
      zawierających uporządkowaną tematycznie wiedzę o Królestwie.
    </p>
  </GamePage>
</template>

<style scoped>
.index {
  display: flex;
  flex-wrap: wrap;
  gap: 0.2rem 0.9rem;
}
.entry {
  display: flex;
  gap: 1rem;
  padding: 0.75rem 0;
  border-top: 1px solid var(--line-soft);
  scroll-margin-top: 1rem;

  > img {
    flex: none;
    align-self: start;
    width: 7rem;
  }
  > div {
    min-width: 0;
  }
}
@media (max-width: 40rem) {
  .entry {
    display: block;

    > img {
      margin-bottom: 0.5rem;
    }
  }
}
</style>
