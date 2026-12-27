<script setup lang="ts">
import { formatDate } from '@/lib/dates'
import { useGameQuery } from '@/lib/query'
import { GamePage, RichText } from '@/ui'

const news = useGameQuery((api) => api.news.updates.public)
</script>

<template>
  <GamePage title="Wieści" :query="news">
    <template #head><a href="/rss.xml">Kanał RSS</a></template>
    <template #default="{ data }">
      <article v-for="update in data" :id="`wiesc-${update.id}`" :key="update.id" class="section" :aria-label="update.title">
        <h2>{{ update.title }}</h2>
        <p class="muted">{{ formatDate(update.createdAt) }}, {{ update.author.name }}</p>
        <RichText :source="update.body" />
      </article>
      <p v-if="!data.length" class="empty">Heroldowie nie mają jeszcze nic do ogłoszenia.</p>
    </template>
  </GamePage>
</template>
