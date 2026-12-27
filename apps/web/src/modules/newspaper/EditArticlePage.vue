<script setup lang="ts">
import { useAction, useGameQuery } from '@/lib/query'
import { GamePage } from '@/ui'
import ArticleForm from './ArticleForm.vue'

const props = defineProps<{ id: string }>()
const article = useGameQuery((api) => api.newspaper.article, { id: Number(props.id) })
const edit = useAction((api) => api.newspaper.edit)
</script>

<template>
  <GamePage v-slot="{ data }" title="Poprawianie artykułu" :query="article">
    <p v-if="data.issueId" class="empty">Opublikowanego artykułu nie można już zmienić.</p>
    <ArticleForm v-else :id="data.id" :action="edit" :initial="data" submit="Zapisz" />
  </GamePage>
</template>
