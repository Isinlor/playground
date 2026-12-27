<script setup lang="ts">
import { computed } from 'vue'
import { RouterLink } from 'vue-router'
import { GamePage, RichText } from '@/ui'
import BBCodeHelp from './BBCodeHelp.vue'
import topics from './content/help.json'

const props = defineProps<{ topic: string }>()
const article = computed(() => topics.find((topic) => topic.slug === props.topic))
const title = computed(
  () => (props.topic === 'bbcode' ? 'Znaczniki BBCode' : article.value?.title) ?? 'Pomoc',
)
</script>

<template>
  <GamePage :title="title">
    <BBCodeHelp v-if="topic === 'bbcode'" />
    <template v-for="(block, index) in article?.body" v-else-if="article" :key="index">
      <RichText v-if="typeof block === 'string'" :source="block" />
      <div v-else class="table-wrap">
        <table class="table">
          <thead>
            <tr>
              <th v-for="(cell, column) in block[0]" :key="column" scope="col"><RichText :source="cell" inline /></th>
            </tr>
          </thead>
          <tbody>
            <tr v-for="(row, line) in block.slice(1)" :key="line">
              <td v-for="(cell, column) in row" :key="column"><RichText :source="cell" inline /></td>
            </tr>
          </tbody>
        </table>
      </div>
    </template>
    <p v-else role="alert">Przepraszamy, ale nie ma takiego miejsca lub pomoc nie jest jeszcze zdefiniowana.</p>
    <RouterLink to="/pomoc">Wszystkie tematy pomocy</RouterLink>
  </GamePage>
</template>
