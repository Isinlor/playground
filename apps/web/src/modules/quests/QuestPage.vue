<script setup lang="ts">
import { useAction, useGameQuery } from '@/lib/query'
import { ActionButton, GamePage } from '@/ui'
import QuestScene from './QuestScene.vue'

const quest = useGameQuery((api) => api.quests.current)
const start = useAction((api) => api.quests.start)
</script>

<template>
  <GamePage v-slot="{ data }" :title="quest.data.value?.scene?.title ?? 'Przygoda'" :query="quest" help="/pomoc/przygody">
    <QuestScene v-if="data.scene" :key="data.scene.node" :scene="data.scene" />
    <template v-else>
      <p>Nie jesteś w trakcie wykonywania żadnej przygody!</p>
      <template v-if="data.voluntary.length">
        <p>Większość z nich zaczyna się sama, gdy przemierzasz krainę. Od razu możesz zacząć tylko te:</p>
        <ul>
          <li v-for="{ id, title } in data.voluntary" :key="id">
            <ActionButton :action="start" :input="{ quest: id }" variant="link">{{ title }}</ActionButton>
          </li>
        </ul>
      </template>
    </template>
  </GamePage>
</template>
