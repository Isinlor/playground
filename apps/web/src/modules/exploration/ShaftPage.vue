<script setup lang="ts">
import { formatDecimal } from '@orodlin/shared'
import { ref } from 'vue'
import { useAction, useGameQuery } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import FightReport from '@/modules/combat/FightReport.vue'
import { ActionButton, GamePage, PageSection, RichText } from '@/ui'
import content from './content.json'
import MonsterMeeting from './MonsterMeeting.vue'

const shaft = useGameQuery((api) => api.exploration.shaft.overview)
const story = ref<string | null>(null)
const fight = ref<Outputs['exploration']['meeting']['quickFight'] | null>(null)
const explore = useAction((api) => api.exploration.shaft.explore, {
  onSuccess: (result) => {
    story.value = result.story
    fight.value = null
  },
})
</script>

<template>
  <GamePage v-slot="{ data }" title="Opuszczony szyb" :query="shaft">
    <FightReport v-if="fight" :report="fight.report" :summary="fight.summary" />
    <MonsterMeeting v-if="data.meeting" :meeting="data.meeting" @fought="fight = $event" />
    <template v-else>
      <PageSection v-if="story" title="W szybie"><RichText :source="story" /></PageSection>
      <RichText v-else-if="!fight" :source="content.shaft" />
      <div class="actions">
        <ActionButton :action="explore">{{ story || fight ? 'Zwiedzaj dalej' : 'Tak, wejdź do szybu' }}</ActionButton>
        <span class="muted">
          Zwiedzanie kosztuje {{ formatDecimal(data.cost) }} energii, a masz jej {{ formatDecimal(data.energy) }}.
        </span>
      </div>
    </template>
  </GamePage>
</template>
