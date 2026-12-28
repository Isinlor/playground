<script setup lang="ts">
import { formatDecimal, LOCATION_LABELS, LOCATION_PATHS } from '@orodlin/shared'
import { ref } from 'vue'
import { RouterLink } from 'vue-router'
import { useAction, useGameQuery } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import FightReport from '@/modules/combat/FightReport.vue'
import { ActionForm, AmountField, GamePage, PageSection, RichText } from '@/ui'
import BridgeOfDeath from './BridgeOfDeath.vue'
import content from './content.json'
import MonsterMeeting from './MonsterMeeting.vue'

const expedition = useGameQuery((api) => api.exploration.expedition.overview)
const energy = ref<number | null>(0.5)
/** Opis ostatniej przygody: przebieg szybkiej walki albo zakończenie spotkania na moście. */
const fight = ref<Outputs['exploration']['meeting']['quickFight'] | null>(null)
const story = ref<string | null>(null)
function moveOn() {
  fight.value = null
  story.value = null
}
const wander = useAction((api) => api.exploration.expedition.wander, { onSuccess: moveOn })

const WHERE = {
  forest: 'po lesie',
  mountains: 'po górach',
  beach: 'po plaży',
  cave: 'po jaskini',
} as const
</script>

<template>
  <GamePage v-slot="{ data }" title="Wyprawa" :query="expedition">
    <PageSection v-if="story" title="Most Śmierci"><RichText :source="story" /></PageSection>
    <FightReport v-if="fight" :report="fight.report" :summary="fight.summary" />
    <MonsterMeeting v-if="data.meeting" :meeting="data.meeting" @fought="fight = $event" />
    <BridgeOfDeath v-else-if="data.bridge && !story" :bridge="data.bridge" :dead="data.dead" @ended="story = $event" />
    <p v-else-if="data.dead">Nie możesz wędrować {{ WHERE[data.place] }}, bo nie ma w tobie życia.</p>
    <p v-else-if="data.closed">Las płonie! Nie możesz go zwiedzać.</p>
    <template v-else>
      <p v-if="fight || story">Czy chcesz zwiedzać dalej?</p>
      <RichText v-else :source="content.expedition[data.place]" />
      <p class="muted">
        Każde zwiedzanie kosztuje {{ formatDecimal(data.stepEnergy) }} energii.
        <template v-if="data.place !== 'mountains'">
          Na niepełne ruszasz mimo zmęczenia, więc możesz stracić więcej sił, niż ci zostało.
        </template>
      </p>
      <ActionForm :action="wander" :input="{ energy }" submit="Wędruj">
        <AmountField
          v-model="energy"
          name="energy"
          :label="`Ile energii przeznaczysz na wędrówkę ${WHERE[data.place]}`"
          :hint="`Masz ${formatDecimal(data.energy)} energii`"
          :max="Math.max(0, data.energy)"
          :step="0.01"
        />
      </ActionForm>
    </template>
    <p v-if="!data.meeting && !data.bridge">
      <RouterLink :to="LOCATION_PATHS[data.place]">Wróć: {{ LOCATION_LABELS[data.place] }}</RouterLink>
    </p>
  </GamePage>
</template>
