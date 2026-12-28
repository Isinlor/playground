<script setup lang="ts">
import { OUTPOST_ATTACKS_PER_RESET } from '@orodlin/shared'
import { ref } from 'vue'
import { useRoute } from 'vue-router'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionForm, GamePage, PageSection, PlayerField, RichText, SelectField, StatList } from '@/ui'
import content from './content.json'
import OutpostTabs from './OutpostTabs.vue'

const staff = useGameQuery((api) => api.outposts.staff)
const target = Number(useRoute().query.cel)
const ownerId = ref<number | null>(Number.isInteger(target) && target > 0 ? target : null)
const times = ref<number | null>(1)
const report = ref('')
const attack = useAction((api) => api.outposts.attack, {
  onSuccess: (result) => (report.value = result.report),
})
const TIMES = Array.from({ length: OUTPOST_ATTACKS_PER_RESET }, (_, index) => ({
  value: index + 1,
  label: String(index + 1),
}))
</script>

<template>
  <GamePage v-slot="{ data }" title="Sztab" :query="staff">
    <OutpostTabs />
    <RichText :source="content.staff" />
    <StatList
      label="Gotowość wojsk"
      :items="[
        { label: 'Posiadane Punkty Akcji', value: data.turns },
        { label: 'Zmęczenie armii', value: `${data.fatigue}%` },
      ]"
    />
    <ActionForm :action="attack" :input="{ ownerId, times }" submit="Atakuj">
      <PlayerField v-model="ownerId" name="ownerId" label="Właściciel strażnicy" />
      <SelectField v-model="times" name="times" label="Ilość ataków" :options="TIMES" />
    </ActionForm>
    <PageSection v-if="report" title="Raport z bitwy"><RichText :source="report" /></PageSection>
  </GamePage>
</template>
