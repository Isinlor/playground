<script setup lang="ts">
import { formatDecimal } from '@orodlin/shared'
import { ref } from 'vue'
import { RouterLink } from 'vue-router'
import { useAction, useGameQuery } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import { ActionForm, AmountField, GamePage, PageSection } from '@/ui'
import BeastCard from './BeastCard.vue'
import FightReport from './FightReport.vue'

const props = defineProps<{ id: number }>()
const monster = useGameQuery(
  (api) => api.combat.arena.monster,
  () => ({ id: props.id }),
)
const fight = ref<Outputs['combat']['arena']['quickFight'] | null>(null)
const quick = useAction((api) => api.combat.arena.quickFight, {
  onSuccess: (result) => (fight.value = result),
})
const turn = useAction((api) => api.combat.arena.startTurnFight)

const count = ref<number | null>(1)
const repeat = ref<number | null>(1)
const turnCount = ref<number | null>(1)
</script>

<template>
  <GamePage v-slot="{ data }" title="Potwór na arenie" :query="monster">
    <h2>{{ data.name }}</h2>
    <FightReport v-if="fight" :report="fight.report" :summary="fight.summary" />
    <p>Walka z jednym takim potworem kosztuje <strong>{{ formatDecimal(data.energy) }}</strong> energii.</p>
    <div class="columns">
      <PageSection title="Szybka walka">
        <ActionForm :action="quick" :input="{ monsterId: id, count, repeat }" submit="Walcz">
          <AmountField v-model="count" name="count" label="Ile potworów naraz" hint="Od 1 do 20" />
          <AmountField v-model="repeat" name="repeat" label="Ile razy" hint="Aż do pierwszej porażki" />
        </ActionForm>
      </PageSection>
      <PageSection title="Turowa walka">
        <ActionForm :action="turn" :input="{ monsterId: id, count: turnCount }" submit="Wejdź na arenę">
          <AmountField v-model="turnCount" name="count" label="Ile potworów naraz" hint="Od 1 do 20" />
        </ActionForm>
      </PageSection>
    </div>
    <PageSection title="Opis">
      <BeastCard :beast="data" />
    </PageSection>
    <p><RouterLink to="/arena/potwory">Wróć do listy potworów</RouterLink></p>
  </GamePage>
</template>
