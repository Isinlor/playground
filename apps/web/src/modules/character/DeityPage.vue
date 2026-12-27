<script setup lang="ts">
import { DEITY_LABELS } from '@orodlin/shared'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionButton, GamePage, RichText } from '@/ui'
import ChoiceList from './ChoiceList.vue'
import content from './content.json'
import { deityOptions } from './options'

const state = useGameQuery((api) => api.character.state)
const chooseDeity = useAction((api) => api.character.chooseDeity)
const abandon = useAction((api) => api.character.abandonDeity)
</script>

<template>
  <GamePage v-slot="{ data }" title="Wyznanie" :query="state">
    <template v-if="data.deity">
      <h2>{{ DEITY_LABELS[data.deity] }}</h2>
      <RichText :source="content.deities[data.deity]" />
      <p>Porzucenie wyznania kosztuje <strong>{{ data.deityChangeCost }}</strong> Punktów Wiary. Masz ich {{ data.faith }}.</p>
      <ActionButton
        :action="abandon"
        :input="undefined"
        variant="danger"
        :confirm="`Czy na pewno chcesz porzucić swoje wyznanie za ${data.deityChangeCost} Punktów Wiary?`"
      >
        Porzuć wyznanie
      </ActionButton>
    </template>
    <template v-else>
      <p>Jesteś ateistą. Możesz wybrać bóstwo, w które Twoja postać będzie wierzyć.</p>
      <ChoiceList v-slot="{ value }" label="Bóstwa" :options="deityOptions">
        <ActionButton :action="chooseDeity" :input="{ deity: value }">Wybierz to wyznanie</ActionButton>
      </ChoiceList>
    </template>
  </GamePage>
</template>
