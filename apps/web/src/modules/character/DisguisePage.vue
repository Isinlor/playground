<script setup lang="ts">
import { CLASS_LABELS, CLASSES } from '@orodlin/shared'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionButton, GamePage } from '@/ui'

const state = useGameQuery((api) => api.character.state)
const choose = useAction((api) => api.character.chooseDisguise)
</script>

<template>
  <GamePage v-slot="{ data }" title="Fałszywa klasa" :query="state">
    <p v-if="data.class !== 'rogue'">Tylko łotrzyk może ukrywać swoją profesję.</p>
    <template v-else>
      <p>Inni mieszkańcy widzą w Tobie: <strong>{{ data.fakeClass ? CLASS_LABELS[data.fakeClass] : CLASS_LABELS.rogue }}</strong>.</p>
      <div class="actions">
        <ActionButton v-for="item in CLASSES" :key="item" variant="quiet" :action="choose" :input="{ class: item }">
          {{ CLASS_LABELS[item] }}
        </ActionButton>
      </div>
    </template>
  </GamePage>
</template>
