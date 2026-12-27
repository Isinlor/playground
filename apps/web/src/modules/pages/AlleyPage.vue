<script setup lang="ts">
import { ref } from 'vue'
import { RouterLink } from 'vue-router'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionForm, GamePage, PageSection, PlayerField, TextField } from '@/ui'

const alley = useGameQuery((api) => api.pages.alley)
const add = useAction((api) => api.pages.addDonator)
const name = ref('')
const playerId = ref<number | null>(null)
function reset() {
  name.value = ''
  playerId.value = null
}
</script>

<template>
  <GamePage v-slot="{ data }" title="Aleja Zasłużonych" :query="alley">
    <p>
      Oto lista osób, które udzieliły finansowej pomocy Orodlinowi. Jeżeli również chcesz się na niej znaleźć,
      <RouterLink to="/kontakt">skontaktuj się w tej sprawie z Władcami</RouterLink>.
    </p>
    <ul v-if="data.donators.length" class="donators" aria-label="Zasłużeni">
      <li v-for="donator in data.donators" :key="donator.id">
        <RouterLink v-if="donator.playerId" :to="`/gracz/${donator.playerId}`">{{ donator.name }}</RouterLink>
        <template v-else>{{ donator.name }}</template>
      </li>
    </ul>
    <p v-else class="empty">Aleja czeka na pierwszego dobroczyńcę.</p>
    <PageSection v-if="data.canAdd" title="Dodaj gracza do Alei Zasłużonych">
      <ActionForm :action="add" :input="{ name, playerId }" submit="Dodaj" @done="reset">
        <TextField v-model="name" name="name" label="Imię" :maxlength="50" />
        <PlayerField v-model="playerId" name="playerId" label="Postać w grze" hint="Imię lub ID; można zostawić puste" />
      </ActionForm>
    </PageSection>
  </GamePage>
</template>

<style scoped>
.donators {
  columns: 12rem;
}
</style>
