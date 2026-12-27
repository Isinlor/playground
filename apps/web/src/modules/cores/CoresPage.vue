<script setup lang="ts">
import { PLACES } from '@orodlin/shared'
import { RouterLink } from 'vue-router'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionButton, GamePage } from '@/ui'
import CoreTabs from './CoreTabs.vue'
import content from './content.json'

const glade = useGameQuery((api) => api.cores.overview)
const buyLicence = useAction((api) => api.cores.buyLicence)

const PLACES_ON_GLADE = [
  {
    to: '/chowance/moje',
    label: 'Moje chowańce',
    text: 'Lista chowańców, ich karty, leczenie i przekazywanie.',
  },
  { to: '/chowance/arena', label: 'Arena Chowańców', text: 'Walki z chowańcami innych graczy.' },
  {
    to: '/chowance/trening',
    label: 'Sala treningowa chowańców',
    text: 'Ćwiczenia ataku, obrony i szybkości.',
  },
  { to: '/chowance/szukaj', label: 'Szukaj', text: 'Ołtarz, przy którym przywołuje się dzikie chowańce.' },
  { to: '/chowance/rozrod', label: 'Zagroda chowańców', text: 'Rozmnażanie dojrzałych par.' },
  { to: '/chowance/najlepsze', label: 'Najlepsze chowańce', text: 'Po dwudziestu mistrzów każdej z aren.' },
  { to: '/chowance/gatunki', label: 'Gatunki', text: 'Trzydzieści gatunków z opisami i atutami.' },
  { to: PLACES.coreMarket.path, label: PLACES.coreMarket.label, text: 'Oferty sprzedaży od innych graczy.' },
]
</script>

<template>
  <GamePage v-slot="{ data }" title="Polana Chowańców" :query="glade">
    <template v-if="data.licensed">
      <CoreTabs />
      <p>{{ data.town === 'altara' ? content.glade.altara : content.glade.ardulith }}</p>
      <ul class="cards">
        <li v-for="place in PLACES_ON_GLADE" :key="place.to" class="card">
          <h2><RouterLink :to="place.to">{{ place.label }}</RouterLink></h2>
          <p>{{ place.text }}</p>
        </li>
      </ul>
    </template>
    <template v-else>
      <p>{{ content.licence }}</p>
      <template v-if="data.affordable">
        <p>{{ content.affordable }}</p>
        <div class="actions">
          <ActionButton :action="buyLicence">Jasne, kupuję.</ActionButton>
          <RouterLink class="btn quiet" :to="PLACES.city.path">Nie...</RouterLink>
        </div>
      </template>
      <p v-else>{{ content.unaffordable }}</p>
    </template>
  </GamePage>
</template>
