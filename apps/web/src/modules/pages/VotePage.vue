<script setup lang="ts">
import { formatNumber, PLACES } from '@orodlin/shared'
import { ref } from 'vue'
import { RouterLink } from 'vue-router'
import { useAction, useGameQuery } from '@/lib/query'
import { DataTable, GamePage, PageSection, PlayerLink, RadioField } from '@/ui'

const votes = useGameQuery((api) => api.pages.toplists)
const vote = useAction((api) => api.pages.vote)
const ranking = ref<'thisEra' | 'ever' | null>('thisEra')

/** Karta z toplistą otwiera się od razu, bo okna otwarte po odpowiedzi serwera przeglądarki blokują. */
function castVote(kind: Parameters<typeof vote.run>[0]['kind'], url: string) {
  window.open(url, '_blank', 'noopener')
  void vote.run({ kind })
}
</script>

<template>
  <GamePage v-slot="{ data }" title="Głosuj na nas!" :query="votes">
    <ul>
      <li>Za każde zagłosowanie na poniższe toplisty otrzymasz jednego Valara. Zebrane Valary wymienisz na korzyści w <RouterLink :to="PLACES.premium.path">Markecie Valarów</RouterLink>.</li>
      <li>Na każdą z poniższych toplist można głosować tylko raz dziennie.</li>
      <li>Po kliknięciu otworzy się nowa karta, w której musisz oddać głos i poczekać, aż załaduje się strona toplisty.</li>
      <li>Niewymienione Valary przepadają wraz z końcem ery, ale liczba wszystkich zebranych zostaje zapisana po wsze czasy.</li>
    </ul>
    <p>
      Posiadasz <strong data-testid="valars">{{ data.valars.balance }} / {{ data.valars.era }}</strong> Valarów
      (niewymienione / wszystkie z tej ery).
    </p>
    <PageSection title="Toplisty">
      <div v-if="data.toplists.some((list) => list.open)" class="actions">
        <template v-for="list in data.toplists" :key="list.kind">
          <button v-if="list.open" type="button" class="btn" :disabled="vote.pending" @click="castVote(list.kind, list.url)">
            Głosuj: {{ list.name }}
          </button>
        </template>
      </div>
      <p v-else><strong>Dzisiaj oddano już Twój głos na wszystkie toplisty. Dziękujemy!</strong></p>
    </PageSection>
    <PageSection title="Najwierniejsi wyborcy">
      <RadioField
        v-model="ranking"
        label="Ranking"
        :options="[
          { value: 'thisEra', label: 'aktualnej ery' },
          { value: 'ever', label: 'wszystkich er' },
        ]"
      />
      <DataTable
        v-if="ranking"
        label="Ranking Valarów"
        :columns="[
          { key: 'player', label: 'Imię', value: (row) => row.player.name },
          { key: 'points', label: 'Valary', numeric: true, value: (row) => formatNumber(row.points) },
        ]"
        :rows="data[ranking]"
        :row-key="(row) => row.player.id"
        empty="Nikt jeszcze nie głosował."
      >
        <template #player="{ row }"><PlayerLink :player="row.player" /></template>
      </DataTable>
    </PageSection>
  </GamePage>
</template>
