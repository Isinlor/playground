<script setup lang="ts">
import { PLACES } from '@orodlin/shared'
import { ref } from 'vue'
import { RouterLink } from 'vue-router'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionButton, GamePage, PageSection, RichText } from '@/ui'
import content from './content.json'

/** Zdobyty artefakt. Bohater jest już wtedy w Meredith, więc strona nie pyta więcej o portal. */
const won = ref<string | null>(null)
const treasure = useGameQuery((api) => api.portal.treasure.overview, undefined, {
  enabled: () => won.value === null,
})
const fight = useAction((api) => api.portal.treasure.fight)
const retreat = useAction((api) => api.portal.treasure.retreat)
const claim = useAction((api) => api.portal.treasure.claim, {
  onSuccess: ({ item }) => (won.value = item),
})
</script>

<template>
  <GamePage v-if="won" title="Portal">
    <PageSection title="Powrót z zamku">
      <RichText :source="`${content.farewell} [b]${won}[/b].`" />
      <p><RouterLink :to="PLACES.equipment.path">Zajrzyj do ekwipunku</RouterLink></p>
    </PageSection>
  </GamePage>
  <GamePage v-else v-slot="{ data }" title="Portal" :query="treasure">
    <template v-if="data.prizes">
      <RichText :source="content.hall" />
      <PageSection title="Skarby Pierwszych">
        <div class="actions">
          <ActionButton
            v-for="{ prize, name } in data.prizes"
            :key="prize"
            :action="claim"
            :input="{ prize }"
            :confirm="`${name} to twój wybór? Drugiego nie będzie.`"
          >
            {{ name }}
          </ActionButton>
        </div>
      </PageSection>
    </template>
    <template v-else-if="data.dead">
      <p>Nie ma już w tobie życia. Twoja dusza może tylko wrócić do Meredith.</p>
      <div class="actions"><ActionButton :action="retreat">Wróć do Meredith</ActionButton></div>
    </template>
    <template v-else>
      <RichText :source="content.castle" />
      <div class="actions">
        <ActionButton :action="fight">Walczę</ActionButton>
        <ActionButton :action="retreat" variant="quiet" confirm="Ucieczka odbierze ci całą energię. Uciekasz?">
          Uciekam
        </ActionButton>
      </div>
    </template>
  </GamePage>
</template>
