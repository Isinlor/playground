<script setup lang="ts">
import { formatDecimal, plural } from '@orodlin/shared'
import { computed, ref } from 'vue'
import { RouterLink } from 'vue-router'
import { formatDate } from '@/lib/dates'
import { useMe } from '@/lib/me'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionForm, GamePage, PageSection, RadioField, RichText } from '@/ui'
import content from './content.json'
import PollResults from './PollResults.vue'

const current = useGameQuery((api) => api.polls.current)
const world = useGameQuery((api) => api.shell.world)
const vote = useAction((api) => api.polls.vote)
const { me, can } = useMe()
const optionId = ref<number | null>(null)

/** W Meredith raz trafiasz na obrady, a raz na pusty plac. */
const scenery = computed(() =>
  me.value?.location === 'altara'
    ? content.altara[(world.data.value?.day ?? 0) % content.altara.length]!
    : content.ardulith,
)
</script>

<template>
  <GamePage v-slot="{ data }" title="Hala Zgromadzeń" :query="current">
    <RichText :source="scenery" />
    <PageSection v-if="data.poll" title="Oto ostatnia ankieta">
      <h3><RichText :source="data.poll.question" inline /></h3>
      <ActionForm v-if="data.canVote" :action="vote" :input="{ optionId }" submit="Oddaj głos">
        <RadioField
          v-model="optionId"
          label="Odpowiedzi"
          :options="data.poll.options.map((option) => ({ value: option.id, label: option.label }))"
        />
      </ActionForm>
      <PollResults :poll="data.poll" :my-vote="data.myVote" />
      <p v-if="data.poll.daysLeft">
        Ankieta potrwa jeszcze <strong>{{ data.poll.daysLeft }}</strong>
        {{ plural(data.poll.daysLeft, 'dzień', 'dni', 'dni') }}.
      </p>
      <p v-else>Ankieta zakończona.</p>
      <div class="actions">
        <RouterLink :to="`/ankiety/${data.poll.id}`">Komentarze ({{ data.poll.comments }})</RouterLink>
        <RouterLink v-if="can('adminStuff')" to="/ankiety/edycja">Edytuj ankietę</RouterLink>
      </div>
    </PageSection>
    <p v-else class="empty">Nie ma jeszcze ankiet.</p>
    <p>
      Najwyższa frekwencja:
      <strong v-if="data.record.at">{{ formatDecimal(data.record.percent) }}% dnia {{ formatDate(data.record.at) }}</strong>
      <strong v-else>brak danych</strong>
    </p>
    <div class="actions">
      <RouterLink to="/ankiety/ostatnie">Pokaż ostatnie 10 ankiet</RouterLink>
      <RouterLink v-if="can('adminStuff')" class="btn" to="/ankiety/nowa">Dodaj nową ankietę</RouterLink>
    </div>
  </GamePage>
</template>
