<script setup lang="ts">
import { ref } from 'vue'
import { RouterLink } from 'vue-router'
import { useAction, useGameQuery } from '@/lib/query'
import {
  ActionButton,
  ActionForm,
  GamePage,
  PageSection,
  PlayerLink,
  RichText,
  StatList,
  TextAreaField,
} from '@/ui'
import { tribeActions } from './slots'

const props = defineProps<{ id: string }>()
const tribe = useGameQuery(
  (api) => api.tribes.view,
  () => ({ id: Number(props.id) }),
)
const petition = ref('')
const join = useAction((api) => api.tribes.join)
const withdraw = useAction((api) => api.tribes.withdrawPetition)
</script>

<template>
  <GamePage v-slot="{ data }" :title="tribe.data.value?.name ?? 'Klan'" :query="tribe">
    <img v-if="data.logo" :src="data.logo" :alt="`Herb klanu ${data.name}`" />
    <StatList
      label="O klanie"
      :items="[
        { label: 'Nazwa klanu', value: data.name },
        { label: 'Tag klanowy', value: data.tag },
        { key: 'owner', label: 'Założyciel', value: data.owner.name },
        { label: 'Liczba członków', value: data.members.length },
        { label: 'Wygranych walk', value: data.wins },
        { label: 'Przegranych walk', value: data.losses },
        { label: 'Postęp prac nad Astralną Machiną', value: data.machineStage },
        ...(data.website ? [{ key: 'website', label: 'Strona klanowa', value: data.website }] : []),
      ]"
    >
      <template #owner><PlayerLink :player="data.owner" /></template>
      <template #website>
        <a :href="data.website" target="_blank" rel="noopener noreferrer nofollow">{{ data.website }}</a>
      </template>
    </StatList>
    <RichText v-if="data.publicMessage" class="card" :source="data.publicMessage" />
    <PageSection title="Członkowie">
      <ul>
        <li v-for="member in data.members" :key="member.id"><PlayerLink :player="member" /></li>
      </ul>
    </PageSection>
    <PageSection v-if="!data.affiliation" title="Dołącz do klanu">
      <ActionForm :action="join" :input="{ tribeId: data.id, petition }" submit="Dołącz">
        <TextAreaField
          v-model="petition"
          name="petition"
          label="Treść podania"
          hint="Kilka słów o sobie dla osób przyjmujących do klanu (niewymagane)."
          :maxlength="500"
        />
      </ActionForm>
    </PageSection>
    <PageSection v-else-if="!data.affiliation.active && data.affiliation.id === data.id" title="Twoje podanie">
      <p>Twoje podanie do tego klanu czeka na rozpatrzenie.</p>
      <ActionButton :action="withdraw" :input="undefined" variant="danger">Wycofaj podanie</ActionButton>
    </PageSection>
    <component :is="actions" v-for="(actions, path) in tribeActions" :key="`${path}-${data.id}`" :tribe="data" />
    <RouterLink to="/klany">Powrót do listy klanów</RouterLink>
  </GamePage>
</template>
