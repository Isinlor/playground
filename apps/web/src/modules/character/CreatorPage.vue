<script setup lang="ts">
import { CLASS_LABELS, CLASSES, GENDER_LABELS, LOCATION_LABELS, RACE_LABELS } from '@orodlin/shared'
import { ref } from 'vue'
import { RouterLink } from 'vue-router'
import { useAction, useGameQuery } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import { ActionButton, GamePage, PageSection, StatList } from '@/ui'
import ChoiceList from './ChoiceList.vue'
import { classOptions, deityOptions, homelandOptions, raceOptions } from './options'

const state = useGameQuery((api) => api.character.state)
const chooseGender = useAction((api) => api.character.chooseGender)
const chooseRace = useAction((api) => api.character.chooseRace)
const chooseClass = useAction((api) => api.character.chooseClass)
const chooseDisguise = useAction((api) => api.character.chooseDisguise)
const chooseDeity = useAction((api) => api.character.chooseDeity)
const chooseHomeland = useAction((api) => api.character.chooseHomeland)

/** Ateista pomija krok wyznania; wybór można zmienić później. */
const atheist = ref(false)

type State = Outputs['character']['state']
function stepOf(data: State) {
  if (!data.gender) return 'gender'
  if (!data.race) return 'race'
  if (!data.class) return 'class'
  if (data.class === 'rogue' && !data.fakeClass) return 'disguise'
  if (data.homeland) return 'ready'
  return !data.deity && !atheist.value ? 'deity' : 'homeland'
}
const summary = (data: State) => [
  { label: 'Płeć', value: data.gender ? GENDER_LABELS[data.gender] : '–' },
  { label: 'Rasa', value: data.race ? RACE_LABELS[data.race] : '–' },
  { label: 'Klasa', value: data.class ? CLASS_LABELS[data.class] : '–' },
  { label: 'Miejsce zamieszkania', value: data.homeland ? LOCATION_LABELS[data.homeland] : '–' },
]
</script>

<template>
  <GamePage v-slot="{ data }" title="Kreator postaci" :query="state">
    <p>
      Witaj w osobistym kreatorze postaci. Możesz tutaj wybrać wszystkie najważniejsze cechy swojej postaci: płeć, rasę,
      klasę, wyznanie i miejsce zamieszkania.
    </p>
    <StatList label="Wybrane cechy" :items="summary(data)" />
    <hr />
    <PageSection v-if="stepOf(data) === 'gender'" title="I. Wybierz płeć swojej postaci">
      <div class="actions">
        <ActionButton :action="chooseGender" :input="{ gender: 'male' }">Mężczyzna</ActionButton>
        <ActionButton :action="chooseGender" :input="{ gender: 'female' }">Kobieta</ActionButton>
      </div>
    </PageSection>
    <PageSection v-else-if="stepOf(data) === 'race'" title="II. Wybierz rasę swojej postaci">
      <ChoiceList v-slot="{ value }" label="Rasy" :options="raceOptions">
        <ActionButton :action="chooseRace" :input="{ race: value }">Wybierz tę rasę</ActionButton>
      </ChoiceList>
    </PageSection>
    <PageSection v-else-if="stepOf(data) === 'class'" title="III. Wybierz klasę swojej postaci">
      <ChoiceList v-slot="{ value }" label="Klasy" :options="classOptions">
        <ActionButton :action="chooseClass" :input="{ class: value }">Wybierz tę klasę</ActionButton>
      </ChoiceList>
    </PageSection>
    <PageSection v-else-if="stepOf(data) === 'disguise'" title="III.2 Wybierz fałszywą klasę swojej postaci">
      <p>Łotrzyk nie obnosi się ze swoją profesją. Tę klasę zobaczą inni mieszkańcy.</p>
      <div class="actions">
        <ActionButton v-for="item in CLASSES" :key="item" variant="quiet" :action="chooseDisguise" :input="{ class: item }">
          {{ CLASS_LABELS[item] }}
        </ActionButton>
      </div>
    </PageSection>
    <PageSection v-else-if="stepOf(data) === 'deity'" title="IV. Wybierz wyznanie swojej postaci">
      <ChoiceList v-slot="{ value }" label="Bóstwa" :options="deityOptions">
        <ActionButton :action="chooseDeity" :input="{ deity: value }">Wybierz to wyznanie</ActionButton>
      </ChoiceList>
      <p style="margin-top: 1rem"><button class="btn quiet" type="button" @click="atheist = true">Pozostań ateistą</button></p>
    </PageSection>
    <PageSection v-else-if="stepOf(data) === 'homeland'" title="V. Wybierz miejsce zamieszkania">
      <p>Wyboru miejsca zamieszkania można dokonać tylko raz.</p>
      <ChoiceList v-slot="{ value }" label="Miasta" :options="homelandOptions">
        <ActionButton :action="chooseHomeland" :input="{ homeland: value }">Zamieszkaj tutaj</ActionButton>
      </ChoiceList>
    </PageSection>
    <template v-else>
      <p>Twoja postać jest już stworzona.</p>
      <ul>
        <li><RouterLink to="/miasto">Wejdź do miasta</RouterLink></li>
        <li><RouterLink to="/wyznanie">Wyznanie</RouterLink></li>
        <li v-if="data.class === 'rogue'"><RouterLink to="/przebranie">Zmień fałszywą klasę</RouterLink></li>
      </ul>
    </template>
  </GamePage>
</template>
