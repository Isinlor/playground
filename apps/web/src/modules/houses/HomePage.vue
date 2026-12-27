<script setup lang="ts">
import { formatNumber, LODGER_MIN_ROOMS } from '@orodlin/shared'
import { ref } from 'vue'
import { useAction, useGameQuery } from '@/lib/query'
import {
  ActionButton,
  ActionForm,
  AmountField,
  GamePage,
  PageSection,
  PlayerField,
  PlayerLink,
  StatList,
  TextField,
} from '@/ui'
import content from './content.json'
import HouseTabs from './HouseTabs.vue'
import NoHome from './NoHome.vue'

const home = useGameQuery((api) => api.houses.home)
const rename = useAction((api) => api.houses.rename)
const offer = useAction((api) => api.houses.offerHouse)
const addLodger = useAction((api) => api.houses.addLodger)
const removeLodger = useAction((api) => api.houses.removeLodger)
const leave = useAction((api) => api.houses.leave)
const rest = useAction((api) => api.houses.rest)
const sleep = useAction((api) => api.houses.sleep, { onSuccess: () => window.location.assign('/') })

const name = ref('')
const price = ref<number | null>(null)
const lodgerId = ref<number | null>(null)
</script>

<template>
  <GamePage v-slot="{ data }" title="Twój dom" :query="home">
    <HouseTabs />
    <NoHome v-if="!data" />
    <template v-else>
      <p>{{ content.home }}</p>
      <StatList
        label="Twój dom"
        :items="[
          { label: 'Nazwa domu', value: data.name || 'jeszcze bez nazwy' },
          { key: 'owner', label: 'Właściciel', value: data.owner.name },
          { key: 'lodger', label: 'Współlokator', value: 'Brak' },
          { label: 'Rozmiar', value: formatNumber(data.rooms) },
          { label: 'Ilość ziemi', value: formatNumber(data.lands) },
          { label: 'Wolnych pokoi', value: formatNumber(data.freeRooms) },
          { label: 'Wartość domu', value: `${formatNumber(data.value)} (${data.type})` },
          { label: 'Sypialnia', value: data.bedroom ? 'Tak' : 'Nie' },
          { label: 'Ilość szaf', value: formatNumber(data.wardrobes) },
          { label: 'Twoich przedmiotów w domu', value: formatNumber(data.items) },
        ]"
      >
        <template #owner><PlayerLink :player="data.owner" /></template>
        <template #lodger>
          <PlayerLink v-if="data.lodger" :player="data.lodger" />
          <template v-else>Brak</template>
        </template>
      </StatList>

      <PageSection v-if="data.bedroom" title="Sypialnia">
        <p>{{ content.bedroom }}</p>
        <p v-if="data.rested" class="muted">Dzisiaj już odpoczywałeś.</p>
        <div class="actions">
          <ActionButton :action="rest" :input="undefined">Odpocznij</ActionButton>
          <ActionButton variant="quiet" :action="sleep" :input="undefined">Idź spać</ActionButton>
        </div>
      </PageSection>

      <template v-if="data.mine">
        <PageSection v-if="data.rooms >= LODGER_MIN_ROOMS" title="Drugi mieszkaniec domu">
          <ActionButton
            v-if="data.lodger"
            variant="danger"
            :action="removeLodger"
            :input="undefined"
            :confirm="`Czy na pewno chcesz wyrzucić z domu gracza ${data.lodger.name}?`"
          >
            Usuń współlokatora
          </ActionButton>
          <ActionForm v-else :action="addLodger" :input="{ playerId: lodgerId }" submit="Dodaj współlokatora" @done="lodgerId = null">
            <PlayerField v-model="lodgerId" name="playerId" label="Współlokator" />
          </ActionForm>
        </PageSection>
        <PageSection v-if="data.rooms" title="Nazwa domu">
          <ActionForm :action="rename" :input="{ name }" submit="Zmień nazwę" @done="name = ''">
            <TextField v-model="name" name="name" label="Nowa nazwa domu" :maxlength="60" />
          </ActionForm>
        </PageSection>
        <PageSection title="Sprzedaż domu">
          <p>{{ content.sale }}</p>
          <ActionForm
            :action="offer"
            :input="{ price }"
            submit="Wystaw dom na sprzedaż"
            confirm="Czy na pewno chcesz wystawić swój dom na sprzedaż?"
            @done="price = null"
          >
            <AmountField v-model="price" name="price" label="Cena w sztukach złota" />
          </ActionForm>
        </PageSection>
      </template>
      <PageSection v-else title="Wyprowadzka">
        <ActionButton variant="danger" :action="leave" :input="undefined" confirm="Naprawdę chcesz opuścić dom?">
          Opuść dom
        </ActionButton>
      </PageSection>
    </template>
  </GamePage>
</template>
