<script setup lang="ts">
import { formatNumber, HOUSE_COSTS } from '@orodlin/shared'
import { reactive, ref } from 'vue'
import { RouterLink } from 'vue-router'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionButton, ActionForm, AmountField, GamePage, PageSection, StatList, TextField } from '@/ui'
import content from './content.json'
import { describeCost } from './cost'
import HouseTabs from './HouseTabs.vue'
import NoHome from './NoHome.vue'

const house = useGameQuery((api) => api.houses.workshop)
const build = useAction((api) => api.houses.build)
const addRooms = useAction((api) => api.houses.addRooms)
const addBedroom = useAction((api) => api.houses.addBedroom)
const addWardrobes = useAction((api) => api.houses.addWardrobes)
const beautify = useAction((api) => api.houses.beautify)

const name = ref('')
const amount = reactive<Record<'rooms' | 'wardrobes' | 'beauty', number | null>>({
  rooms: 1,
  wardrobes: 1,
  beauty: 1,
})
</script>

<template>
  <GamePage v-slot="{ data }" title="Warsztat budowlany" :query="house">
    <HouseTabs />
    <p>{{ content.workshop }}</p>
    <NoHome v-if="!data" />
    <template v-else>
      <StatList
        label="Stan budowy"
        :items="[
          { label: 'Punkty budowlane', value: formatNumber(data.points) },
          { label: 'Obszary ziemi', value: formatNumber(data.lands) },
          { label: 'Pokoje', value: formatNumber(data.rooms) },
          { label: 'Wolne pokoje', value: formatNumber(data.freeRooms) },
          { label: 'Szafy', value: formatNumber(data.wardrobes) },
          { label: 'Wartość domu', value: formatNumber(data.value) },
        ]"
      />
      <p v-if="!data.points" class="empty">
        Nie masz punktów budowlanych, aby wykonywać jakiekolwiek czynności z domem!
      </p>

      <PageSection v-if="!data.rooms" title="Budowa domu">
        <p>Koszt: {{ describeCost(HOUSE_COSTS.house) }}.</p>
        <ActionForm :action="build" :input="{ name }" submit="Buduj">
          <TextField v-model="name" name="name" label="Nazwa domu" :maxlength="60" />
        </ActionForm>
      </PageSection>
      <div v-else class="columns">
        <PageSection title="Rozbudowa domu">
          <p v-if="data.rooms === data.lands" class="empty">
            Brak wolnego miejsca. <RouterLink to="/domy/ziemia">Dokup ziemię</RouterLink>, aby rozbudować dom.
          </p>
          <ActionForm v-else :action="addRooms" :input="{ amount: amount.rooms }" submit="Rozbuduj dom" @done="amount.rooms = 1">
            <AmountField
              v-model="amount.rooms"
              name="amount"
              label="Ile pokoi"
              :hint="`Koszt: ${describeCost(HOUSE_COSTS.rooms(data.rooms, amount.rooms ?? 0))}`"
            />
          </ActionForm>
        </PageSection>
        <PageSection title="Sypialnia">
          <p v-if="data.bedroom">Masz już sypialnię.</p>
          <template v-else>
            <p>Koszt: {{ describeCost(HOUSE_COSTS.bedroom) }}.</p>
            <ActionButton :action="addBedroom" :input="undefined">Wybuduj sypialnię</ActionButton>
          </template>
        </PageSection>
        <PageSection title="Szafy">
          <ActionForm :action="addWardrobes" :input="{ amount: amount.wardrobes }" submit="Kup szafy" @done="amount.wardrobes = 1">
            <AmountField
              v-model="amount.wardrobes"
              name="amount"
              label="Ile szaf"
              :hint="`Koszt: ${describeCost(HOUSE_COSTS.wardrobes(data.wardrobes, amount.wardrobes ?? 0))}`"
            />
          </ActionForm>
        </PageSection>
        <PageSection title="Upiększanie domu">
          <p>{{ content.beauty }}</p>
          <ActionForm :action="beautify" :input="{ amount: amount.beauty }" submit="Pracuj" @done="amount.beauty = 1">
            <AmountField
              v-model="amount.beauty"
              name="amount"
              label="O ile podnieść wartość domu"
              :hint="`Koszt: ${describeCost(HOUSE_COSTS.beauty(amount.beauty ?? 0))}`"
            />
          </ActionForm>
        </PageSection>
      </div>
    </template>
  </GamePage>
</template>

<style scoped>
.columns {
  align-items: start;
}
</style>
