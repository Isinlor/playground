<script setup lang="ts">
import { formatDecimal, formatNumber } from '@orodlin/shared'
import { computed, ref, watch } from 'vue'
import { useRouter } from 'vue-router'
import { useFlash } from '@/lib/flash'
import { useAction, useGameQuery } from '@/lib/query'
import {
  ActionButton,
  ActionForm,
  AmountField,
  GamePage,
  PageSection,
  PlayerField,
  RichText,
  StatList,
  TextField,
} from '@/ui'
import CoreTabs from './CoreTabs.vue'
import CostList from './CostList.vue'
import { ARENAS, ageLabel, coreLabel, GENDERS, statusLabel, talentsLabel } from './labels'

const props = defineProps<{ id: number }>()
/** Chowaniec odszedł do kogoś innego albo na wolność: nie pytaj już o niego. */
const gone = ref(false)
const card = useGameQuery(
  (api) => api.cores.details,
  () => ({ id: props.id }),
  { enabled: () => !gone.value },
)
const router = useRouter()
const flash = useFlash()
function leave() {
  gone.value = true
  flash.keepForNextPage()
  void router.push('/chowance/moje')
}

const rename = useAction((api) => api.cores.rename)
const heal = useAction((api) => api.cores.heal)
const resurrect = useAction((api) => api.cores.resurrect)
const enterArena = useAction((api) => api.cores.enterArena)
const leaveArena = useAction((api) => api.cores.leaveArena)
const offer = useAction((api) => api.cores.market.offer)
const withdraw = useAction((api) => api.cores.market.withdraw)
const pass = useAction((api) => api.cores.pass, { onSuccess: leave })
const free = useAction((api) => api.cores.free, { onSuccess: leave })

const name = ref('')
const price = ref<number | null>(null)
const recipient = ref<number | null>(null)
watch(
  () => card.data.value?.name,
  (current) => (name.value = current ?? ''),
  { immediate: true },
)

const stats = computed(() => {
  const core = card.data.value
  if (!core) return []
  const status =
    core.price === null ? statusLabel(core) : `${statusLabel(core)} (${formatNumber(core.price)} sztuk złota)`
  return [
    { label: 'Imię', value: core.name || 'brak' },
    { label: 'Gatunek', value: core.species },
    { label: 'Płeć', value: GENDERS[core.gender] },
    { label: 'Status', value: status },
    { label: 'Punkty życia', value: `${formatDecimal(core.hp)} / ${formatDecimal(core.maxHp)}` },
    { label: 'Atak', value: formatDecimal(core.attack) },
    { label: 'Obrona', value: formatDecimal(core.defence) },
    { label: 'Szybkość', value: formatDecimal(core.speed) },
    { label: 'Arena', value: ARENAS[core.arena].label },
    { label: 'Atuty', value: talentsLabel(core.talents) },
    { label: 'Wiek', value: ageLabel(core) },
    { label: 'Zwycięstw', value: core.wins },
    { label: 'Porażek', value: core.losses },
  ]
})
</script>

<template>
  <GamePage v-slot="{ data: core }" title="Karta chowańca" :query="card">
    <CoreTabs />
    <h2>{{ coreLabel(core) }}</h2>
    <StatList label="Cechy chowańca" :items="stats" />
    <div class="columns">
      <PageSection title="Zmiana imienia">
        <ActionForm inline :action="rename" :input="{ id: core.id, name }" submit="Zmień imię">
          <TextField v-model="name" name="name" label="Nowe imię" :maxlength="30" />
        </ActionForm>
      </PageSection>
      <PageSection title="Zdrowie">
        <template v-if="core.healCost">
          <p>Za uleczenie chowańca zapłacisz: <CostList :cost="core.healCost" /></p>
          <ActionButton :action="heal" :input="{ id: core.id }">Ulecz</ActionButton>
        </template>
        <template v-else-if="core.resurrectionCost">
          <p>Za wskrzeszenie chowańca zapłacisz: <CostList :cost="core.resurrectionCost" /></p>
          <ActionButton :action="resurrect" :input="{ id: core.id }">Wskrześ</ActionButton>
        </template>
        <p v-else>Chowaniec jest w pełni sił.</p>
      </PageSection>
      <PageSection v-if="core.status === 'arena' || (core.status === 'idle' && core.hp > 0)" title="Arena">
        <template v-if="core.status === 'arena'">
          <p>Możesz wykreślić chowańca z areny. Musisz zapłacić za to: <CostList :cost="core.arenaFee" /></p>
          <ActionButton :action="leaveArena" :input="{ id: core.id }">Wycofaj z areny</ActionButton>
        </template>
        <template v-else>
          <p>
            Możesz zapisać chowańca na arenę, aby mógł walczyć z chowańcami innych graczy. Musisz zapłacić za to:
            <CostList :cost="core.arenaFee" />
          </p>
          <ActionButton :action="enterArena" :input="{ id: core.id }">Zapisz na arenę</ActionButton>
        </template>
      </PageSection>
      <PageSection v-if="core.status === 'market' || (core.status === 'idle' && core.hp > 0)" title="Sprzedaż">
        <ActionButton v-if="core.status === 'market'" :action="withdraw" :input="{ coreId: core.id }">Wycofaj ofertę</ActionButton>
        <ActionForm v-else inline :action="offer" :input="{ coreId: core.id, price }" submit="Sprzedaj">
          <AmountField v-model="price" name="price" label="Cena" />
        </ActionForm>
      </PageSection>
      <PageSection v-if="core.status === 'idle'" title="Przekazanie">
        <ActionForm inline :action="pass" :input="{ ids: [core.id], playerId: recipient }" submit="Przekaż">
          <PlayerField v-model="recipient" name="playerId" label="Nowy właściciel" />
        </ActionForm>
      </PageSection>
      <PageSection title="Wolność">
        <ActionButton
          variant="danger"
          :action="free"
          :input="{ ids: [core.id] }"
          confirm="Możesz uwolnić chowańca. Nie będziesz go mógł potem odzyskać."
        >
          Uwolnij
        </ActionButton>
      </PageSection>
    </div>
    <PageSection title="Opis"><RichText :source="core.description" /></PageSection>
  </GamePage>
</template>
