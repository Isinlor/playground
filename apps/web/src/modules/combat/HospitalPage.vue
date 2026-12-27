<script setup lang="ts">
import { formatDecimal, formatNumber } from '@orodlin/shared'
import { ref, watch } from 'vue'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionButton, ActionForm, AmountField, GamePage, PageSection } from '@/ui'

const hospital = useGameQuery((api) => api.combat.hospital.overview)
const healAll = useAction((api) => api.combat.hospital.healAll)
const heal = useAction((api) => api.combat.hospital.heal)
const resurrect = useAction((api) => api.combat.hospital.resurrect)
const points = ref<number | null>(null)
// Podpowiadamy tyle, na ile gracza stać.
watch(
  () => hospital.data.value?.affordable,
  (affordable) => (points.value = affordable ?? null),
  { immediate: true },
)
</script>

<template>
  <GamePage v-slot="{ data }" title="Uzdrowiciel" :query="hospital">
    <PageSection v-if="data.dead" title="Wskrzeszenie">
      <p v-if="data.charmed">
        Jesteś pod wpływem mikstury wskrzeszenia. Czy chcesz się wskrzesić bez utraty Punktów Doświadczenia?
      </p>
      <p v-else>Czy chcesz, aby twa dusza wróciła do ciała? Stracisz przy tym część doświadczenia.</p>
      <p>Będzie to kosztowało <strong>{{ formatNumber(data.cost) }}</strong> sztuk złota.</p>
      <ActionButton :action="resurrect">Wskrześ mnie</ActionButton>
    </PageSection>
    <p v-else-if="data.missing === 0">Nie marnuj mojego czasu! Nic ci nie dolega.</p>
    <template v-else>
      <PageSection title="Pełne leczenie">
        <p>- Czy możesz mnie uzdrowić?</p>
        <p>
          - Jasne, <template v-if="data.discounted">twój klan ma zniżkę na leczenie. Będzie</template><template v-else>będzie</template>
          cię to kosztowało <strong>{{ formatNumber(data.cost) }}</strong> sztuk złota.
        </p>
        <ActionButton :action="healAll">Uzdrów mnie</ActionButton>
      </PageSection>
      <PageSection title="Częściowe leczenie">
        <p>Za wyleczenie jednego punktu życia zapłacisz <strong>{{ formatDecimal(data.perHp) }}</strong> sztuk złota.</p>
        <ActionForm :action="heal" :input="{ points }" submit="Ulecz" variant="quiet" inline>
          <AmountField v-model="points" name="points" label="Ile punktów życia" :max="data.missing" />
        </ActionForm>
      </PageSection>
    </template>
  </GamePage>
</template>
