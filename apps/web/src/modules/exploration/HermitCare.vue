<script setup lang="ts">
import { formatNumber, LOCATION_LABELS } from '@orodlin/shared'
import { ref } from 'vue'
import { formatDateTime } from '@/lib/dates'
import { useAction, useGameQuery } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import { ActionButton, PageSection, RichText } from '@/ui'
import content from './content.json'

/** To, co widzi zmarły w dziczy: droga duszy do miasta albo opieka pustelnika. */
defineProps<{ town: Outputs['exploration']['place']['overview']['town']; offering: number }>()
const world = useGameQuery((api) => api.shell.world)
const returnSoul = useAction((api) => api.exploration.place.returnSoul)
const resurrect = useAction((api) => api.exploration.place.resurrect)
const step = ref<'decision' | 'hermit' | 'waiting'>('decision')
</script>

<template>
  <PageSection v-if="step === 'decision'" title="Śmierć">
    <p>Nie ma już w tobie życia. Co ma począć twoja dusza?</p>
    <div class="actions">
      <ActionButton :action="returnSoul">Powrót do: {{ LOCATION_LABELS[town] }}</ActionButton>
      <button type="button" class="btn quiet" @click="step = 'hermit'">Pozostań na miejscu</button>
    </div>
  </PageSection>
  <PageSection v-else title="Pustelnik">
    <RichText :source="step === 'hermit' ? content.hermit.arrival : content.hermit.waiting" />
    <p v-if="step === 'waiting' && world.data.value">
      Czar zadziała przy najbliższym resecie: <strong>{{ formatDateTime(world.data.value.nextReset) }}</strong>.
    </p>
    <p>Ofiara: <strong>{{ formatNumber(offering) }}</strong> sztuk złota.</p>
    <div class="actions">
      <ActionButton :action="resurrect">Skorzystaj z pobłogosławionej wody</ActionButton>
      <button v-if="step === 'hermit'" type="button" class="btn quiet" @click="step = 'waiting'">
        Zaczekaj, aż pustelnik przygotuje czar
      </button>
      <button type="button" class="btn quiet" @click="step = 'decision'">Wróć</button>
    </div>
  </PageSection>
</template>
