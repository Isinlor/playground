<script setup lang="ts">
import { formatDecimal, formatNumber, LOCATION_LABELS } from '@orodlin/shared'
import { RouterLink } from 'vue-router'
import type { Outputs } from '@/lib/trpc'
import VitalMeter from './VitalMeter.vue'

defineProps<{ me: NonNullable<Outputs['shell']['me']> }>()
</script>

<template>
  <section class="vitals" aria-label="Stan postaci">
    <div>
      <div class="label"><span>Zdrowie</span></div>
      <VitalMeter :bars="me.preferences.graphBars" label="Zdrowie" :value="me.hp" :max="me.maxHp" tone="hp" />
    </div>
    <div v-if="me.maxMana !== null">
      <div class="label"><span>Mana</span></div>
      <VitalMeter :bars="me.preferences.graphBars" label="Mana" :value="me.mana" :max="me.maxMana" tone="mana" />
    </div>
    <div>
      <div class="label"><span>Doświadczenie</span><span>Poziom <strong data-testid="level">{{ me.level }}</strong></span></div>
      <VitalMeter :bars="me.preferences.graphBars" label="Doświadczenie" :value="me.exp" :max="me.expNeeded" tone="exp" />
    </div>
    <div>
      <div class="label"><span>Energia</span><strong data-testid="energy">{{ formatDecimal(me.energy) }}</strong></div>
      <div class="label"><span>Miejsce</span><strong data-testid="location">{{ LOCATION_LABELS[me.location] }}</strong></div>
    </div>
    <div>
      <div class="label"><span>Złoto</span><strong data-testid="gold">{{ formatNumber(me.gold) }}</strong></div>
      <div class="label"><RouterLink to="/skarbiec">W banku</RouterLink><strong data-testid="bank">{{ formatNumber(me.bank) }}</strong></div>
    </div>
    <div>
      <div class="label"><span>Mithril</span><strong data-testid="mithril">{{ formatNumber(me.mithril) }}</strong></div>
      <div class="label"><span>Punkty Wiary</span><strong data-testid="faith">{{ formatNumber(me.faith) }}</strong></div>
    </div>
  </section>
</template>
