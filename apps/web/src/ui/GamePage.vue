<script setup lang="ts" generic="T">
import { computed } from 'vue'
import { RouterLink } from 'vue-router'
import type { GameQuery } from '@/lib/query-types'
import { toApiError } from '@/lib/trpc'

/**
 * Rama strony: nagłówek, stan ładowania i odmowa dostępu.
 *
 *   <GamePage title="Skarbiec" :query="bank" v-slot="{ data }"> … </GamePage>
 */
const props = defineProps<{
  title: string
  query?: GameQuery<T>
  /** Adres artykułu pomocy. */
  help?: string
}>()
defineSlots<{ default?(props: { data: T }): unknown; head?(): unknown }>()

const error = computed(() => (props.query?.error.value ? toApiError(props.query.error.value) : null))
const data = computed(() => props.query?.data.value as T)
const ready = computed(() => !props.query || props.query.data.value !== undefined)
</script>

<template>
  <section class="panel" :aria-busy="query?.isPending.value ? 'true' : undefined">
    <header class="panel-head">
      <h1>{{ title }}</h1>
      <slot name="head">
        <RouterLink v-if="help" :to="help">Pomoc</RouterLink>
      </slot>
    </header>
    <div class="panel-body">
      <div v-if="error" role="alert">
        <p>{{ error.message }}</p>
        <button v-if="error.code === 'OFFLINE'" class="btn" type="button" @click="query?.refetch()">
          Spróbuj ponownie
        </button>
        <RouterLink v-else to="/">Wróć</RouterLink>
      </div>
      <slot v-else-if="ready" :data="data" />
      <p v-else class="empty" role="status">Wczytywanie…</p>
    </div>
  </section>
</template>
