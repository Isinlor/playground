<script setup lang="ts">
import { computed } from 'vue'
import { useRoute } from 'vue-router'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionButton, GamePage } from '@/ui'

const route = useRoute()
const providers = useGameQuery((api) => api.auth.linkedProviders)
const unlink = useAction((api) => api.auth.unlinkProvider)
const notice = computed(() =>
  route.query.blad === 'zajete'
    ? 'To konto jest już połączone z inną postacią.'
    : route.query.polaczono
      ? 'Konto zostało połączone z Twoją postacią.'
      : null,
)
</script>

<template>
  <GamePage v-slot="{ data }" title="Połączone konta" :query="providers">
    <p v-if="notice" role="status"><strong>{{ notice }}</strong></p>
    <p>Po połączeniu konta możesz wchodzić do gry bez wpisywania hasła.</p>
    <ul class="cards">
      <li v-for="item in data" :key="item.provider" class="card">
        <h2>{{ item.label }}</h2>
        <ActionButton
          v-if="item.linked"
          variant="quiet"
          :action="unlink"
          :input="{ provider: item.provider }"
          :confirm="`Odłączyć konto ${item.label}?`"
        >
          Odłącz {{ item.label }}
        </ActionButton>
        <a v-else-if="item.available" class="btn" :href="`/api/oauth/${item.provider}/start`">Połącz z {{ item.label }}</a>
        <p v-else class="muted">Niedostępne na tym serwerze.</p>
      </li>
    </ul>
  </GamePage>
</template>
