<script setup lang="ts">
import { computed } from 'vue'
import { useRoute } from 'vue-router'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionButton, GamePage } from '@/ui'

const route = useRoute()
const token = computed(() => String(route.query.token ?? ''))
const pending = useGameQuery(
  (api) => api.account.pendingReset,
  () => ({ token: token.value }),
)
const confirm = useAction((api) => api.account.confirmReset)
const cancel = useAction((api) => api.account.cancelReset)
</script>

<template>
  <GamePage v-slot="{ data }" title="Reset postaci" :query="pending">
    <p v-if="!data">Nie ma takiego zgłoszenia. Odnośnik wygasł albo został już użyty.</p>
    <template v-else>
      <p>
        Za chwilę <strong>{{ data.name }}</strong> zacznie wszystko od nowa: bez rasy, klasy, poziomów, umiejętności,
        domu i chowańców. Tej decyzji nie da się cofnąć.
      </p>
      <div class="actions">
        <ActionButton :action="confirm" :input="{ token }" variant="danger">Zresetuj postać</ActionButton>
        <ActionButton :action="cancel" :input="{ token }" variant="quiet">Anuluj reset</ActionButton>
      </div>
    </template>
  </GamePage>
</template>
