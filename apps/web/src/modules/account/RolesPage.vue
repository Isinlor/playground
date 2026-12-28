<script setup lang="ts">
import { RouterLink } from 'vue-router'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionButton, GamePage } from '@/ui'

const roles = useGameQuery((api) => api.account.roles)
const choose = useAction((api) => api.account.setMainRole)
</script>

<template>
  <GamePage title="Twoje rangi" :query="roles">
    <template #head><RouterLink to="/konto">Wróć do opcji konta</RouterLink></template>
    <template #default="{ data }">
      <p>Główną rangę widać obok Twojego imienia.</p>
      <ul>
        <li v-for="role in data" :key="role.id">
          <img class="icon" :src="role.icon" alt="" />{{ ' ' }}
          <strong v-if="role.isMain">{{ role.name }} (główna)</strong>
          <template v-else>
            {{ role.name }}{{ ' ' }}
            <ActionButton
              :action="choose"
              :input="{ roleId: role.id }"
              variant="quiet small"
            >
              Zmień na główną
            </ActionButton>
          </template>
        </li>
      </ul>
    </template>
  </GamePage>
</template>
