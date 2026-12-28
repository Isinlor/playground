<script setup lang="ts">
import { useMe } from '@/lib/me'
import CreateAccount from './CreateAccount.vue'
import InactivePlayers from './InactivePlayers.vue'
import RemoveAccount from './RemoveAccount.vue'
import ResetAccount from './ResetAccount.vue'
import StaffPage from './StaffPage.vue'

const { can } = useMe()
</script>

<template>
  <StaffPage title="Konta graczy" :can="['adminStuff', 'createPlayers', 'resetPlayers']">
    <CreateAccount v-if="can('createPlayers')" />
    <ResetAccount v-if="can('resetPlayers')" />
    <template v-if="can('adminStuff')">
      <RemoveAccount />
      <InactivePlayers />
    </template>
  </StaffPage>
</template>
