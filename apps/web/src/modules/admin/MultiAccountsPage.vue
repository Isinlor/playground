<script setup lang="ts">
import AccountGroups from './AccountGroups.vue'
import CompareAccounts from './CompareAccounts.vue'
import SignupAlerts from './SignupAlerts.vue'
import StaffPage from './StaffPage.vue'
</script>

<template>
  <StaffPage title="Szukanie multikont" :can="['adminStuff']">
    <AccountGroups />
    <CompareAccounts id="porownanie" />
    <SignupAlerts />
  </StaffPage>
</template>
