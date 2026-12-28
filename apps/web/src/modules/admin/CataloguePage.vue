<script setup lang="ts">
import NewItemForm from './NewItemForm.vue'
import NewPlanForm from './NewPlanForm.vue'
import NewSpellForm from './NewSpellForm.vue'
import StaffPage from './StaffPage.vue'
</script>

<template>
  <StaffPage title="Przedmioty, plany i czary" :can="['adminStuff']">
    <NewItemForm />
    <NewPlanForm />
    <NewSpellForm />
  </StaffPage>
</template>
