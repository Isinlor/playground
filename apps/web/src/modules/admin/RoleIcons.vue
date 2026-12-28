<script setup lang="ts">
import type { Outputs } from '@/lib/trpc'
import { PageSection } from '@/ui'
import RoleIcon from './RoleIcon.vue'

defineProps<{ role: Outputs['admin']['roles']['show'] }>()
</script>

<template>
  <PageSection title="Obrazki">
    <p>Obrazek (jpg, gif lub png, najwyżej 100 kB) stoi przy imieniu każdego, kto nosi tę rangę jako główną.</p>
    <div class="columns">
      <RoleIcon :key="`male-${role.id}`" :role-id="role.id" gender="male" label="Obrazek męski" :icon="role.maleIcon" />
      <RoleIcon :key="`female-${role.id}`" :role-id="role.id" gender="female" label="Obrazek żeński" :icon="role.femaleIcon" />
    </div>
  </PageSection>
</template>
