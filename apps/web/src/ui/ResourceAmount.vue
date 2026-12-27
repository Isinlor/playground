<script setup lang="ts">
import { formatNumber, RESOURCE_LABELS, type Resource, resourceIcon } from '@orodlin/shared'

defineProps<{ resource: Resource | 'gold'; amount: number }>()
</script>

<template>
  <span>
    <img
      class="icon"
      :src="resource === 'gold' ? '/images/icons/gold.png' : `/images/icons/minerals/medium/${resourceIcon(resource)}`"
      :alt="resource === 'gold' ? 'złoto' : RESOURCE_LABELS[resource]"
      :title="resource === 'gold' ? 'złoto' : RESOURCE_LABELS[resource]"
    />
    {{ formatNumber(amount) }}
  </span>
</template>
