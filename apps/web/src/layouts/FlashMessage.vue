<script setup lang="ts">
import { useFlash } from '@/lib/flash'
import { RichText } from '@/ui'

const flash = useFlash()
</script>

<template>
  <div
    v-if="flash.current"
    :key="flash.current.id"
    class="flash"
    :class="flash.current.tone"
    :role="flash.current.tone === 'danger' ? 'alert' : 'status'"
    data-testid="flash"
    :data-id="flash.current.id"
  >
    <RichText :source="flash.current.text" />
  </div>
</template>
