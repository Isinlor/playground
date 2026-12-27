<script setup lang="ts">
import { GamePage, RichText } from '@/ui'
import content from './content.json'
</script>

<template>
  <GamePage title="Dotacje"><RichText :source="content.donations" /></GamePage>
</template>
