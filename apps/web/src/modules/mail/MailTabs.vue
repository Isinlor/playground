<script setup lang="ts">
import { TabBar } from '@/ui'
</script>

<template>
  <TabBar
    label="Poczta"
    :tabs="[
      { to: '/wiadomosci', label: 'Wiadomości' },
      { to: '/wiadomosci/nowa', label: 'Napisz wiadomość' },
      { to: '/wiadomosci/zbanowani', label: 'Zbanowani' },
    ]"
  />
</template>
