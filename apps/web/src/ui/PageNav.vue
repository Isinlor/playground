<script setup lang="ts">
const props = defineProps<{ pages: number; label?: string }>()
const page = defineModel<number>({ required: true })
const visible = () =>
  Array.from({ length: props.pages }, (_, index) => index + 1).filter(
    (n) => n === 1 || n === props.pages || Math.abs(n - page.value) <= 2,
  )
</script>

<template>
  <nav v-if="pages > 1" class="actions" :aria-label="label ?? 'Strony'">
    <button type="button" class="btn quiet small" :disabled="page <= 1" @click="page--">Poprzednia</button>
    <button
      v-for="n in visible()"
      :key="n"
      type="button"
      class="btn small"
      :class="{ quiet: n !== page }"
      :aria-label="`Strona ${n}`"
      :aria-current="n === page ? 'page' : undefined"
      @click="page = n"
    >
      {{ n }}
    </button>
    <button type="button" class="btn quiet small" :disabled="page >= pages" @click="page++">Następna</button>
  </nav>
</template>
