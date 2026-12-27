<script setup lang="ts">
import { onMounted, useTemplateRef } from 'vue'

const props = defineProps<{ siteKey: string }>()
const model = defineModel<string | undefined>()
const box = useTemplateRef<HTMLDivElement>('box')

interface Recaptcha {
  ready(callback: () => void): void
  render(element: HTMLElement, options: { sitekey: string; callback: (token: string) => void }): void
}
onMounted(async () => {
  const host = window as unknown as { grecaptcha?: Recaptcha }
  if (!host.grecaptcha) {
    await new Promise((resolve, reject) => {
      const script = document.createElement('script')
      script.src = 'https://www.google.com/recaptcha/api.js?render=explicit&hl=pl'
      script.onload = resolve
      script.onerror = reject
      document.head.append(script)
    })
  }
  host.grecaptcha?.ready(() => {
    host.grecaptcha?.render(box.value!, {
      sitekey: props.siteKey,
      callback: (token) => (model.value = token),
    })
  })
})
</script>

<template><div ref="box" /></template>
