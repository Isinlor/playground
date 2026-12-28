<script setup lang="ts">
import { improvementCost, type OutpostImprovement, type Resource } from '@orodlin/shared'
import { computed, ref } from 'vue'
import { useAction } from '@/lib/query'
import { ActionForm, AmountField, PageSection, ResourceAmount } from '@/ui'

/** Rozbudowa strażnicy z podglądem kosztu. */
const props = defineProps<{
  title: string
  kind: OutpostImprovement
  label: string
  submit: string
  current: number
  affordable: number
}>()
const by = ref<number | null>(null)
const improve = useAction((api) => api.outposts.improve, { onSuccess: () => (by.value = null) })
const cost = computed(() => improvementCost(props.kind, props.current, by.value || 1))
</script>

<template>
  <PageSection :title="title">
    <ActionForm :action="improve" :input="{ kind, by }" :submit="submit">
      <AmountField v-model="by" name="by" :label="label" :max="affordable" />
      <p class="actions">
        Koszt:
        <ResourceAmount resource="gold" :amount="cost.gold" />
        <ResourceAmount
          v-for="(amount, resource) in cost.resources"
          :key="resource"
          :resource="resource as Resource"
          :amount="amount ?? 0"
        />
      </p>
    </ActionForm>
  </PageSection>
</template>
