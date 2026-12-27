<script setup lang="ts">
import { computed, ref, watch } from 'vue'
import { RouterLink, useRouter } from 'vue-router'
import { formatDateTime } from '@/lib/dates'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionButton, ActionForm, BBCodeField, PageSection, PlayerLink, RichText } from '@/ui'
import TribePage from './TribePage.vue'

const props = defineProps<{ id: string }>()
const router = useRouter()
const topicId = computed(() => Number(props.id))
const topic = useGameQuery(
  (api) => api.tribes.forum.topic,
  () => ({ topicId: topicId.value }),
)
const body = ref('')
const reply = useAction((api) => api.tribes.forum.reply, { onSuccess: () => (body.value = '') })
const setSticky = useAction((api) => api.tribes.forum.setSticky)
const removeReply = useAction((api) => api.tribes.forum.removeReply)
const removeTopic = useAction((api) => api.tribes.forum.removeTopic, {
  onSuccess: () => void router.push('/moj-klan/forum'),
})
const markRead = useAction((api) => api.tribes.forum.markRead, { silent: true })
/** Temat jest przeczytany, gdy na ekranie widać jego ostatni wpis. */
watch(
  () => topic.data.value && `${props.id}:${topic.data.value.replies.at(-1)?.id ?? 0}`,
  (seen) => {
    if (seen) void markRead.run({ topicId: topicId.value })
  },
  { immediate: true },
)
const quote = (text: string) => {
  body.value = `${body.value}[quote]${text}[/quote]\n`
}
</script>

<template>
  <TribePage v-slot="{ data }" :title="topic.data.value?.title ?? 'Forum klanu'" :query="topic">
    <article v-for="(post, index) in [data, ...data.replies]" :key="post.id * 2 + (index ? 1 : 0)" class="card" :aria-label="index ? `Odpowiedź ${index}` : 'Temat'">
      <p class="muted">
        <PlayerLink :player="post.author" />, <time :datetime="String(post.createdAt)">{{ formatDateTime(post.createdAt) }}</time>
      </p>
      <RichText :source="post.body" />
      <div class="actions">
        <button type="button" class="btn quiet small" @click="quote(post.body)">Cytuj</button>
        <template v-if="data.canManage">
          <ActionButton v-if="index" :action="removeReply" :input="{ replyId: post.id }" variant="danger small" confirm="Skasować ten wpis?">
            Skasuj
          </ActionButton>
          <template v-else>
            <ActionButton :action="setSticky" :input="{ topicId: data.id, sticky: !data.sticky }" variant="quiet small">
              {{ data.sticky ? 'Odklej' : 'Przyklej' }}
            </ActionButton>
            <ActionButton :action="removeTopic" :input="{ topicId: data.id }" variant="danger small" confirm="Skasować cały temat?">
              Skasuj temat
            </ActionButton>
          </template>
        </template>
      </div>
    </article>
    <PageSection title="Odpowiedz">
      <ActionForm :action="reply" :input="{ topicId: data.id, body }" submit="Odpowiedz">
        <BBCodeField v-model="body" name="body" label="Treść" :maxlength="20000" />
        <template #extra><RouterLink to="/moj-klan/forum">Wróć</RouterLink></template>
      </ActionForm>
    </PageSection>
  </TribePage>
</template>

<style scoped>
article {
  margin-bottom: 0.75rem;
}
</style>
