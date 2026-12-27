<script setup lang="ts">
import { ref } from 'vue'
import { formatDateTime } from '@/lib/dates'
import { useAction, useGameQuery } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import { ActionButton, ActionForm, BBCodeField, PageNav, PageSection, PlayerLink, RichText } from '@/ui'

/** Komentarze pod plotką, wieścią, artykułem gazety, tekstem w bibliotece albo ankietą. */
const props = defineProps<{ subject: 'gossip' | 'update' | 'article' | 'text' | 'poll'; id: number }>()

const page = ref(1)
const list = useGameQuery(
  (api) => api.news.comments.list,
  () => ({ subject: props.subject, id: props.id, page: page.value }),
)
const add = useAction((api) => api.news.comments.add)
const remove = useAction((api) => api.news.comments.remove)
const body = ref('')

type Comment = Outputs['news']['comments']['list']['comments'][number]
const target = (comment: Comment) => ({ subject: props.subject, id: props.id, commentId: comment.id })
</script>

<template>
  <PageSection title="Komentarze">
    <template v-if="list.data.value">
      <ActionForm :action="add" :input="{ subject, id, body }" submit="Dodaj komentarz" @done="((body = ''), (page = 1))">
        <BBCodeField v-model="body" name="body" label="Twój komentarz" :rows="4" :maxlength="5000" />
      </ActionForm>
      <ul v-if="list.data.value.comments.length" class="stack" aria-label="Lista komentarzy">
        <li v-for="comment in list.data.value.comments" :key="comment.id" class="card">
          <p class="actions">
            <strong><PlayerLink :player="comment.author" /></strong>
            <time class="muted" :datetime="`${comment.createdAt}`">{{ formatDateTime(comment.createdAt) }}</time>
            <ActionButton
              v-if="list.data.value.canRemove"
              :action="remove"
              :input="target(comment)"
              variant="danger small"
              confirm="Na pewno skasować ten komentarz?"
            >
              Skasuj
            </ActionButton>
          </p>
          <RichText :source="comment.body" />
        </li>
      </ul>
      <p v-else class="empty">Nikt jeszcze niczego nie skomentował.</p>
      <PageNav v-model="page" :pages="list.data.value.pages" label="Strony komentarzy" />
    </template>
  </PageSection>
</template>
