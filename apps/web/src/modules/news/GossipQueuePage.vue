<script setup lang="ts">
import { ref } from 'vue'
import { RouterLink } from 'vue-router'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionButton, GamePage, PageSection } from '@/ui'
import StoryArticle from './StoryArticle.vue'
import StoryForm from './StoryForm.vue'

const queue = useGameQuery((api) => api.news.gossip.queue)
const edit = useAction((api) => api.news.gossip.edit)
const accept = useAction((api) => api.news.gossip.accept)
const reject = useAction((api) => api.news.gossip.reject)
const editing = ref<number | null>(null)
</script>

<template>
  <GamePage v-slot="{ data }" title="Oczekujące plotki" :query="queue">
    <p>Zaakceptowane plotki rozchodzą się po krainie po jednej dziennie, począwszy od najstarszej.</p>
    <PageSection v-for="story in data" :key="story.id" :title="story.title">
      <StoryForm
        v-if="editing === story.id"
        :id="story.id"
        :action="edit"
        :initial="story"
        submit="Zapisz"
        can-fable
        @done="editing = null"
      >
        <template #extra>
          <button type="button" class="btn quiet" @click="editing = null">Anuluj</button>
        </template>
      </StoryForm>
      <StoryArticle v-else :story="story" :date="story.createdAt">
        <div class="actions">
          <ActionButton :action="accept" :input="{ id: story.id }" variant="small">Zaakceptuj</ActionButton>
          <button type="button" class="btn quiet small" @click="editing = story.id">Popraw</button>
          <ActionButton :action="reject" :input="{ id: story.id }" variant="danger small" confirm="Na pewno odrzucić tę plotkę?">
            Odrzuć
          </ActionButton>
        </div>
      </StoryArticle>
    </PageSection>
    <p v-if="!data.length" class="empty">Żadna plotka nie czeka na decyzję.</p>
    <RouterLink to="/plotki">Wróć do plotek</RouterLink>
  </GamePage>
</template>
