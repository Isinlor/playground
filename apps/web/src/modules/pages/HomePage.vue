<script setup lang="ts">
import { RouterLink } from 'vue-router'
import { formatDate } from '@/lib/dates'
import { useMe } from '@/lib/me'
import { useGameQuery } from '@/lib/query'
import { GamePanel, RichText } from '@/ui'
import { classOptions } from '../character/options'
import about from './content/about.json'
import LoginBox from './LoginBox.vue'

const { me } = useMe()
const news = useGameQuery((api) => api.news.updates.public)
const PATHS = [
  {
    title: 'Pokonaj Strażnika Skarbu',
    text: 'W pojedynkę zmierz się z najsilniejszą bestią krainy i zapisz swoje imię w Hali Chwały.',
  },
  {
    title: 'Zbuduj Astralną Machinę',
    text: 'Zwołaj klan i wspólnie wznieście budowlę, na którą trzeba pracy wszystkich rzemiosł.',
  },
  {
    title: 'Żyj po swojemu',
    text: 'Wykuwaj miecze, hoduj chowańce, szukaj skarbów, handluj na targowisku albo po prostu przesiaduj w tawernie.',
  },
]
</script>

<template>
  <section class="hero" :class="{ guest: !me }">
    <div class="pitch">
      <h1>Witaj w Orodlinie</h1>
      <p>
        Tekstowa gra fabularna w świecie miecza i magii. Stwórz postać, zamieszkaj w nadmorskim Meredith albo w górskim
        Agarakar i napisz własny rozdział kronik Królestwa. Wystarczy przeglądarka.
      </p>
      <div class="actions">
        <template v-if="me"><RouterLink class="btn" to="/miasto">Wejdź do gry</RouterLink></template>
        <template v-else>
          <RouterLink class="btn" to="/rejestracja">Załóż konto</RouterLink>
          <RouterLink class="btn quiet" to="/o-grze">Dowiedz się więcej</RouterLink>
        </template>
      </div>
    </div>
    <LoginBox v-if="!me" class="login" />
  </section>

  <GamePanel title="Co na Ciebie czeka">
    <ul class="cards">
      <li v-for="path in PATHS" :key="path.title" class="card">
        <h3>{{ path.title }}</h3>
        <p>{{ path.text }}</p>
      </li>
    </ul>
  </GamePanel>

  <GamePanel title="Kim zostaniesz?">
    <ul class="classes">
      <li v-for="profession in classOptions" :key="profession.value">
        <RouterLink :to="`/encyklopedia/klasy#${profession.value}`">
          <img :src="profession.image" alt="" width="96" height="96" />
          <span>{{ profession.label }}</span>
        </RouterLink>
      </li>
    </ul>
    <p>
      Każdą z klas możesz połączyć z jedną z sześciu ras: od człowieka i elfa po krasnoluda, hobbita, jaszczuroczłeka i
      gnoma. <RouterLink to="/encyklopedia/rasy">Poznaj rasy Orodlinu</RouterLink>.
    </p>
  </GamePanel>

  <GamePanel title="Ostatnie wieści">
    <template #head><RouterLink to="/aktualnosci">Wszystkie</RouterLink></template>
    <article v-if="news.data.value?.[0]" :aria-label="news.data.value[0].title">
      <h3>{{ news.data.value[0].title }}</h3>
      <p class="muted">{{ formatDate(news.data.value[0].createdAt) }}, {{ news.data.value[0].author.name }}</p>
      <RichText :source="news.data.value[0].body" />
    </article>
    <p v-else class="empty">Heroldowie nie mają jeszcze nic do ogłoszenia.</p>
  </GamePanel>

  <GamePanel title="Prolog">
    <RichText :source="about.story" />
  </GamePanel>
</template>

<style scoped>
.hero {
  display: grid;
  align-items: center;
  gap: 1.5rem;
  margin-bottom: var(--gap);
  padding: clamp(1.25rem, 4vw, 2.75rem);
  border: 1px solid #4d3826;
  border-radius: var(--radius);
  background:
    linear-gradient(100deg, rgb(18 11 8 / 0.94) 25%, rgb(18 11 8 / 0.62)),
    url("/images/map/map.jpg") 60% 52% / 118% auto no-repeat #120b08;
  color: var(--on-dark);

  &.guest {
    grid-template-columns: minmax(0, 1.35fr) minmax(15rem, 1fr);
  }
}
.pitch {
  > h1 {
    margin-bottom: 0.75rem;
    color: #f0d29a;
    font-size: clamp(1.9rem, 5vw, 2.9rem);
    text-shadow: 0 2px 10px #000;
  }
  > p {
    max-width: 34rem;
    font-size: 1.2rem;
  }
}
.classes {
  display: flex;
  flex-wrap: wrap;
  justify-content: space-around;
  gap: 1rem;
  padding: 0;
  list-style: none;

  a {
    display: grid;
    justify-items: center;
    gap: 0.35rem;
    font-weight: 700;
    text-decoration: none;
  }
  img {
    border-radius: 50%;
    box-shadow: var(--shadow);
  }
}
@media (max-width: 60rem) {
  .hero.guest {
    grid-template-columns: minmax(0, 1fr);
  }
  .hero {
    background-size: auto 130%;
  }
}
</style>
