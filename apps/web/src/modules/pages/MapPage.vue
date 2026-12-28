<script setup lang="ts">
import { RouterLink } from 'vue-router'
import { GamePage } from '@/ui'

/** Obszary na mapie 545×550; `to` prowadzi tam, skąd wyrusza się w tę stronę. */
const PLACES = [
  { name: 'Meredith', to: '/stajnia', shape: '68,327 114,291 154,282 191,289 215,331 157,339 83,334' },
  {
    name: 'Las Krętych Ścieżek',
    to: '/stajnia',
    shape:
      '6,398 7,370 45,364 70,348 75,335 112,338 107,369 90,395 77,410 69,434 59,462 48,501 5,525 6,484 5,440 6,402',
  },
  {
    name: 'Agarakar',
    to: '/stajnia',
    shape: '439,439 453,410 482,414 528,429 534,447 518,456 469,456 449,457 443,446',
  },
  { name: 'Góra Heimeroth', to: null, shape: '457,397 472,383 495,387 537,389 538,406 514,410 474,405' },
  { name: 'Grzbiet Bogów', to: null, shape: '438,481 456,465 486,469 527,473 525,491 476,493 447,487' },
  {
    name: 'Góry Migotliwe',
    to: '/stajnia',
    shape:
      '384,478 404,423 409,402 405,383 438,355 458,371 489,376 501,385 467,380 453,400 467,406 499,410 538,413 535,428 484,413 453,407 436,439 447,460 535,457 540,472 454,463 434,482 472,496 533,492 538,492 527,491 529,475 538,474 541,511 538,543 522,531 515,515 473,513 425,509 390,492',
  },
]
</script>

<template>
  <GamePage title="Mapa">
    <p>
      Królestwo Orodlinu składa się z czterech głównych lokacji. Dwie to miasta: stolica Meredith, kosmopolityczny port,
      oraz Agarakar, duża przemysłowa metropolia, w większości położona w podziemiach wielkiej pieczary. Na zachodzie
      Królestwa ciągną się ogromne, nie do końca zbadane połacie gęstej puszczy, nazywanej Lasem Krętych Ścieżek.
      Wschodni kraniec zajmują wysokie, strzeliste Góry Migotliwe, a w nich między innymi pasma Grzbietu Bogów i Gór
      Heimeroth.
    </p>
    <p>
      Wiele terenów należących do Królestwa pozostało niezbadanych. Ich pustkowia są inspiracją dla podróżników i
      awanturników, kusząc perspektywą zdobycia sławy i bogactw. Kto wie, może za jakiś czas mieszkańców Orodlinu
      zelektryzuje wiadomość o odkryciu kolejnej lokacji.
    </p>
    <p>
      Wskaż krainę, aby poznać jej nazwę. Kliknięcie prowadzi do stajni, z których wyrusza się w podróż.
      <a href="/images/map/map.jpg" target="_blank">Pokaż dużą mapę</a>
    </p>
    <svg class="map" viewBox="0 0 545 550" role="group" aria-label="Mapa Królestwa Orodlin">
      <image href="/images/map/map_small.jpg" width="545" height="550" />
      <template v-for="place in PLACES" :key="place.name">
        <RouterLink v-if="place.to" v-slot="{ href, navigate }" :to="place.to" custom>
          <a :href="href" :aria-label="place.name" @click="navigate">
            <polygon :points="place.shape"><title>{{ place.name }}</title></polygon>
          </a>
        </RouterLink>
        <polygon v-else :points="place.shape"><title>{{ place.name }}</title></polygon>
      </template>
    </svg>
  </GamePage>
</template>

<style scoped>
.map {
  display: block;
  width: 100%;
  max-width: 44rem;
  margin: 0 auto;
  border: 1px solid var(--line);

  polygon {
    fill: transparent;

    &:hover {
      fill: rgb(124 47 23 / 0.35);
    }
  }
  a:focus-visible polygon {
    fill: rgb(124 47 23 / 0.35);
  }
}
</style>
