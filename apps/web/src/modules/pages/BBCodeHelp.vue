<script setup lang="ts">
import { EMOTICONS, emoticonPath } from '@orodlin/shared'
import { RichText } from '@/ui'

const TAGS = [
  { name: 'Pogrubienie', code: '[b]miecz[/b]' },
  { name: 'Kursywa', code: '[i]miecz[/i]' },
  { name: 'Podkreślenie', code: '[u]miecz[/u]' },
  { name: 'Przekreślenie', code: '[s]miecz[/s]' },
  { name: 'Wyśrodkowanie', code: '[center]miecz[/center]' },
  { name: 'Cytat', code: '[quote]Miecz ma dwa ostrza.[/quote]' },
  { name: 'Kolor, po nazwie albo numerze', code: '[color=red]miecz[/color] [color=#2c5b8f]tarcza[/color]' },
  { name: 'Wielkość liter od 1 do 7', code: '[size=5]miecz[/size]' },
  { name: 'Odnośnik', code: '[url=/pomoc]Pomoc[/url]' },
  { name: 'Linia', code: '[hr]' },
  { name: 'Gest postaci', code: '*wyciąga miecz*' },
  { name: 'Obrazek', code: '[img]/images/icons/minerals/large/coal.png[/img]' },
]
</script>

<template>
  <p>
    Wiadomości, notatki, komentarze, plotki i inne teksty możesz ozdobić znacznikami. Umieść je wokół fragmentu, który
    chcesz wyróżnić; większość z nich wstawią za Ciebie przyciski nad polem tekstowym.
  </p>
  <div class="table-wrap">
    <table class="table tags" aria-label="Znaczniki BBCode">
      <thead>
        <tr><th scope="col">Działanie</th><th scope="col">Zapis</th><th scope="col">Efekt</th></tr>
      </thead>
      <tbody>
        <tr v-for="tag in TAGS" :key="tag.name">
          <td>{{ tag.name }}</td>
          <td><code>{{ tag.code }}</code></td>
          <td><RichText :source="tag.code" /></td>
        </tr>
      </tbody>
    </table>
  </div>
  <p>Adresy zaczynające się od https:// albo www. same stają się odnośnikami, a emotikony obrazkami:</p>
  <ul class="emoticons" aria-label="Emotikony">
    <li v-for="emoticon in EMOTICONS" :key="emoticon.image">
      <img :src="emoticonPath(emoticon)" :alt="emoticon.title" :title="emoticon.title" />
      <code v-for="code in emoticon.codes" :key="code">{{ code }}</code>
    </li>
  </ul>
</template>

<style scoped>
.tags {
  table-layout: fixed;
}
.tags code {
  overflow-wrap: anywhere;
}
.emoticons {
  display: grid;
  grid-template-columns: repeat(auto-fill, minmax(11rem, 1fr));
  gap: 0.35rem 1rem;
  padding: 0;
  list-style: none;
}
.emoticons li {
  display: flex;
  flex-wrap: wrap;
  align-items: center;
  gap: 0.5rem;
}
</style>
