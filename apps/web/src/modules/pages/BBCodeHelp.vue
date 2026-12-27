<script setup lang="ts">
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
  { name: 'Obrazek', code: '[img]/images/icons/minerals/large/coal.png[/img]' },
]
</script>

<template>
  <p>
    Wiadomości, notatki, komentarze, plotki i inne teksty możesz ozdobić znacznikami. Umieść je wokół fragmentu, który
    chcesz wyróżnić; większość z nich wstawią za Ciebie przyciski nad polem tekstowym.
  </p>
  <div class="table-wrap">
    <table class="table" aria-label="Znaczniki BBCode">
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
</template>
