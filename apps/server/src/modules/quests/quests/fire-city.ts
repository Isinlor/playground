import { defineQuest } from '../dsl.ts'
import { retired } from './defaults.ts'

export const fireCity = defineQuest({
  title: 'Wielki pożar: noc w ogniu',
  defaults: retired('updates'),
  start: 'smoke',
  nodes: {
    smoke: {
      type: 'text',
      text: `Budzi Cię dziwny, ostry zapach. Przecierasz oczy, starając się wyostrzyć wzrok, jednak okazuje się, że to nie Twoje oczy są problemem… Otacza Cię gęsty, duszący dym. Krztusząc się, wypadasz na ulicę…`,
      next: 'chaos',
    },
    chaos: {
      type: 'text',
      image: { src: '/images/quests/fabular_events/burning_city.jpg', alt: 'Miasto w ogniu' },
      text: `Nie możesz uwierzyć w to, co się dzieje. Na głównym rynku miasta panuje chaos, zewsząd słychać jęki i wrzaski spanikowanego tłumu. W oddali widać płonące budynki, jednak dym nie pozwala ich rozpoznać. Tuż obok Ciebie przebiega oddział Gwardii Królewskiej, zapewne po to, aby opanować sytuację…`,
      next: 'preacher',
    },
    preacher: {
      type: 'end',
      text: `Nagle porywa Cię tłum kilkunastu obdartych i zakurzonych mieszkańców.
– [i]To koniec świata. Kara boska za to, że nie czcimy już bogów jak dawniej[/i] – wrzeszczy jeden z nich, wyglądający na kaznodzieję. – [i]Tak pisano w przepowiedniach Lucjanny. Nadejdzie czas zagłady dla wszystkich niewiernych[/i] – drze się wniebogłosy…
Udaje Ci się wyrwać i przecisnąć na skraj jednej z ulic. {Poturbowany|Poturbowana}, starasz się zrozumieć, co się stało.
– [i]Czy to naprawdę nadchodzi koniec świata?[/i] – szepczesz do siebie…`,
      goto: 'updates',
    },
  },
})
