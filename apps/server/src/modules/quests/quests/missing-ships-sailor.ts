import { defineQuest } from '../dsl.ts'
import { retired } from './defaults.ts'

export const missingShipsSailor = defineQuest({
  title: 'Zaginione statki: opowieść marynarza',
  defaults: retired('city'),
  start: 'whispers',
  nodes: {
    whispers: {
      type: 'text',
      text: `Gdy tylko {wszedłeś|weszłaś} na ulicę, dopadły Cię szepty z wielu stron. Miejskie zakamarki wypełniały ciche rozmowy, które toczyły się w zaufanych grupkach. Najwidoczniej Królestwo Orodlinu obiegła jakaś sensacja, którą miejscowi plotkarze rozpowiadają, komu tylko popadnie, rozkoszując się tą chwilą.`,
      next: 'street',
    },
    street: {
      type: 'choice',
      text: 'Zastanawiasz się, co zrobić.',
      options: [
        { label: 'Nie zwracasz uwagi na ulicznych plotkarzy. Idziesz swoją drogą.', to: 'crowd' },
        { label: 'Z ciekawością przystajesz obok gestykulującego marynarza…', to: 'celestynka' },
      ],
    },
    crowd: {
      type: 'end',
      text: 'Jak gdyby nigdy nic, wtapiasz się w miejski gwar i ścisk.',
      goto: 'city',
    },
    celestynka: {
      type: 'text',
      text: `– [i]Nie chcę nic mówić, ale to już siódmy statek… Tam się coś dziwnego dzieje. Patrzyli na mnie jak na wariata, gdy im opowiadałem, co się stało na „Celestynce”. Tak, a ja jako jedyny wróciłem. Nikt mi nie wierzy, ale klnę się na wszystkich bogów, że to prawda! Posłuchaj, jak było![/i]

[i]Płynęliśmy przez Cieśninę Njordvalską, gdy nagle zebrała się straszna mgła, ale nie taka zwyczajna, ta była lodowato zimna i sucha przy tym… Widoczność była taka, że jakem wystawił rękę przed siebie, tom własnej dłoni nie widział. Szron momentalnie pokrywał wszystko: żagle, liny, cały pokład. Wszyscyśmy mieli oszronione brwi, wąsy, ubrania. Woda była spokojna, więc kapitan kazał rzucić kotwicę. Njordvald jest najeżony skałami, przeprawa przez te wody po omacku to samobójstwo. I wtedy rozległo się to wycie, niskie, dudniące, niosło się po wodzie. Zaczęło kręcić mi się w głowie. Pamiętam jeszcze potworny huk, a potem kolejne. Coś zaczęło walić w pokład, jakieś pociski, kawałki drewna po prostu odpryskiwały, poczułem, że jakiś ciepły płyn obryzguje mi twarz. Ktoś wrzeszczał. Ostatnią rzeczą, jaką pamiętam, był zapach saletry, który niósł się po pokładzie. Potem jakiś wybuch rzucił mnie za burtę. Ocknąłem się na małej, skalistej wysepce, cały unurzany we krwi, sztywny z zimna. Jakoś udało mi się dotrzeć do lądu z pomocą belki, która przepływała obok. Niech mnie demony, to była belka z „Celestynki”![/i]

[i]A teraz kolejne statki nie docierają do portu. Sprawdzałem w Kancelarii Portu, wszystkie miały płynąć przez Njordvald. „Ruda Smoczyca”, „Figlarna”, „Chyża”, „Mewa”, „Cycata Syrena”, a teraz „Zielona Wróżka”. „Wróżka” miała wpłynąć dwa tygodnie temu, a dowodził nią Snorri Vyyrdsen, który może i był jednonogim, jednookim krasnoludem, ale znał się na swoim fachu jak mało kto, a trasę północną pokonał dziesiątki razy. Powiem Ci więcej: od dwóch miesięcy żaden statek stamtąd nie wrócił…[/i]`,
      next: 'moreNews',
    },
    moreNews: {
      type: 'end',
      text: `Po takiej opowieści postanawiasz pokręcić się jeszcze po okolicy. Być może dowiesz się kolejnych ciekawych informacji…`,
      goto: 'gossip',
    },
  },
})
