import { defineQuest, type EndNode } from '../dsl.ts'
import { retired } from './defaults.ts'

const walkOn: EndNode = {
  type: 'end',
  text: `Człowiek usuwa się i chwilę później podchodzi do kogoś innego. Ty natomiast błądzisz jeszcze trochę po dzielnicy portowej, aby wreszcie przebudzić się z marazmu i ruszyć do codziennych obowiązków…`,
  goto: 'updates',
}

export const missingShipsBeggar = defineQuest({
  title: 'Zaginione statki: żebrak z „Lewiatana”',
  defaults: retired('city'),
  // Rzecz dzieje się w porcie, a ten ma tylko Meredith.
  when: (player) => player.location === 'altara',
  start: 'port',
  nodes: {
    port: {
      type: 'text',
      text: `Przechadzając się bez celu uliczkami Meredith, {trafiłeś|trafiłaś} w końcu do dzielnicy portowej. Bezmyślnie {wchodziłeś|wchodziłaś} w kolejne uliczki, {prowadzony|prowadzona} przez tłum elfów, krasnoludów, ludzi, gnomów…`,
      next: 'beggar',
    },
    beggar: {
      type: 'choice',
      text: `Wtem przebudził Cię zachrypnięty głos w miarę młodego, ale mocno poturbowanego marynarza. – [i]{Dobry panie|Dobra pani}! Rzuć trochę grosza na leczenie.[/i]`,
      options: [
        { label: 'Odpowiadasz: „Zejdź mi z drogi, żebraku!”', to: 'refused' },
        { label: 'Wręczasz mu 1 sztukę złota.', to: 'purse' },
      ],
    },
    refused: walkOn,
    purse: { type: 'test', passes: (hero) => hero.gold >= 1, pass: 'coin', fail: 'penniless' },
    penniless: {
      type: 'end',
      text: `Niestety, nie masz grosza przy sobie. Zniechęca to marynarza, który już szuka innego ofiarodawcy…`,
      goto: 'updates',
    },
    coin: {
      type: 'choice',
      text: `{Rzuciłeś|Rzuciłaś} marynarzowi monetę. – [i]Dzięki Ci za Twą hojność, {nieznajomy|nieznajoma}! Jeśli nie masz nic przeciwko, opowiem Ci pewną historię.[/i]`,
      effects: { gold: -1 },
      options: [
        { label: '„Zamieniam się w słuch.”', to: 'leviathan' },
        { label: '„Nie mam na to czasu. Bywaj.”', to: 'refused' },
      ],
    },
    leviathan: {
      type: 'text',
      text: `– [i]Ekhm. Kiedy mi się to przydarzyło, byłem marynarzem na „Lewiatanie”. Nie wiem, czy wiesz, ale ów statek, prawdziwa duma królewskiej floty, został zaatakowany! A było to tak…[/i]`,
      next: 'armand',
    },
    armand: {
      type: 'text',
      text: `Armand de Vigorr, przyboczny mag kapitana „Cycatej Syreny”, właśnie się obudził. I nie był z tego faktu zadowolony. Bo któż by był szczęśliwy, gdyby czuł się jak pogryziony i wypluty przez krakena? Człowiek zaklął parszywie i przetarł oczy. A właściwie przetarłby, gdyby miał jak, był bowiem związany. Nierad z tego faktu, czarodziej zaklął raz jeszcze. Leżał w jakimś murowanym pomieszczeniu. Na lądzie? To jednak było nieważne przy najnowszym odkryciu maga, którym był brak prawej nogi. Tym razem nawet nie miał już siły kląć. Zamknął oczy i zasnął ponownie. Był wykończony. Obudziły go dźwięki rozmowy.
– [i]…sześć? A gdzie, do jasnej cholery, jest ostatni okręt?[/i]
– [i]Przykro mi.[/i]
– [i]TOBIE jest przykro? Dopiero teraz? Jeszcze wczoraj wolałeś beztrosko zatopić ten pieprzony okręt. Chyba wydałem dokładne rozkazy. Takim problemem jest dla Ciebie PRZEJĘCIE statku?[/i]
– [i]Eeeeee…[/i]
– [i]Masz ostatnią szansę, Jack. Słyszysz? Ostatnią. Albo zdobędziesz „Lewiatana”, albo będziesz mógł sobie zmienić pseudonim na Bezrękiego Jacka.[/i]
– [i]Ale… Panie. „Lewiatan” to okręt wojenny. Prawdziwa duma orodlińskiej floty.[/i]
– [i]Tym bardziej powinno Ci zależeć, żeby dostarczyć go tutaj całego. A teraz spadaj, zanim naprawdę stracę cierpliwość. I nie wracaj bez tego statku.[/i]
Czarodziej usłyszał zbliżające się kroki Jacka. Wkrótce w drzwiach stanął ów pirat.
– [i]Ekhm[/i] – splunął – [i]czarodzieju. Skoroś się już obudził, chcę Ci zakomunikować, że jesteś w naprawdę nieciekawej sytuacji. Niedługo możesz być trupem, chociaż bardziej przydałbyś nam się żywy. Mam drobną propozycję…[/i]`,
      next: 'boarding',
    },
    boarding: {
      type: 'text',
      text: `Tydzień później do „Lewiatana” zbliżył się nieznany okręt. Nim ktokolwiek się zorientował, już cała piracka załoga znajdowała się przy zdezorientowanych Orodlińczykach. Nowa technika abordażu, jaką była teleportacja, okazała się całkowitym sukcesem. Mimo to walka była zacięta. Krew popłynęła po pokładzie. Ciała napastników i obrońców wyrzucone później za burtę były z pewnością smakowitym kąskiem dla morskich potworów. Ci marynarze królewscy, którym udało się uniknąć śmierci i niewoli, a było ich niewielu, opowiadali o jednonogim magu i jego śmiercionośnych zaklęciach, a także o dziwnym huku, który towarzyszył walce.`,
      next: 'doubts',
    },
    doubts: {
      type: 'end',
      text: `– [i]…i w ten właśnie sposób, za pomocą tratwy ratunkowej, udało mi się dopłynąć na brzeg.[/i]
Chwilę jeszcze {stałeś|stałaś}, zastanawiając się, skąd osobliwy żebrak, dawniej żeglarz na „Lewiatanie”, wie aż tyle o całej sytuacji, zwłaszcza o wydarzeniach ją poprzedzających, oraz ile prawdy jest w jego bajaniu. {Zatopiony|Zatopiona} w myślach, {powróciłeś|powróciłaś} do swoich obowiązków.`,
      goto: 'gossip',
    },
  },
})
