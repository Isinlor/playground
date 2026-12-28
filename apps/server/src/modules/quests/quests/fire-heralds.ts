import { defineQuest } from '../dsl.ts'
import { retired } from './defaults.ts'

export const fireHeralds = defineQuest({
  title: 'Wielki pożar: zmiany w Królestwie',
  defaults: retired('updates'),
  start: 'noon',
  nodes: {
    noon: {
      type: 'text',
      text: `W gwarnych uliczkach Meredith i Agarakar przeciskali się niepozorni ludzie. Uważny obserwator zauważyłby jednak, że mieli na sobie królewskie barwy. Każdy z nich spoglądał na czasomierz znajdujący się na głównym placu, ale tutaj podobieństwa się kończyły. Jak tylko wybiło południe, herold w Meredith stanął i zaczął perorować:
– [i]Jak pewnie wiecie, w ostatnich tygodniach w Królestwie Orodlinu miało miejsce kilka niewyjaśnionych wydarzeń. Nie ma powodów do niepokoju, wszyscy zbiegli więźniowie zostali wyłapani lub straceni. Zaraza została powstrzymana dzięki pracy i poświęceniu świątynnych kapłanów i uzdrowicieli. Ponadto Rada Lordów przeprowadziła śledztwo w tej sprawie. Wyniki szerokich badań wskazują, że wymienione wypadki były jedynie zwykłym zbiegiem okoliczności. Dlatego wszystkim obywatelom nakazuje się postępować wstrzemięźliwie i bez paniki. Gwardia Królewska panuje nad całą sytuacją.[/i]`,
      next: 'announcement',
    },
    announcement: {
      type: 'text',
      text: `To rzekłszy, herold wyciągnął kolejny papirus, chrząknął i z wyraźną niepewnością rozpoczął ponownie:
– [i]Ludu Orodlinu! Szykują nam się wielkie zmiany! Zmiany są tak wielkie, że trudno je w ogóle objąć, dlatego też liczba heroldów się zwiększy[/i] – tu mruknął do siebie: „oby nasze uposażenie również się zwiększyło, byśmy strajkować nie musieli” – [i]niedługo też pojawią się inne ogłoszenia.[/i]`,
      next: 'crowd',
    },
    crowd: {
      type: 'text',
      text: `Po wygłoszeniu tej kwestii zszedł i chciał się udać do domu, jednakże tłum powstrzymał go:
– [i]Zaraz, zaraz, a jakie to zmiany szykuje nam władza? Żywego Cię nie puścimy, jeśli nie powiesz nic więcej.[/i]
– [i]Skończyłem na dziś prac…[/i] – słowa te uwięzły w gardle herolda, kiedy zobaczył nieprzyjazny tłum, zawierający między innymi wiewiórki. – [i]Ludzie, nie wygłupiajcie się…[/i] – zaczął, jednak zgniłe warzywa były szybsze i nie dały mu żadnych szans, a na wpół zgniła rzepa, która przykleiła się do jego twarzy, spowodowała zgon…`,
      next: 'postscript',
    },
    postscript: {
      type: 'text',
      text: `Kiedy ustały pośmiertne drgawki, ktoś odważył się podejść i wziął z rąk herolda ogłoszenie. Początkiem było to, co herold ogłosił, jednak druga część niosła niesamowite wiadomości. Rozpoczynało ją dopisane zdanie „odczytać po zachodzie słońca”. Najbardziej postawny mieszczanin zaczął czytać…`,
      next: 'agarakar',
    },
    agarakar: {
      type: 'text',
      text: `Tymczasem w Agarakar herold, widząc, że ma sporo czasu, wszedł na piwo. Czas minął bardzo szybko i zaczęło się ściemniać… W tym momencie na herolda spadło nagłe olśnienie.
– [i]Matko droga, chociaż jej nie znałem, na śmierć zapomniałem![/i] – zaraz jednak zamilkł, by wywiad królewski nie potraktował jego słów zbyt dosłownie. Pobiegł na główny plac i zaczął czytać…
– [i]Ludu Orodlinu! Szykują nam się wielkie zmiany! Zmiany są tak wielkie, że trudno je w ogóle objąć, dlatego też liczba heroldów się zwiększy, niedługo też pojawią się inne ogłoszenia. To „niedługo” oznacza teraz. Tak więc słuchajcie[/i] – słowa te czytał także mieszczanin w Meredith.`,
      next: 'decree',
    },
    decree: {
      type: 'end',
      text: `– [i]Władca Solostran odchodzi na zasłużoną emeryturę, należą mu się podziękowania za sprawiedliwe rządy. Jednakże przyroda nie znosi próżni, tak więc nowymi Władcami zostaną Eyescream i Leszu, którzy będą wspierali na tym stanowisku Storma. Niedługo zostanie ogłoszony także konkurs na jedno z funkcyjnych stanowisk[/i] – tu dodał ciszej: „nie powiem jakie, ale mam nadzieję, że okażę się ładniejszy od Pescyna”. – [i]Poza tym…[/i]
Tutaj przerwał mu głośny gwar tłumu, tak więc po odpracowaniu kilku nadgodzin w karczmie herold udał się do domu…`,
      goto: 'updates',
    },
  },
})
