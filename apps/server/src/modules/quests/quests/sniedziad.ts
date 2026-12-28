import { RESOURCES } from '@orodlin/shared'
import { rng } from '../../../core/rng.ts'
import { defineQuest } from '../dsl.ts'

const MOST_PER_LEVEL = 100

/** Orodliński odpowiednik Świętego Mikołaja: prezent dla tych, którzy szóstego Ciemńca do niego odpiszą. */
export const sniedziad = defineQuest({
  title: 'Śniedziad',
  defaults: { enabled: true, place: 'anywhere', chance: 5, day: '12-06' },
  start: 'legend',
  nodes: {
    legend: {
      type: 'text',
      text: `Noc z piątego na szóstego Ciemńca od dawna uważana jest za magiczną. Jest to bowiem noc, podczas której tajemnicza istota przemierza całą krainę po to tylko, by wręczyć jej mieszkańcom… prezenty.

Istota ta jest tajemnicza. Wielu opisuje, albo raczej wyobraża ją sobie, jako krępego, brodatego mężczyznę, u którego zafascynowani ludzie doszukują się pokrewieństwa z krasnoludami. Inni zaś twierdzą, że jest to w istocie krasnoludzki mag, który dawno temu opuścił Orodlin, udając się daleko na północ. Po czasie miał wrócić z wiecznie skutych lodem krain już jako ich część: jego broda i wąsy splecione są ponoć z płatków śniegu, a skóra jest blada, wręcz niebieskawa, jakby w jego żyłach płynął lód. Zwany jest przeto Śniedziadem, co wzięło się od jego niegdysiejszego miana: Śniegowego Dziadka.

Mówi się, że jego magia, czerpiąca swą moc z zimna i lodu, jest tak potężna, że krasnolud ten potrafi zamrozić czas. To właśnie w ten sposób Śniedziad jest w stanie okrążyć krainę w jedną noc, zostawiając upominki każdemu jej mieszkańcowi. Nie wiadomo jednak, dlaczego to robi…`,
      next: 'parcel',
    },
    parcel: {
      type: 'text',
      text: `Gdy poranne słońce obmyło Twą twarz i zbudziło Cię ze snu, {spostrzegłeś|spostrzegłaś} porzuconą pod kominkiem paczkę. Była owinięta cienką jelenią skórką i obwiązana ozdobnym sznurem, zawiązanym w misterną wstęgę. Do paczki przyczepiono list, który głosił:

[i]Ho! Ho! Ho! {imię}! Zima w tym roku znów Wam dopisała! Jakby tak było cały rok, to i bym się tu do Was sprowadził. Ho, ho!
No, ale do rzeczy…[/i]`,
      next: 'letter',
    },
    letter: {
      type: 'text',
      text: `Wiedząc już, kto jest autorem tego listu, {poczułeś|poczułaś} narastającą ekscytację. Śniedziad nie zjawia się bowiem często, ale zawsze sprawia miłe niespodzianki. {Czytałeś|Czytałaś} dalej:

[i]…Nie robię tego regularnie, ale w tym roku postanowiłem rozesłać Wam skromne upominki. Mam nadzieję, że zrobicie z nich użytek. Ho! Ho!…[/i]`,
      next: 'question',
    },
    question: {
      type: 'choice',
      text: `No tak, legenda kolejny raz okazała się prawdą. Dotychczas Śniedziada znano w okolicy jedynie z opowiadań starszych mieszkańców i mało kto wierzył, że tak intrygująca istota rzeczywiście stąpa po krainie. {Czytałeś|Czytałaś} dalej:

[i]…Ale nim będzie po wszystkim, pozwól zapytać o jedną malutką sprawę. Czy {byłeś|byłaś} tego roku {grzeczny|grzeczna}? Odpowiedz zgodnie ze swoim sumieniem! Ho! Ho![/i]`,
      options: [
        {
          label: 'Czując magię tego dnia, mówisz sobie głośno: „Tak!”, po czym otwierasz prezent.',
          to: 'gift',
        },
        {
          label:
            'Drapiesz się po głowie ze zdziwieniem: po co gadać do kartki, skoro dowód, że coś dostajesz, leży na podłodze? Bez słowa odkładasz pismo i zabierasz się za pakunek.',
          to: 'empty',
        },
        {
          label:
            '„Nie!” – rzucasz z przekorą, po czym gnieciesz kartkę i, wyrzuciwszy ją przez ramię, odplątujesz wstążkę upominku.',
          to: 'coal',
        },
      ],
    },
    gift: {
      type: 'end',
      text: `Odwinąwszy wreszcie ze skór delikatne drewniane pudełko, {uniosłeś|uniosłaś} jego lekkie wieko. W środku {znalazłeś|znalazłaś} kolejną karteczkę: [i]Wyjdź na zewnątrz chaty, pod oknem zobaczysz pakunek okryty płachtą. Mam nadzieję, że się przyda! Ho, ho!…[/i]

{Wyszedłeś|Wyszłaś} na zewnątrz i rzeczywiście coś leżało na ziemi. Szybkim ruchem ręki {zrzuciłeś|zrzuciłaś} płachtę i oczom Twym ukazał się pakunek…`,
      effects: (hero) => ({ resources: { [rng.pick(RESOURCES)]: rng.int(1, hero.level * MOST_PER_LEVEL) } }),
      goto: 'updates',
    },
    empty: {
      type: 'end',
      text: `Gdy w milczeniu {odpakowałeś|odpakowałaś} prezent, {zdziwiłeś|zdziwiłaś} się jeszcze bardziej niż pytaniem z kartki, bo paczka nie zawierała absolutnie nic.`,
      goto: 'updates',
    },
    coal: {
      type: 'end',
      text: `Twoje oczy rozwarły się szerzej, a zęby zgrzytnęły ze złości. W paczce {znalazłeś|znalazłaś} tylko brudną bryłkę węgla! Cóż… W przyszłym roku chyba lepiej być {grzecznym|grzeczną}…`,
      effects: { resources: { coal: 1 } },
      goto: 'updates',
    },
  },
})
