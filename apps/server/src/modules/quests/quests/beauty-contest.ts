import { defineQuest } from '../dsl.ts'
import { retired } from './defaults.ts'

export const beautyContest = defineQuest({
  title: 'Natrętna ulotka',
  defaults: retired('city'),
  start: 'leaflets',
  nodes: {
    leaflets: {
      type: 'text',
      text: `Kroczysz spokojnie ulicami miasta. Nagle tępy i niezwykle silny ból… a nie, to nie ta bajka. Chociaż w sumie nie wiadomo, co gorsze. Na Uniwersytecie Ardulithiańskim (jak niektórzy starzy mieszkańcy wciąż nazywają Wieżę Magów) najwyraźniej skończyła się sesja. Tłumy głodnych studentów wyległy na ulice i wciskają ludziom ulotki szkół językowych. Racja, przecież rozpoczynają się zapisy na kolejny semestr… „[i]Gobliński w 3 tygodnie![/i]”, „[i]Hobbitowanie metodą Kapcana![/i]”, „[i]Sssnami bęciesss ssyczał jak rassowy ja-ściur![/i]”. Ech. Na szczęście umiesz sprawnie omijać wszelkich ulotkowciskaczy.

A przynajmniej tak Ci się wydawało. W zeszłym roku wystarczyło krzyczeć „Nie mam rąk!”. Najwyraźniej w tym roku któryś uczniak wymyślił czar, dzięki któremu ulotka śledzi ofiarę i przykleja się do twarzy, póki nie zostanie przeczytana do końca…`,
      next: 'contest',
    },
    contest: {
      type: 'choice',
      text: `Nie ma wyjścia, trzeba ją przeczytać. Wygląda na trochę starą, ale wciąż aktualną.
[quote][b]Ludu Orodlinu![/b]
[b]Konkurs na Miss i Mistera[/b]

Uwaga, uwaga! Chcemy wszystkich poinformować, że rozpoczyna się konkurs na Miss i Mistera Orodlinu. Zgłoszenia przyjmuje Sala audiencyjna. Jednocześnie gorąco pragniemy zachęcić Was do wzięcia w nim udziału: nagrody będą atrakcyjne, a i zabawa przednia (taką przynajmniej mamy nadzieję).[/quote]
No i co teraz? Ogłoszenie wygląda na zaaprobowane przez władze, mętnie sobie przypominasz, że nawet w oficjalnym biuletynie wisiało takie samo.`,
      options: [
        {
          label: 'Odrzucasz ulotkę precz i kierujesz się do karczmy ponarzekać na dzisiejszą młodzież.',
          to: 'grumble',
        },
        { label: 'Uważasz się za mężczyznę – idziesz ze zgłoszeniem do Sabriel.', to: 'mister' },
        { label: 'Uważasz się za kobietę – idziesz ze zgłoszeniem do Oxo.', to: 'miss' },
      ],
    },
    grumble: {
      type: 'end',
      text: 'Doprawdy, ci wciskacze ulotek są coraz bardziej nachalni! Mniesz ją w ręce i odrzucasz precz.',
      goto: 'tavern',
    },
    mister: {
      type: 'end',
      text: 'Sabriel! Och, Sabriel! Widzisz tę klatę? Ten triceps? Kto jest najprzystojniejszy w całej krainie?',
      goto: 'staff',
    },
    miss: {
      type: 'end',
      text: `Witaj, kochana Oksio! – szczebioczesz. [color=gray]*cmok-cmok powietrze obok uszu przyjaciółki, lekko zdezorientowanej Twą wylewnością*[/color]`,
      goto: 'staff',
    },
  },
})
