import { defineQuest } from '../dsl.ts'
import { retired } from './defaults.ts'

export const fireDecree = defineQuest({
  title: 'Wielki pożar: obwieszczenie Rady Lordów',
  defaults: retired('updates'),
  start: 'trumpets',
  nodes: {
    trumpets: {
      type: 'text',
      text: `Dobiegają do Ciebie dźwięki trąbek. Z zamku wyszedł oddział Gwardii Królewskiej na czele z jednym z heroldów. Ów osobnik, trzymając w ręku papirus, wszedł na mównicę i zaczął czytać obwieszczenie…`,
      next: 'reward',
    },
    reward: {
      type: 'text',
      text: `– [i]…W ostatnich dniach w Królestwie Orodlinu stało się wiele karygodnych rzeczy. Jedną z nich było spalenie więzienia. Czyn ten był niewątpliwie zamachem nie tylko na obywateli, ale także na samą instytucję Królestwa. Dlatego też wyznacza się nagrodę dla każdego, kto zna jakiekolwiek informacje na temat napastników. Liczyć się może każdy szczegół.
Jednocześnie zawiadamia się, że więzienie oraz inne budynki odzyskały swoją funkcjonalność. Wszelkie łamanie prawa będzie odtąd karane ze zdwojoną siłą. Trzeba wreszcie zaprowadzić porządek w ogarniętym chaosem Królestwie.
Podpisano: Rada Lordów.[/i]`,
      next: 'castle',
    },
    castle: {
      type: 'end',
      text: 'Po czym, nie czekając na reakcję tłumu, herold ruszył w kierunku zamku.',
      goto: 'updates',
    },
  },
})
