import { defineQuest } from '../dsl.ts'
import { IN_SEWERS } from './defaults.ts'

export const sewerCorridor = defineQuest({
  title: 'Ciemny korytarz',
  defaults: IN_SEWERS,
  start: 'corridor',
  nodes: {
    corridor: {
      type: 'text',
      text: `Podążasz ostrożnie ciemnym, wąskim korytarzem. Co chwila opadają na Ciebie strzępy pajęczyn, które strzepujesz z siebie z wielkim obrzydzeniem. Twoje kroki dźwięczą głucho, niepokojąc zmysły.

– [i]Jeśli ja to słyszę, to pewnie słyszy także każde inne stworzenie w okolicy[/i] – wzdrygasz się na samą myśl o spotkaniu z potworem. Wiesz jednak, że musisz iść dalej. Trzymasz broń w pogotowiu na wypadek zasadzki i ruszasz powoli w mrok korytarza. Twoja pochodnia rozświetla pobliskie ściany, na których gdzieniegdzie widać kawałki misternie zdobionego tynku. Masz wrażenie, że korytarz ciągnie się kilometrami…`,
      next: 'nothing',
    },
    nothing: {
      type: 'end',
      text: 'Po kilku godzinach błądzenia nie napotykasz niczego interesującego.',
      goto: 'sewers',
    },
  },
})
