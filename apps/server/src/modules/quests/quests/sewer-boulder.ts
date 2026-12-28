import { defineQuest } from '../dsl.ts'
import { IN_SEWERS } from './defaults.ts'

export const sewerBoulder = defineQuest({
  title: 'Spadający głaz',
  defaults: IN_SEWERS,
  start: 'junk',
  nodes: {
    junk: {
      type: 'text',
      text: `Idziesz żwawo do przodu, nie zastanawiając się, co przyniesie ta mroczna droga. Wiesz jedno: masz już dość nudnego przesiadywania w karczmie. [i]Teraz nastał czas wielkiej przygody[/i] – mruczysz do siebie. Trzymając pewnie płonącą pochodnię, ruszasz w głąb ciemnego korytarza. Cały czas musisz uważać pod nogi, bo podłoga jest zagracona wszelkiego rodzaju zniszczonym sprzętem. Co chwila walają się połamane meble, kawałki ubrań, zardzewiała broń, no i szkielety…`,
      next: 'skeletons',
    },
    skeletons: {
      type: 'text',
      text: `– [i]Szkielety…[/i] – Twoja odwaga została zdecydowanie nadwerężona. – [i]To pewnie jacyś włóczędzy, wygnani przez Namiestników[/i] – dodajesz sobie animuszu. Nie chcąc stać w pobliżu tego makabrycznego widoku, kontynuujesz swoją podróż. Tak właściwie to nie wiesz, co chcesz spotkać, ale chyba właśnie to jest najbardziej ekscytujące…`,
      next: 'trap',
    },
    trap: {
      type: 'end',
      text: `Po kilku minutach nieostrożnego posuwania się naprzód dostrzegasz, że na końcu korytarza znajduje się sporych rozmiarów komnata. {Zachęcony|Zachęcona} perspektywą znalezienia skarbu, przyspieszasz. Niestety, przez swoją nieostrożność uruchamiasz jedną z pułapek! Sufit ponad Tobą nagle się rozwiera i spada na Ciebie ogromny kamienny głaz. Tracisz przytomność…`,
      effects: (hero) => ({ hp: -hero.hp }),
      goto: 'hospital',
    },
  },
})
