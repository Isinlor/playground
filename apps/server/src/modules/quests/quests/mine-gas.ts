import { rng } from '../../../core/rng.ts'
import { defineQuest } from '../dsl.ts'
import { retired } from './defaults.ts'

const foundMithril = () => ({ mithril: rng.int(50, 100) })
const HERMIT = 'Budzi Cię szelest szat Pustelnika…'

export const mineGas = defineQuest({
  title: 'Dziwny zapach w kopalni',
  defaults: retired('mountainMine'),
  start: 'work',
  nodes: {
    work: {
      type: 'text',
      text: `Ta praca jest taka ciężka i wymaga tyle wysiłku, ale przecież z czegoś żyć trzeba. Z tym mocnym postanowieniem spluwasz na dłonie, żeby kilof się w nich nie ślizgał, i bierzesz potężny zamach. Z wyrobiska odpadają kolejne fragmenty skały, gdzieniegdzie widzisz bryłki cennego surowca, celu Twojej pracy.`,
      effects: { location: 'mountains' },
      next: 'smell',
    },
    smell: {
      type: 'choice',
      text: `Nagle do Twych nozdrzy dobiega dziwny zapach. To pewnie te kanapki z jajkiem, które były na śniadanie – myślisz sobie. Zapach jednak się nasila, co budzi Twój niepokój.`,
      options: [
        { label: 'To na pewno smród jakichś potworów! Szykujesz się do walki.', to: 'explosion' },
        { label: 'To na pewno gaz kopalniany! Rzucasz się do ucieczki z kopalni.', to: 'run' },
      ],
    },
    explosion: {
      type: 'end',
      text: `Smród jest coraz silniejszy. {Gotowy|Gotowa} do walki, wypatrujesz najmniejszych śladów niebezpieczeństwa. Mimo największego skupienia nie jesteś jednak w stanie wyczuć żadnych oznak zbliżającego się wroga. Powoli zaczynasz odczuwać zmęczenie. Nagle oślepia Cię błysk. Hałas i walące się na Ciebie bloki skalne to ostatnia rzecz, jaką pamiętasz.`,
      effects: (hero) => ({ hp: -hero.hp }),
      goto: 'mountains',
    },
    run: {
      type: 'text',
      text: `To jest właśnie to, przed czym nieraz ostrzegali Cię w karczmie starzy górnicy. Wiesz, że w każdej chwili może nastąpić wybuch i pogrzebać Cię tu żywcem. Biegniesz najszybciej, jak możesz, w kierunku wyjścia.`,
      next: 'race',
    },
    race: {
      type: 'test',
      passes: (hero) => hero.speed > rng.int(1, 100),
      pass: 'escaped',
      fail: 'caught',
    },
    escaped: {
      type: 'end',
      text: `W ostatnim momencie wybiegasz z kopalni. W chwilę później słyszysz spod ziemi stłumioną eksplozję. Obsuwa się też kawałek urwiska, co ku Twojemu wielkiemu zadowoleniu odsłania sporą bryłkę mithrilu.`,
      effects: () => ({ exp: 50, resources: foundMithril() }),
      goto: 'mountainMine',
    },
    caught: {
      type: 'text',
      text: `Biegniesz jak {szalony|szalona}, w oddali widać już wyjście z szybu. Gdy już myślisz, że Ci się uda, wybuch rzuca Cię na ścianę.`,
      effects: () => ({ hp: -rng.int(1, 200) }),
      next: 'survival',
    },
    survival: { type: 'test', passes: (hero) => hero.hp > 0, pass: 'survived', fail: 'forfeit' },
    survived: {
      type: 'end',
      text: `Mimo odniesionych obrażeń udaje Ci się wydostać z kopalni. Wychodząc, dostrzegasz sporą bryłkę mithrilu, którą odsłonił oberwany nawis skalny.`,
      effects: () => ({ exp: 25, resources: foundMithril() }),
      goto: 'mountainMine',
    },
    forfeit: { type: 'end', text: HERMIT, goto: 'mountains' },
  },
})
