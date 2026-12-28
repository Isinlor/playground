import { defineQuest } from '../dsl.ts'
import { retired } from './defaults.ts'

/** Zachęta do zapraszania nowych graczy. */
export const royalEnvoy = defineQuest({
  title: 'Królewski wysłannik',
  defaults: retired('anywhere'),
  start: 'voice',
  nodes: {
    voice: {
      type: 'text',
      text: `{Stałeś|Stałaś} spokojnie i {chłonąłeś|chłonęłaś} piękno otaczającego Cię świata, gdy Twych uszu dobiegł głos królewskiego wysłannika.`,
      next: 'call',
    },
    call: {
      type: 'end',
      text: `– [i]Ludzie! Nasi wysłannicy z dalekich krain donoszą, że wrogie królestwa rosną w siłę i za nic mają biednych ludzi, którzy staną im na drodze z własnej lub losu okrutnego woli. Nie możemy pozwolić, aby Orodlińczykom coś w przyszłości zagroziło. Musi być nas więcej! Do roboty…[/i]`,
      goto: 'changes',
    },
  },
})
