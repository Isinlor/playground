import { escapeBBCode, formatNumber, plural } from '@orodlin/shared'
import type { Actor } from '../../core/actor.ts'
import type { ActionResult } from '../../core/trpc.ts'
import { haulShare, type OffenceKind, stealFromStall, theftExp } from '../rogue/service.ts'

/** Co złodziej wynosi z kramu i jak o tym opowiada; `loot` w tekstach to gotowy opis łupu. */
export interface Haul<Spec> {
  /**
   * Cenne rzeczy kradnie się po jednej (`one`), z worków znika część zapasu (`share`). Z półki z miksturami
   * też znika część zapasu, ale do złodzieja trafia jedna butelka (`spill`).
   */
  size: 'one' | 'share' | 'spill'
  /** Co zapamięta okradziony, jeśli coś innego niż kradzież z kramu. */
  offence?: OffenceKind
  /** Zmienia skradziony towar, zanim trafi do łotrzyka. */
  disguise?: (spec: Spec) => Spec
  success: (loot: string) => string
  notice: (loot: string) => string
}

export const SNEAK =
  'Ostrożnie, mijając strażników i przechodniów, stajesz obok jednego z wielu kramów na tutejszym rynku. Wyciągasz rękę i chwytasz szybko'

/** Nauka z udanej kradzieży: worek surowców uczy zawsze tyle samo, cenna rzecz tym więcej, im lepszy złodziej. */
const SHARE_LESSON = 0.5
const pieceLesson = (level: number): number => (2 * level) / 25

/** Próba okradzenia jednej oferty; `take` przenosi łup z kramu do łotrzyka. */
export function robStall(
  actor: Actor,
  offer: { ownerId: number; amount: number },
  haul: Omit<Haul<never>, 'disguise'>,
  label: string,
  take: (amount: number) => Promise<void>,
): Promise<ActionResult> {
  const { level, robbery } = actor.row
  const grab = async () => {
    const amount = haul.size === 'one' ? 1 : Math.ceil(offer.amount * haulShare(robbery))
    await take(amount)
    const name = `[b]${escapeBBCode(label)}[/b]`
    const loot =
      haul.size === 'one'
        ? name
        : `${name} (${formatNumber(amount)} ${plural(amount, 'sztuka', 'sztuki', 'sztuk')})`
    return {
      message: haul.success(loot),
      notice: haul.notice(loot),
      exp: theftExp(level),
      robbery: haul.size === 'one' ? pieceLesson(level) : SHARE_LESSON,
    }
  }
  return stealFromStall(actor, offer.ownerId, grab, haul.offence)
}
