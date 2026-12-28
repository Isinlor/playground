import { escapeBBCode, type Gender, type ItemType } from '@orodlin/shared'

interface Worn {
  type: ItemType
  name: string
}
const TEXTS = {
  male: {
    armor: 'był ubrany w ',
    noArmor: 'nie miał ubrania, o którym warto wspominać',
    weapon: '. W ręce dzierżył ',
    noWeapon: '. Nie posiadał przy sobie broni lub nie była widoczna',
    offhand: ', natomiast w drugiej ręce ',
    helmet: '. Na głowie dumnie nosił ',
    noHelmet: '. Nie miał żadnego nakrycia głowy',
    legs: '. Na nogach miał ',
    noLegs: '. Co ciekawe, chodził na bosaka lub przynajmniej nie można było dostrzec obuwia',
    rings: '. Nim tłum go zasłonił, udało ci się zauważyć, że na palcu widniał ',
  },
  female: {
    armor: 'była ubrana w ',
    noArmor: 'nie miała ubrania, o którym warto wspominać',
    weapon: '. W ręce trzymała ',
    noWeapon: '. Nie posiadała przy sobie broni lub nie była widoczna',
    offhand: ', natomiast w drugiej dłoni ',
    helmet: '. Na głowie nosiła ',
    noHelmet: '. Nie miała żadnego nakrycia głowy, prezentując swoją fryzurę',
    legs: '. Na nogach miała ',
    noLegs: '. Co ciekawe, chodziła na bosaka lub przynajmniej nie można było dostrzec obuwia',
    rings: '. Nim tłum ją zasłonił, udało ci się zauważyć, że na palcu widniał ',
  },
} as const satisfies Record<Gender, object>
const EMPTY_HAND = ', druga dłoń była wolna'

const highlight = (name: string) => `[b][i]${escapeBBCode(name)}[/i][/b]`

/** Opis tego, co postać ma na sobie, jako BBCode. Wstęp zależy od płci patrzącego. */
export function describeOutfit(
  viewed: { name: string; gender: Gender | null },
  viewer: { gender: Gender | null },
  equipped: readonly Worn[],
): string {
  const text = TEXTS[viewed.gender ?? 'male']
  const worn = (...types: ItemType[]) => equipped.filter((item) => types.includes(item.type))
  const part = (types: ItemType[], some: string, none: string) => {
    const [item] = worn(...types)
    return item ? some + highlight(item.name) : none
  }
  const [weapon] = worn('weapon', 'bow', 'staff')
  const rings = worn('ring').map((ring) => highlight(ring.name))
  return [
    `Kiedy ostatni raz ${viewer.gender === 'female' ? 'widziałaś' : 'widziałeś'} ${highlight(viewed.name)}, `,
    part(['armor', 'cape'], text.armor, text.noArmor),
    part(['weapon', 'bow', 'staff'], text.weapon, text.noWeapon),
    part(['shield', 'arrows'], text.offhand, weapon ? EMPTY_HAND : ''),
    part(['helmet'], text.helmet, text.noHelmet),
    part(['legs'], text.legs, text.noLegs),
    rings.length ? text.rings + rings.join(' oraz ') : '',
    '.',
  ].join('')
}
