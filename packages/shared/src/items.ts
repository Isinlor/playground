import type { ItemType, PoisonKind } from './enums.ts'

export interface ItemStats {
  type: ItemType
  power: number
  agilityPenalty: number
  speedBonus: number
  durability: number
  maxDurability: number
  poison?: number
  poisonKind?: PoisonKind | null
}

const signed = (n: number): string => (n >= 0 ? `+${n}` : `${n}`)

/** Premie przedmiotu jako krótkie opisy, np. ['atak +12', 'wytrz. 40/40']. */
export function itemBonuses(item: ItemStats): string[] {
  const out: string[] = []
  switch (item.type) {
    case 'weapon':
    case 'arrows':
      out.push(`atak ${signed(item.power)}`)
      break
    case 'bow':
      if (item.power) out.push(`atak ${signed(item.power)}`)
      break
    case 'armor':
    case 'helmet':
    case 'legs':
    case 'shield':
      out.push(`obrona ${signed(item.power)}`)
      break
    case 'staff':
      out.push(`siła czarów ${signed(item.power)}%`)
      break
    case 'cape':
      out.push(`mana ${signed(item.power)}%`)
      break
    case 'ring':
      out.push(signed(item.power))
  }
  // Dodatnia kara działa procentowo, a ujemna jest zwykłą premią do zręczności.
  if (item.agilityPenalty > 0) out.push(`zręczność -${item.agilityPenalty}%`)
  if (item.agilityPenalty < 0) out.push(`zręczność +${-item.agilityPenalty}`)
  if (item.speedBonus) out.push(`szybkość ${signed(item.speedBonus)}`)
  if (item.type === 'arrows') out.push(`${item.durability} szt.`)
  else if (item.maxDurability > 1) out.push(`wytrz. ${item.durability}/${item.maxDurability}`)
  if (item.poison) out.push(`zatrucie ${item.poison}${item.poisonKind ? ` (${item.poisonKind})` : ''}`)
  return out
}
