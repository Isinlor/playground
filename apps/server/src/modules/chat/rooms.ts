import type { Permission } from '@orodlin/shared'
import { eq } from 'drizzle-orm'
import { tribeHasBuilding, tribeOf } from '../../core/actor.ts'
import { notFound } from '../../core/errors.ts'
import { tribes } from '../../core/schema.ts'
import type { Executor } from '../../db/client.ts'
import { tribeHasPermission } from '../tribes/service.ts'

export interface OpenRoom {
  title: string
  intro?: string
  /** Czy gracz może wyrzucać innych, sprzątać i mówić cudzym głosem. */
  canModerate: boolean
}
export interface ChatRoomRules {
  pattern: RegExp
  /** Zwraca opis pokoju albo null, gdy gracz nie ma do niego wstępu. */
  open(
    tx: Executor,
    room: string,
    player: { id: number; permissions: ReadonlySet<Permission> },
  ): Promise<OpenRoom | null>
  /** Kto w tym pokoju ogłasza wyrzucenie gracza, a kto sprząta. */
  bouncer: string
  cleaner: string
  texts: { kicked: (name: string, reason: string) => string; cleared: string }
  /** Czy w pokoju obsługuje karczmarz, który przyjmuje zamówienia „Karczmarzu …”. */
  innkeeper: boolean
  /** Czy zakaz wypowiadania się obejmuje także tych, którzy pilnują pokoju. */
  silencesModerators: boolean
}

const TAVERN_STAFF = {
  bouncer: 'Barnaba',
  cleaner: 'Zocha',
  texts: {
    kicked: (name: string, reason: string) => `Gracz ${name} został wyrzucony z karczmy z powodu: ${reason}`,
    cleared: 'Karczma wymieciona, nie bałaganić mi tu!',
  },
}
export const TAVERN_ROOMS = {
  izba: {
    title: 'Tawerna u pirata',
    intro: undefined,
  },
  piwnica: {
    title: 'Dom czarnych płaszczy',
    intro:
      'Piwnica to obskurna, ubogo umeblowana, choć sporej wielkości sala, oświetlona nikłym płomieniem pochodni. Ma urok pieca hutniczego: kilka drewnianych stołów, przy których na chybotliwych ławach mają w zwyczaju siedzieć istoty rozmaitych profesji i ras. Za szynkwasem tkwi Karczmarz o twarzy zjadacza trzytygodniowych kotków i piesków, który rozmazuje brud na kolejnym z kufli. W tyle za Szynkarzem, w małej piwniczce, poupychany jest asortyment tawerny: piwo jasne i ciemne, gorzała, samogon, wódka, podłe chrzczone wino. Tam też tkwi kominek, który ledwo ogrzewa oba pokoje. W powietrzu unosi się smród gotowanej kapusty, spoconych ciał i wpół strawionego piwa. Marsowa mina stojącego obok Ciebie Barnaby, tawernianego ochroniarza, wybija z głowy jakiekolwiek zamysły na bijatykę.',
  },
} as const

const rooms: ChatRoomRules[] = [
  {
    ...TAVERN_STAFF,
    innkeeper: true,
    silencesModerators: true,
    pattern: /^(izba|piwnica)$/,
    async open(_tx, room, player) {
      return {
        ...TAVERN_ROOMS[room as keyof typeof TAVERN_ROOMS],
        canModerate: player.permissions.has('innkeeperStuff'),
      }
    },
  },
  {
    ...TAVERN_STAFF,
    innkeeper: false,
    silencesModerators: false,
    pattern: /^klan-\d+$/,
    async open(tx, room, player) {
      const tribeId = Number(room.slice('klan-'.length))
      if ((await tribeOf(tx, player.id)) !== tribeId) return null
      if (!(await tribeHasBuilding(tx, tribeId, 'tribechat'))) return null
      const [tribe] = await tx.select({ name: tribes.name }).from(tribes).where(eq(tribes.id, tribeId))
      return {
        title: `Karczma klanowa: ${tribe!.name}`,
        intro: 'Tutaj każdy klanowicz może zasiąść za stołem i odpocząć.',
        canModerate: await tribeHasPermission(tx, player.id, 'chatManage'),
      }
    },
  },
]

/** Dodaje pokoje należące do innej dziedziny, np. salę w kaplicy. */
export function registerChatRoom(rules: ChatRoomRules): void {
  rooms.push(rules)
}

export async function openRoom(
  tx: Executor,
  room: string,
  player: { id: number; permissions: ReadonlySet<Permission> },
): Promise<OpenRoom & { rules: ChatRoomRules }> {
  const rules = rooms.find(({ pattern }) => pattern.test(room))
  const opened = await rules?.open(tx, room, player)
  if (!rules || !opened) notFound('Nie masz wstępu do tego pokoju.')
  return { ...opened, rules }
}
