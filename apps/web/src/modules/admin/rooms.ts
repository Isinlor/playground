/** Izby tawerny, nad którymi czuwa karczmarz. */
export const TAVERN_ROOMS = [
  { value: 'izba', label: 'Tawerna u pirata' },
  { value: 'piwnica', label: 'Dom czarnych płaszczy' },
] as const
export type TavernRoom = (typeof TAVERN_ROOMS)[number]['value']
export const roomLabel = (room: string): string =>
  TAVERN_ROOMS.find(({ value }) => value === room)?.label ?? room
