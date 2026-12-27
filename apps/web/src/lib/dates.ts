const TZ = 'Europe/Warsaw'
const dateTime = new Intl.DateTimeFormat('pl-PL', { dateStyle: 'medium', timeStyle: 'short', timeZone: TZ })
const date = new Intl.DateTimeFormat('pl-PL', { dateStyle: 'long', timeZone: TZ })

export const formatDateTime = (value: string | Date): string => dateTime.format(new Date(value))
export const formatDate = (value: string | Date): string => date.format(new Date(value))
export const gameHour = (now = new Date()): number =>
  Number(new Intl.DateTimeFormat('en-GB', { hour: 'numeric', hourCycle: 'h23', timeZone: TZ }).format(now))
