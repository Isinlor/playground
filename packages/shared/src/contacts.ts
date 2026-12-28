/** Komunikatory, którymi gracze mogą się pochwalić na profilu. */
export const CONTACT_KINDS = ['gg', 'tlen', 'jabber', 'skype'] as const
export type ContactKind = (typeof CONTACT_KINDS)[number]

export const CONTACT_LABELS: Record<ContactKind, string> = {
  gg: 'GG',
  tlen: 'Tlen',
  jabber: 'Jabber',
  skype: 'Skype',
}
const SCHEMES: Record<ContactKind, string | null> = {
  gg: 'gg:',
  tlen: null,
  jabber: 'xmpp:',
  skype: 'skype:',
}

/** Odnośnik otwierający komunikator; katalog Tlenu już nie istnieje, więc go nie ma. */
export const contactHref = (kind: ContactKind, value: string): string | null =>
  SCHEMES[kind] && `${SCHEMES[kind]}${encodeURIComponent(value)}`
