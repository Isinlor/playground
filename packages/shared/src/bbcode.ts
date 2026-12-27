/**
 * Bezpieczny BBCode. Tekst użytkownika nigdy nie jest traktowany jako HTML:
 * najpierw wszystko jest escapowane, dopiero potem znane znaczniki zamieniane są na HTML.
 */
const escapeHtml = (text: string): string =>
  text
    .replaceAll('&', '&amp;')
    .replaceAll('<', '&lt;')
    .replaceAll('>', '&gt;')
    .replaceAll('"', '&quot;')
    .replaceAll("'", '&#39;')

const SIMPLE: Record<string, [string, string]> = {
  b: ['<strong>', '</strong>'],
  i: ['<em>', '</em>'],
  u: ['<u>', '</u>'],
  s: ['<s>', '</s>'],
  center: ['<div class="bb-center">', '</div>'],
  quote: ['<blockquote>', '</blockquote>'],
}

const SAFE_URL = /^(https?:\/\/|\/(?!\/))[^\s"'<>]+$/i

export function renderBBCode(source: string): string {
  let html = escapeHtml(source)
  for (const [tag, [open, close]] of Object.entries(SIMPLE)) {
    const pattern = new RegExp(`\\[${tag}\\]((?:(?!\\[${tag}\\])[\\s\\S])*?)\\[/${tag}\\]`, 'gi')
    // Powtarzamy, by obsłużyć zagnieżdżenia tego samego znacznika.
    for (let previous = ''; previous !== html; ) {
      previous = html
      html = html.replace(pattern, `${open}$1${close}`)
    }
  }
  html = html
    .replace(
      /\[color=(#[0-9a-f]{3,8}|[a-z]{3,20})\]([\s\S]*?)\[\/color\]/gi,
      '<span style="color:$1">$2</span>',
    )
    .replace(/\[size=([1-7])\]([\s\S]*?)\[\/size\]/gi, '<span class="bb-size-$1">$2</span>')
    .replace(/\[player=(\d+)\]([\s\S]*?)\[\/player\]/gi, '<a href="/gracz/$1">$2</a>')
    .replace(/\[tribe=(\d+)\]([\s\S]*?)\[\/tribe\]/gi, '<a href="/klany/$1">$2</a>')
    .replace(/\[url=([^\]]+)\]([\s\S]*?)\[\/url\]/gi, (all, url: string, label: string) =>
      SAFE_URL.test(url) ? link(url, label) : all,
    )
    .replace(/\[url\]([^[]+)\[\/url\]/gi, (all, url: string) => (SAFE_URL.test(url) ? link(url, url) : all))
    .replace(/\[img\]([^[]+)\[\/img\]/gi, (all, url: string) =>
      SAFE_URL.test(url) ? `<img src="${url}" alt="" loading="lazy" referrerpolicy="no-referrer">` : all,
    )
  return html.replace(/\r?\n/g, '<br>')
}

const link = (url: string, label: string): string =>
  url.startsWith('/')
    ? `<a href="${url}">${label}</a>`
    : `<a href="${url}" target="_blank" rel="noopener noreferrer nofollow">${label}</a>`

/** Usuwa znaczniki, zostawiając sam tekst (np. do zajawek i tytułów). */
export const stripBBCode = (source: string): string => source.replace(/\[\/?[a-z]+(=[^\]]*)?\]/gi, '')

/** Neutralizuje znaczniki w tekście wstawianym do szablonu BBCode (np. nazwa przedmiotu w dzienniku). */
export const escapeBBCode = (text: string): string => text.replaceAll('[', '(').replaceAll(']', ')')
export const playerTag = (player: { id: number; name: string }): string =>
  `[player=${player.id}]${escapeBBCode(player.name)}[/player]`
