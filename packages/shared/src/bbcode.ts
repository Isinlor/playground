import { EMOTICONS, emoticonPath } from './emoticons.ts'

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
    .replace(/\[(tribe|clan)=(\d+)\]([\s\S]*?)\[\/\1\]/gi, '<a href="/klany/$2">$3</a>')
    .replace(/\[hr\]/gi, '<hr>')
    .replace(/\[url=([^\]]+)\]([\s\S]*?)\[\/url\]/gi, (all, url: string, label: string) =>
      SAFE_URL.test(url) ? link(url, label) : all,
    )
    .replace(/\[url\]([^[]+)\[\/url\]/gi, (all, url: string) => (SAFE_URL.test(url) ? link(url, url) : all))
    .replace(/\[img\]([^[]+)\[\/img\]/gi, (all, url: string) =>
      SAFE_URL.test(url) ? `<img src="${url}" alt="" loading="lazy" referrerpolicy="no-referrer">` : all,
    )
  return decorateText(html).replace(/\r?\n/g, '<br>')
}

const WORD = '[\\p{L}\\p{N}]'
const PATTERN_CHARACTERS = /[\\^$.*+?()[\]{}|]/g
/** Kod złożony z liter nie może wyrastać z wyrazu: „Uwaga:Ocena” i „12:30” zostają tekstem. */
const codePattern = (code: string): string =>
  (/^[\p{L}\p{N}]/u.test(code) || code === ':3' ? `(?<!${WORD})` : '') +
  escapeHtml(code).replace(PATTERN_CHARACTERS, '\\$&') +
  (/[\p{L}\p{N}]$/u.test(code) ? `(?!${WORD})` : '') +
  (code === ':/' ? '(?!/)' : '')
const EMOTICON_IMAGES = new Map(
  EMOTICONS.flatMap((emoticon) =>
    emoticon.codes.map((code) => [
      escapeHtml(code),
      `<img class="emoticon" src="${emoticonPath(emoticon)}" alt="${escapeHtml(code)}" title="${emoticon.title}">`,
    ]),
  ),
)
// Encje dopasowujemy w całości, żeby średnik z `&quot;)` nie stał się mrugnięciem.
const EMOTICON = new RegExp(
  `${EMOTICONS.flatMap(({ codes }) => codes)
    .sort((a, b) => b.length - a.length)
    .map(codePattern)
    .join('|')}|&(?:amp|lt|gt|quot|#39);`,
  'gu',
)
const drawEmoticons = (text: string): string =>
  text.replace(EMOTICON, (code, offset: number) => {
    // Nawias po cyfrze albo literze zwykle zamyka wcześniejszy: „(poziom 8)”.
    if (/^\w\)$/.test(code)) {
      const before = text.slice(0, offset)
      if (before.lastIndexOf('(') > before.lastIndexOf(')')) return code
    }
    return EMOTICON_IMAGES.get(code) ?? code
  })

const GESTURE = /(?<![\p{L}\p{N}:])\*(?![\s)])([^*\n]*[^*\s])\*(?![\p{L}\p{N}])/gu
const ADDRESS =
  /(?<![\p{L}\p{N}/.])((?:https?:\/\/|www\.)(?:(?!&(?:quot|#39|lt|gt);)[^\s<])*[^\s<.,:;!?)&])/giu

/** Ozdabia sam tekst, z pominięciem gotowych znaczników: adresy, *gesty* i emotikony. */
function decorateText(html: string): string {
  let insideLink = false
  return html
    .split(/(<[^>]*>)/)
    .map((part) => {
      if (part.startsWith('<')) {
        if (/^<\/?a\b/.test(part)) insideLink = !part.startsWith('</')
        return part
      }
      return part
        .split(ADDRESS)
        .map((text, index) => {
          if (index % 2 && !insideLink) return link(/^http/i.test(text) ? text : `http://${text}`, text)
          if (index % 2) return text
          return drawEmoticons(text.replace(GESTURE, '\u0001$1\u0002'))
            .replaceAll('\u0001', '<span class="gesture">*')
            .replaceAll('\u0002', '*</span>')
        })
        .join('')
    })
    .join('')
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
