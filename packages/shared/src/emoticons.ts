export interface Emoticon {
  image: string
  title: string
  codes: readonly string[]
}

/** Emotikony zamieniane na obrazki. */
export const EMOTICONS: readonly Emoticon[] = [
  { image: 'smile.png', title: 'uśmiech', codes: [':)', ':-)'] },
  { image: 'grins.png', title: 'szeroki uśmiech', codes: [':D', ':-D'] },
  { image: 'cheesy.png', title: 'zadowolenie', codes: [':]', ':-]'] },
  { image: 'wink.png', title: 'mrugnięcie', codes: [';)', ';-)'] },
  { image: 'razz.png', title: 'język', codes: [':P', ':-P'] },
  { image: 'sad.png', title: 'smutek', codes: [':(', ':-('] },
  { image: 'cry.png', title: 'płacz', codes: [":'(", ":'-(", ';(', ';-('] },
  { image: 'clown.png', title: 'klaun', codes: [':o)', ':*)'] },
  { image: 'slash.png', title: 'zakłopotanie', codes: [':/', ':-/'] },
  { image: 'slash2.png', title: 'obojętność', codes: [':|', ':-|'] },
  { image: 'shocked.png', title: 'zdziwienie', codes: [':O', '8(', '8-('] },
  { image: 'cool.png', title: 'okulary', codes: ['B)', 'B-)', '8)', '8-)'] },
  { image: 'mad.png', title: 'wściekłość', codes: [':m'] },
  { image: 'smartass.png', title: 'spryt', codes: [';>', ':>', ':->'] },
  { image: 'shame.png', title: 'wstyd', codes: [':%'] },
  { image: 'scoop.png', title: 'piwo', codes: ['<piwo>', 'd[]'] },
  { image: 'mad2.png', title: 'złość', codes: [':['] },
  { image: 'squirrel.png', title: 'wiewiórka', codes: ['>;p', '>;P'] },
  { image: 'cmok.png', title: 'całus', codes: [':*'] },
  { image: 'oldschool.png', title: 'stara szkoła', codes: [':E'] },
  { image: 'heart2.png', title: 'serce', codes: ['<3'] },
  { image: 'y2.png', title: 'niedowierzanie', codes: ['-_-', '<y2>'] },
  { image: 'teaser.gif', title: 'przekomarzanie', codes: ['^P^', '^p^', '];p'] },
  { image: 'proud.png', title: 'duma', codes: ['>.>', '>_>'] },
  { image: 'sweeteyes.png', title: 'maślane oczy', codes: ['o.O'] },
  { image: 'evil.png', title: 'diabeł', codes: ['];->'] },
  { image: 'cat.png', title: 'kot', codes: [':3'] },
  { image: '-,-.png', title: 'znużenie', codes: ['-,-'] },
]
export const emoticonPath = ({ image }: Emoticon): string => `/images/smileys/yellow/${image}`
