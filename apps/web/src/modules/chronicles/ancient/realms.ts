/** Królestwa, z których wyrósł Orodlin. */
export const REALMS = {
  wasteland: { name: 'Wasteland', genitive: 'Wastelandu' },
  vallheru: { name: 'Vallheru', genitive: 'Vallheru' },
} as const
export type Realm = keyof typeof REALMS
