import {
  CLASS_LABELS,
  CLASSES,
  DEITIES,
  DEITY_LABELS,
  LOCATION_LABELS,
  RACE_LABELS,
  RACES,
} from '@orodlin/shared'
import content from './content.json'

const CLASS_IMAGES = {
  warrior: 'warrior',
  mage: 'magician',
  barbarian: 'barbarian',
  rogue: 'rouge',
  artisan: 'craftsman',
}

export const raceOptions = RACES.map((value) => ({
  value,
  label: RACE_LABELS[value],
  text: content.races[value],
  image: `/images/avatars/default/${value}_m.png`,
}))
export const classOptions = CLASSES.map((value) => ({
  value,
  label: CLASS_LABELS[value],
  text: content.classes[value],
  image: `/images/layout/classes/${CLASS_IMAGES[value]}.png`,
}))
export const deityOptions = DEITIES.map((value) => ({
  value,
  label: DEITY_LABELS[value],
  text: content.deities[value],
}))
export const homelandOptions = (['altara', 'ardulith'] as const).map((value) => ({
  value,
  label: LOCATION_LABELS[value],
  text: content.homelands[value],
}))
