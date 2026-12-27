export const TEAM_ROLES = [
  { value: 'head', label: 'kierowaniem projektem' },
  { value: 'graphics', label: 'grafiką' },
  { value: 'code', label: 'programowaniem' },
  { value: 'help', label: 'ogólnym wsparciem projektu' },
] as const
export type TeamRole = (typeof TEAM_ROLES)[number]['value']
