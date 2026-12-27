/** Awatary wgrane przez graczy mają pełną ścieżkę, a domyślne leżą w katalogu gry. */
export const avatarUrl = (avatar: string): string =>
  avatar.startsWith('/') ? avatar : `/images/avatars/${avatar}`
