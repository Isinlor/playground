import { type ComputedRef, computed, type InjectionKey, inject, useId } from 'vue'

export type FieldErrors = Record<string, string[] | undefined>
export const fieldErrorsKey: InjectionKey<ComputedRef<FieldErrors>> = Symbol('fieldErrors')

/** Wspólne właściwości wszystkich pól formularza. */
export interface FieldProps {
  label: string
  /** Nazwa pola w danych akcji; pod nią serwer zgłasza błędy. */
  name?: string
  hint?: string
}

/** Identyfikatory i błąd pola, do podpięcia w kontrolce. */
export function useField(props: FieldProps) {
  const id = useId()
  const errors = inject(fieldErrorsKey, undefined)
  const error = computed(() => (props.name ? errors?.value[props.name]?.[0] : undefined))
  const attrs = computed(() => ({
    id,
    'aria-invalid': error.value ? true : undefined,
    'aria-describedby': error.value ? `${id}-error` : props.hint ? `${id}-hint` : undefined,
  }))
  return { id, error, attrs }
}
