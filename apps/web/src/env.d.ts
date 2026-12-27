/// <reference types="vite/client" />
import 'vue-router'

declare module 'vue-router' {
  interface RouteMeta {
    title: string
    /** Strona sprzed logowania, w układzie zewnętrznym. */
    public?: boolean
    /** Dostępna zanim gracz dokończy tworzenie postaci. */
    incomplete?: boolean
  }
}
