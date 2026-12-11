import { defineAppSetup } from '@slidev/types'

// Slidev sends some requests to the site root. The live preview gateway only
// forwards requests under /dev/assembly/, so keep notes and dev sync under the
// configured base. vite.config.ts maps them back for Slidev's handlers.
export default defineAppSetup(() => {
  if (typeof window === 'undefined') return
  const base = import.meta.env.BASE_URL || '/'
  if (base === '/') return
  const originalFetch = window.fetch.bind(window)
  window.fetch = (input: RequestInfo | URL, init?: RequestInit) => {
    if (typeof input === 'string') {
      const slidevApi = input.startsWith('/__slidev/')
      const devSync = import.meta.env.DEV
        && (input.startsWith('/@server-reactive/') || input.startsWith('/@server-ref/'))
      if (slidevApi || devSync) input = base + input.slice(1)
    }
    return originalFetch(input, init)
  }
})
