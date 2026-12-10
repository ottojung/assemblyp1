import { defineAppSetup } from '@slidev/types'

// Slidev's presenter fetches speaker notes from /__slidev/... at the site
// root, ignoring the base path. Behind the /dev/assembly/ preview proxy that
// root path is not forwarded, so the presenter shows "No notes for this
// slide". Prefix those requests with the base; vite.config.ts maps them back.
export default defineAppSetup(() => {
  if (typeof window === 'undefined') return
  const base = import.meta.env.BASE_URL || '/'
  if (base === '/') return
  const originalFetch = window.fetch.bind(window)
  window.fetch = (input: RequestInfo | URL, init?: RequestInit) => {
    if (typeof input === 'string' && input.startsWith('/__slidev/'))
      input = base + input.slice(1)
    return originalFetch(input, init)
  }
})
