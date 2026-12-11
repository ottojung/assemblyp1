import { defineConfig } from 'vite'

// Slidev registers its notes and server-ref handlers before Vite strips the
// base. Strip it for the prefixed API requests emitted by setup/main.ts.
const slidevApiUnderBase = {
  name: 'assemblyp1:slidev-api-under-base',
  configureServer(server: any) {
    const base: string = server.config.base || '/'
    if (base === '/') return
    const notesPrefix = base + '__slidev/'
    const syncPrefixes = [base + '@server-reactive/', base + '@server-ref/']
    // Put it first, so it runs before Slidev's loader and the SPA fallback.
    server.middlewares.stack.unshift({
      route: '',
      handle(req: any, _res: any, next: () => void) {
        const { url } = req
        if (url?.startsWith(notesPrefix)
          || (url && req.method === 'POST' && syncPrefixes.some(prefix => url.startsWith(prefix))))
          req.url = url.slice(base.length - 1)
        next()
      },
    })
  },
}

// Slidev 53 ships Vite 8, whose default CSS minifier (lightningcss) rejects
// some UnoCSS-generated rules from the default theme. Disabling CSS
// minification keeps the build deterministic and correct; JS is still minified.
export default defineConfig({
  plugins: [slidevApiUnderBase],
  build: {
    cssMinify: false,
  },
})
