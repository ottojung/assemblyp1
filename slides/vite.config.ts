import { defineConfig } from 'vite'

// When the dev server runs under a base path behind a proxy (the live preview
// at /dev/assembly/), the presenter fetches speaker notes from the root path
// /__slidev/slides/N.json, which the proxy never forwards. setup/main.ts makes
// the client ask for <base>__slidev/..., and this middleware maps that back
// to the path Slidev's own handler expects. Dev server only.
const slidevApiUnderBase = {
  name: 'assemblyp1:slidev-api-under-base',
  configureServer(server: any) {
    const base: string = server.config.base || '/'
    if (base === '/') return
    const prefix = base + '__slidev/'
    // Put it first, so it runs before Slidev's loader and the SPA fallback.
    server.middlewares.stack.unshift({
      route: '',
      handle(req: any, _res: any, next: () => void) {
        if (req.url?.startsWith(prefix)) req.url = req.url.slice(base.length - 1)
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
