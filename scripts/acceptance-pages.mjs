#!/usr/bin/env node
// Acceptance tests for the AssemblyP1 GitHub Pages portal and decks (board #252).
//
// Usage:
//   node scripts/acceptance-pages.mjs [--dist slides/dist] [--url URL] [--shots DIR] [--require-paper] [--expected-commit SHA] [--expected-site-checksums-file FILE]
//   node scripts/acceptance-pages.mjs --url URL --paper-only [--expected-commit SHA] [--expected-build-record FILE] [--expected-site-checksums-file FILE]
//   node scripts/acceptance-pages.mjs --preview-url http://localhost:3030/dev/assembly/ [--preview-deck FILE | --preview-audience-only]
//
// Without --url the script serves the built dist/ tree locally under the
// /assemblyp1/ project prefix (mirroring GitHub Pages) and runs there.
// Live checks require the PDF, LaTeX ZIP, and build record. For a local
// full-site check, put all three in dist/ and pass --require-paper.
//
// Browser checks require chromedriver and chromium on PATH. Presenter checks also
// require the locked slide dependencies (npm ci --prefix slides).

import { execSync, spawn } from 'node:child_process'
import { createHash } from 'node:crypto'
import {
  existsSync,
  mkdirSync,
  readdirSync,
  readFileSync,
  statSync,
  writeFileSync,
} from 'node:fs'
import { createServer } from 'node:http'
import { createReadStream } from 'node:fs'
import { dirname, extname, join, normalize, resolve } from 'node:path'
import { createInterface } from 'node:readline'
import { fileURLToPath } from 'node:url'

const here = dirname(fileURLToPath(import.meta.url))

// ---------------------------------------------------------------- arguments
const args = process.argv.slice(2)
function argValue(flag) {
  const i = args.indexOf(flag)
  return i >= 0 ? args[i + 1] : undefined
}
const distDir = resolve(argValue('--dist') ?? join(here, '..', 'slides', 'dist'))
const liveUrl = argValue('--url')?.replace(/\/+$/, '')
const previewUrl = argValue('--preview-url')?.replace(/\/+$/, '')
if (args.includes('--preview-url') && (!previewUrl || previewUrl.startsWith('--') || liveUrl || args.includes('--paper-only'))) {
  throw new Error('--preview-url requires a Slidev development URL and runs on its own')
}
const previewAudienceOnly = args.includes('--preview-audience-only')
if (previewAudienceOnly && (!previewUrl || args.includes('--preview-deck'))) {
  throw new Error('--preview-audience-only requires --preview-url and cannot be combined with --preview-deck')
}
const previewDeck = argValue('--preview-deck')
if (args.includes('--preview-deck') && (!previewUrl || !previewDeck || previewDeck.startsWith('--'))) {
  throw new Error('--preview-deck requires --preview-url and a deck Markdown path')
}
const expectedCommit = argValue('--expected-commit')
if (args.includes('--expected-commit') && !/^[0-9a-f]{40}$/.test(expectedCommit ?? '')) {
  throw new Error('--expected-commit requires a full lowercase Git commit SHA')
}
const paperOnly = args.includes('--paper-only')
if (paperOnly && !liveUrl) throw new Error('--paper-only requires --url')
const expectedRecordPath = argValue('--expected-build-record')
if (args.includes('--expected-build-record') && (!paperOnly || !expectedRecordPath || expectedRecordPath.startsWith('--'))) {
  throw new Error('--expected-build-record requires --paper-only and a build record path')
}
const requirePaper = Boolean(liveUrl || expectedCommit) || args.includes('--require-paper')
const shotsDir = resolve(argValue('--shots') ?? join(here, '..', 'acceptance-shots'))
const prefix = '/assemblyp1'
const requiredSiteFiles = [
  'index.html',
  'programmers/index.html',
  'biologists/index.html',
  'programmers/404.html',
  'programmers/_redirects',
  'biologists/404.html',
  'biologists/_redirects',
]
const pdfName = 'assemblyp1-white-paper.pdf'
const zipName = 'assemblyp1-arxiv-source.zip'
const recordName = 'assemblyp1-white-paper.json'
const paperFiles = new Set([pdfName, zipName, recordName])
const siteFilePath = /^(?:[^/\\\p{Cc}]+\/)*[^/\\\p{Cc}]+$/u
const dotSegment = /(?:^|\/)\.{1,2}(?:\/|$)/
const deckBundle = /^(programmers|biologists)\/assets\/.+\.(js|css)$/
const expectedSiteChecksums = readSiteChecksums()
const deckTitles = {
  programmers: 'The Most Likely Genome - Slidev',
  biologists: 'How good can genome assembly be? - Slidev',
}

// WebDriver key code points (PUA range per the WebDriver spec).
const ARROW_RIGHT = '\uE014'
const ARROW_LEFT = '\uE012'
const ARROW_DOWN = '\uE015'
const ARROW_UP = '\uE013'
const ENTER = '\uE007'
const TAB = '\uE004'

// ---------------------------------------------------------------- utilities
let failures = 0
let passes = 0
const failuresList = []
function check(name, ok, detail = '') {
  if (ok) {
    passes += 1
    console.log(`  PASS  ${name}`)
  } else {
    failures += 1
    failuresList.push(name + (detail ? ` — ${detail}` : ''))
    console.log(`  FAIL  ${name}${detail ? ` — ${detail}` : ''}`)
  }
}

const sleep = (ms) => new Promise((r) => setTimeout(r, ms))

const MIME = {
  '.html': 'text/html; charset=utf-8',
  '.js': 'text/javascript; charset=utf-8',
  '.mjs': 'text/javascript; charset=utf-8',
  '.css': 'text/css; charset=utf-8',
  '.json': 'application/json; charset=utf-8',
  '.pdf': 'application/pdf',
  '.zip': 'application/x-zip-compressed', // GitHub Pages serves ZIP archives with this type.
  '.svg': 'image/svg+xml',
  '.png': 'image/png',
  '.jpg': 'image/jpeg',
  '.webp': 'image/webp',
  '.ttf': 'font/ttf',
  '.woff': 'font/woff',
  '.woff2': 'font/woff2',
  '.ico': 'image/x-icon',
}

// ---------------------------------------------------------------- static checks
function staticChecks() {
  console.log('\n== static checks ==')
  check('dist exists', existsSync(distDir), distDir)

  const portal = join(distDir, 'index.html')
  check('portal index.html exists', existsSync(portal))
  if (!existsSync(portal)) return

  const html = readFileSync(portal, 'utf8')
  check('portal has <!doctype html>', /^<!doctype html>/i.test(html))
  check('portal lang="en"', /<html lang="en"/.test(html))
  check('portal has charset utf-8', /charset="?utf-8/i.test(html))
  check('portal has viewport meta', /name="viewport"[^>]+width=device-width/.test(html))
  check(
    'portal title',
    /<title>AssemblyP1 — choose your path<\/title>/.test(html),
    'expected "AssemblyP1 — choose your path"',
  )
  check('portal has meta description', /name="description"/.test(html))
  check('portal has skip link', /class="skip-link"/.test(html) && /href="#paths"/.test(html))
  check('portal has one h1', (html.match(/<h1[ >]/g) || []).length === 1)
  check('portal has main#paths', /<main id="paths">/.test(html))
  check('portal links to ./programmers/', /href="\.\/programmers\/"/.test(html))
  check('portal links to ./biologists/', /href="\.\/biologists\/"/.test(html))
  check('portal has Left direction label', /Left/.test(html))
  check('portal has Right direction label', /Right/.test(html))
  check(
    'portal paths have aria-labels',
    (html.match(/aria-label="[^"]+presentation for (programmers|biologists)/g) || []).length === 2,
  )
  check('portal styles focus-visible', /:focus-visible/.test(html))
  check('portal handles reduced motion', /prefers-reduced-motion/.test(html))
  check('portal declares dark color-scheme', /color-scheme:\s*dark/.test(html))
  check(
    'portal loads no external resources',
    !/<(?!a\b)[a-z][^>]*\s(?:src|href)=["']https?:\/\//i.test(html),
    'no external assets; navigation links may point to GitHub',
  )

  for (const [name, title] of Object.entries(deckTitles)) {
    const entry = join(distDir, name, 'index.html')
    check(`${name}/index.html exists`, existsSync(entry))
    if (!existsSync(entry)) continue
    const deck = readFileSync(entry, 'utf8')
    check(`${name} title`, deck.includes(`<title>${title}</title>`), title)
    check(`${name} uses its base path`, deck.includes(`${prefix}/${name}/`))
    // The home link is rendered client Vue, so the marker lives in the deck's
    // JS bundles rather than the static HTML shell.
    const bundleTexts = []
    const collectJs = (dir) => {
      for (const f of readdirSync(dir)) {
        const p = join(dir, f)
        if (statSync(p).isDirectory()) collectJs(p)
        else if (f.endsWith('.js')) bundleTexts.push(readFileSync(p, 'utf8'))
      }
    }
    collectJs(join(distDir, name, 'assets'))
    const bundles = bundleTexts.join('\n')
    check(
      `${name} has back-to-root home link`,
      bundles.includes('ap1-home') && bundles.includes('Choose another audience'),
    )
  }

  // Sensitive-content scan of the whole published tree. High-signal secrets
  // only: framework bundles legitimately mention localhost or presenter-sync
  // query params, so generic host/keyword patterns are not treated as leaks.
  const sensitive = [
    /supabase\.co/i,
    /service_role/i,
    /anon[_-]?key/i,
    /BEGIN [A-Z ]*PRIVATE KEY/,
    /api[_-]?key\s*[:=]\s*['"][^'"]{8,}['"]/i,
    /marceline/i,
  ]
  const hits = []
  function walk(dir) {
    let entries
    try {
      entries = readdirSync(dir)
    } catch {
      return
    }
    for (const entry of entries) {
      const p = join(dir, entry)
      if (statSync(p).isDirectory()) {
        walk(p)
      } else if (/\.(html?|js|mjs|css|json|svg|txt|md)$/i.test(entry)) {
        let text
        try {
          text = readFileSync(p, 'utf8')
        } catch {
          continue
        }
        for (const re of sensitive) {
          if (re.test(text)) hits.push(`${p}: ${re}`)
        }
      }
    }
  }
  walk(distDir)
  check('no sensitive strings in public build', hits.length === 0, hits.slice(0, 5).join('; '))
}

// ---------------------------------------------------------------- chromedriver
const pageLoadTimeoutMs = 30_000
// Let WebDriver report the page-load error before the HTTP request expires.
const driverCommandTimeoutMs = pageLoadTimeoutMs + 5_000
const driverCleanupTimeoutMs = 5_000
const driverExitGraceMs = 2_000

async function withChromedriver(fn) {
  // Port 0 lets ChromeDriver bind a free port without a probe-and-bind race.
  const child = spawn('chromedriver', ['--port=0'], {
    stdio: ['ignore', 'pipe', 'inherit'],
  })
  const exited = new Promise(resolveExit => child.once('exit', resolveExit))
  const lines = createInterface({ input: child.stdout })
  let startupTimer
  try {
    const port = await new Promise((resolvePort, reject) => {
      startupTimer = setTimeout(() => reject(new Error('ChromeDriver did not start within 15 seconds')), 15000)
      child.once('error', reject)
      child.once('close', (code, signal) => {
        reject(new Error(`ChromeDriver exited during startup (${signal ?? code})`))
      })
      lines.on('line', (line) => {
        const match = line.match(/^ChromeDriver was started successfully on port ([1-9]\d*)\.$/)
        if (match) resolvePort(match[1])
      })
    }).finally(() => clearTimeout(startupTimer))
    await fn(`http://127.0.0.1:${port}`)
  } finally {
    lines.close()
    child.stdout.destroy()
    if (child.kill('SIGTERM')) {
      const forceExit = setTimeout(() => child.kill('SIGKILL'), driverExitGraceMs)
      try {
        await exited
      } finally {
        clearTimeout(forceExit)
      }
    }
  }
}

// ---------------------------------------------------------------- browser checks
async function runBrowserChecks(base) {
  let notes
  if (!previewAudienceOnly) {
    const { loadBiologistsNotes } = await import('../slides/scripts/speaker-notes.mjs').catch((error) => {
      if (error.code !== 'ERR_MODULE_NOT_FOUND') throw error
      throw new Error('Speaker note dependencies are missing. Run npm ci --prefix slides from the repository root.',
        { cause: error })
    })
    notes = loadBiologistsNotes(previewDeck)
  }
  await withChromedriver((driverUrl) => browserChecks(base, driverUrl, notes))
}

async function browserChecks(base, driverUrl, notes) {
  console.log(`\n== browser acceptance (${base}) ==`)

  let sid = null
  const call = async (method, path, body) => {
    const timeoutMs = method === 'DELETE' ? driverCleanupTimeoutMs : driverCommandTimeoutMs
    const signal = AbortSignal.timeout(timeoutMs)
    let response
    let text
    try {
      response = await fetch(`${driverUrl}${path}`, {
        method,
        headers: { 'content-type': 'application/json' },
        body: body === undefined ? undefined : JSON.stringify(body),
        signal,
      })
      text = await response.text()
    } catch (error) {
      if (!signal.aborted) throw error
      throw new Error(`${method} ${path}: ChromeDriver did not respond within ${timeoutMs / 1000} seconds`, { cause: error })
    }
    let json
    try {
      json = JSON.parse(text)
    } catch {
      json = null
    }
    if (json?.value?.error) {
      throw new Error(`${method} ${path}: ${json.value.error} ${(json.value.message ?? '').slice(0, 160)}`)
    }
    if (!response.ok) {
      throw new Error(`${method} ${path}: ChromeDriver returned HTTP ${response.status}`)
    }
    if (!json || !Object.hasOwn(json, 'value')) {
      throw new Error(`${method} ${path}: ChromeDriver returned an invalid WebDriver response`)
    }
    return json.value
  }
  const sh = (script, args = []) => call('POST', `/session/${sid}/execute/sync`, { script, args })
  const key = async (value) => {
    await call('POST', `/session/${sid}/actions`, {
      actions: [{ type: 'key', id: 'kb', actions: [{ type: 'keyDown', value }, { type: 'keyUp', value }] }],
    })
  }

  async function newSession() {
    const { sessionId } = await call('POST', '/session', {
      capabilities: {
        alwaysMatch: {
          'goog:loggingPrefs': {
            browser: 'SEVERE',
            ...(previewUrl ? { performance: 'ALL' } : {}),
          },
          'goog:chromeOptions': {
            binary: process.env.CHROME_BIN ?? execSync('which chromium').toString().trim(),
            args: ['--headless=new', '--no-sandbox', '--disable-gpu', '--disable-dev-shm-usage', '--window-size=1280,900'],
          },
          timeouts: { pageLoad: pageLoadTimeoutMs },
        },
      },
    })
    sid = sessionId
    return sid
  }

  async function goto(url, waitMs = 2200) {
    try {
      await call('POST', `/session/${sid}/url`, { url })
    } catch (error) {
      throw new Error(`Could not load ${new URL(url).pathname}: ${error.message}`, { cause: error })
    }
    await sleep(waitMs)
  }

  async function setViewport(width, height) {
    await call('POST', `/session/${sid}/window/rect`, { width, height })
    await sleep(400)
  }

  async function shot(name) {
    const data = await call('GET', `/session/${sid}/screenshot`)
    writeFileSync(join(shotsDir, `${name}.png`), Buffer.from(data, 'base64'))
  }

  async function failedResources() {
    const entries = await sh(
      `return JSON.stringify(performance.getEntriesByType('resource').filter(e => e.responseStatus >= 400).map(e => e.name))`,
    )
    return JSON.parse(entries ?? '[]')
  }

  async function javascriptErrors() {
    const messages = await call('POST', `/session/${sid}/se/log`, { type: 'browser' })
    return messages.filter(({ source }) => source === 'javascript').map(({ message }) => message)
  }

  function presenterNoteProblem(slide, notes) {
    return sh(String.raw`
      const [slide, total, expected] = arguments
      if (location.hash.split('?')[0] !== '#/presenter/' + slide) {
        return 'presenter is on a different slide'
      }
      const note = document.querySelector('.slidev-note')
      if (!note?.checkVisibility({ opacityProperty: true, visibilityProperty: true })) {
        return 'speaker note is not visible'
      }
      const content = note.innerText.trim()
      if (!content || /^No notes\b/.test(content)) return 'speaker note is empty'

      // Slidev omits the counter on the cover.
      const counter = document.querySelector('[aria-label="Slide number"]')
      const match = counter?.textContent.trim().match(/^(\d+)\s*\/\s*(\d+)$/)
      if (slide > 1 && (!match || Number(match[1]) !== slide || Number(match[2]) !== total)) {
        return 'slide counter differs from the selected deck'
      }
      const normalize = text => text.replace(/\s+/g, ' ').trim()
      const expectedNote = new DOMParser().parseFromString(expected, 'text/html')
      if (normalize(content) !== normalize(expectedNote.body.textContent)) {
        return 'speaker note differs from the selected deck'
      }
      return null
    `, [slide, notes.length, notes[slide - 1]])
  }

  async function waitFor(read, timeoutMs) {
    const deadline = performance.now() + timeoutMs
    do {
      const value = await read()
      if (value) return value
      await sleep(200)
    } while (performance.now() < deadline)
    return null
  }

  function waitForPresenterNote(slide, notes, timeoutMs = 5000) {
    return waitFor(async () => (await presenterNoteProblem(slide, notes)) === null, timeoutMs)
  }

  async function checkPresenterTraversal(notes, from, to, shortcut, step) {
    for (let slide = from; slide !== to; slide += step) {
      await key(shortcut)
      if (!await waitForPresenterNote(slide + step, notes)) {
        return `slide ${slide} → ${slide + step}`
      }
    }
    return null
  }

  async function checkPreview() {
    const pageUrl = new URL(base)
    const basePath = pageUrl.pathname
    if (basePath === '/') throw new Error('Slidev preview must run under a non-root base path')
    const switchTo = (handle) => call('POST', `/session/${sid}/window`, { handle })
    let presenter
    let viewer
    if (!previewAudienceOnly) {
      presenter = await call('GET', `/session/${sid}/window`)
      const tab = await call('POST', `/session/${sid}/window/new`, { type: 'tab' })
      viewer = tab.handle
      await switchTo(viewer)
    }
    const audienceSlideProblem = (expected) => sh(`
      const [expected] = arguments
      const slide = window.__slidev__?.nav.currentSlideNo
      if (!Number.isInteger(slide) || slide < 1) return 'audience has no active slide'
      if (expected !== null && slide !== expected) {
        return 'audience is on slide ' + slide + ', expected slide ' + expected
      }
      // Slidev can update its navigation state before the slide component renders.
      const layout = document.querySelector('#slide-content [data-slidev-no="' + slide + '"] .slidev-layout')
      if (layout?.checkVisibility({ opacityProperty: true, visibilityProperty: true })) {
        const { width, height, left, right, top, bottom } = layout.getBoundingClientRect()
        if (width > 0 && height > 0 && right > 0 && bottom > 0
          && left < innerWidth && top < innerHeight) return null
      }
      return 'audience slide ' + slide + ' has no visible content'
    `, [expected])
    const waitForAudienceSlide = (slide, timeoutMs) => waitFor(
      async () => (await audienceSlideProblem(slide)) === null, timeoutMs,
    )
    const failureDetail = async ({ presenterSlide, audienceSlide } = {}) => JSON.stringify({
      ...(presenterSlide === undefined ? {} : {
        deck: resolve(previewDeck ?? join(here, '..', 'slides', 'biologists.md')),
        note: await presenterNoteProblem(presenterSlide, notes) ?? 'speaker note matched on retry',
      }),
      ...(audienceSlide === undefined ? {} : {
        audience: await audienceSlideProblem(audienceSlide) ?? 'audience slide became visible on retry',
      }),
      failedResources: (await failedResources()).slice(0, 5),
      javascriptErrors: (await javascriptErrors()).slice(0, 5),
    })

    // Make the audience receive-only before Slidev initializes on loopback.
    await call('POST', `/session/${sid}/goog/cdp/execute`, {
      cmd: 'Page.addScriptToEvaluateOnNewDocument',
      params: {
        source: `localStorage.setItem('slidev-sync-directions', '{"viewerSend":false}')`,
      },
    })
    await goto(`${base}/#/1`, 0)
    const initialSlide = previewAudienceOnly ? null : 1
    const viewerReady = await waitForAudienceSlide(initialSlide, 30000)
    const viewerCheck = previewAudienceOnly ? 'audience renders a slide' : 'audience tab starts on slide one'
    check(`preview: ${viewerCheck}`, Boolean(viewerReady),
      viewerReady ? '' : await failureDetail({ audienceSlide: initialSlide }))
    if (!viewerReady) return

    // Vite can fall back to its direct upstream socket. A successful slide
    // change alone cannot validate the gateway. The Vite greeting also
    // confirms that frames reach the audience after the upgrade.
    const socketScheme = pageUrl.protocol === 'https:' ? 'wss:' : 'ws:'
    const expectedSocket = socketScheme + '//' + pageUrl.host + basePath + '/'
    const sockets = new Map()
    const upgraded = await waitFor(async () => {
      const entries = await call('POST', `/session/${sid}/se/log`, { type: 'performance' })
      for (const entry of entries) {
        const { method, params } = JSON.parse(entry.message).message
        if (method === 'Network.webSocketCreated') {
          const url = new URL(params.url)
          // Vite puts its socket token in the query string. Keep only routing information.
          sockets.set(params.requestId, { location: url.origin + url.pathname })
        } else if (method === 'Network.webSocketHandshakeResponseReceived') {
          const socket = sockets.get(params.requestId)
          if (socket) {
            socket.status = params.response.status
            socket.protocol = Object.entries(params.response.headers)
              .find(([name]) => name.toLowerCase() === 'sec-websocket-protocol')?.[1]
          }
        } else if (method === 'Network.webSocketFrameReceived') {
          const socket = sockets.get(params.requestId)
          if (socket?.location === expectedSocket && params.response.opcode === 1) {
            try {
              if (JSON.parse(params.response.payloadData)?.type === 'connected') socket.connected = true
            } catch {
              // Only Vite's JSON greeting establishes HMR readiness.
            }
          }
        } else if (method === 'Network.webSocketClosed') {
          const socket = sockets.get(params.requestId)
          if (socket) socket.closed = true
        }
      }
      return [...sockets.values()].some(socket =>
        socket.location === expectedSocket && socket.status === 101
        && socket.protocol === 'vite-hmr' && socket.connected && !socket.closed)
    }, 5000)
    check('preview: audience receives the Vite HMR greeting through the preview base', Boolean(upgraded),
      upgraded ? '' : JSON.stringify({ expected: expectedSocket, observed: [...sockets.values()] }))
    if (previewAudienceOnly) return

    await switchTo(presenter)
    await goto(`${base}/#/presenter/1`, 0)
    const firstNote = await waitForPresenterNote(1, notes, 30000)
    check('preview: first presenter note matches the deck source', Boolean(firstNote),
      firstNote ? '' : await failureDetail({ presenterSlide: 1 }))
    if (!firstNote) return

    const navRequests = () => sh(String.raw`
      return performance.getEntriesByType('resource')
        .filter((entry) => entry.initiatorType === 'fetch')
        .map((entry) => ({ path: new URL(entry.name).pathname, status: entry.responseStatus }))
        .filter(({ path }) => /\/@server-(reactive|ref)\/nav$/.test(path))
    `)
    const expectedPaths = [`${basePath}/@server-reactive/nav`, `${basePath}/@server-ref/nav`]

    for (const [direction, shortcut, slide] of [
      ['forward', ARROW_RIGHT, 2],
      ['backward', ARROW_LEFT, 1],
    ]) {
      await sh('performance.clearResourceTimings()')
      await key(shortcut)
      const note = await waitForPresenterNote(slide, notes)
      check(`preview: ${direction} navigation shows the source note for slide ${slide}`,
        Boolean(note), note ? '' : await failureDetail({ presenterSlide: slide }))
      if (!note) return

      const sync = await waitFor(async () => {
        const requests = await navRequests()
        return requests.some(({ path, status }) => expectedPaths.includes(path) && status === 200)
      }, 10000)
      const requests = await navRequests()
      check(`preview: ${direction} sync succeeds under the preview base`,
        Boolean(sync) && requests.every(({ path }) => expectedPaths.includes(path)),
        JSON.stringify(requests))

      await switchTo(viewer)
      const audienceMoved = await waitForAudienceSlide(slide, 10000)
      check(`preview: audience follows the presenter to slide ${slide}`,
        Boolean(audienceMoved), audienceMoved ? '' : await failureDetail({ audienceSlide: slide }))
      await switchTo(presenter)
    }
  }

  try {
    await newSession()
    if (previewUrl) {
      await checkPreview()
      return
    }
    mkdirSync(shotsDir, { recursive: true })

    // ---------- root: structure, metadata, click/tap paths
    await goto(`${base}/`)
    check('root: page title', (await sh('return document.title')) === 'AssemblyP1 — choose your path')
    check('root: h1 present', (await sh(`return document.querySelector('h1')?.textContent.trim()`))?.length > 10)
    const hrefs = JSON.parse(
      await sh(`return JSON.stringify(Array.from(document.querySelectorAll('a.path')).map(a => a.getAttribute('href')))`),
    )
    check('root: exactly two path links', hrefs.length === 2, JSON.stringify(hrefs))
    check('root: left link to programmers', hrefs[0] === './programmers/', hrefs[0])
    check('root: right link to biologists', hrefs[1] === './biologists/', hrefs[1])
    check('root: no failed resources', (await failedResources()).length === 0, JSON.stringify(await failedResources()))
    const rootErrors = await javascriptErrors()
    check('root: no JS errors', rootErrors.length === 0, JSON.stringify(rootErrors))
    await checkPaperLinks(base, sh)
    if (requirePaper) await checkPaperDownloads(base)
    await shot('01-root-desktop')

    // left click
    await sh(`document.querySelector('a.path.left').click(); true`)
    await sleep(1800)
    check('root: left click navigates to programmers deck', (await sh('return location.href')).includes('/programmers/'))
    check('root: programmers deck title', (await sh('return document.title')) === deckTitles.programmers)

    // back to root, right click
    await goto(`${base}/`)
    await sh(`document.querySelector('a.path.right').click(); true`)
    await sleep(1800)
    check('root: right click navigates to biologists deck', (await sh('return location.href')).includes('/biologists/'))
    check('root: biologists deck title', (await sh('return document.title')) === deckTitles.biologists)

    // ---------- keyboard: arrows move between paths, Enter activates
    await goto(`${base}/`)
    await sh(`document.body.focus(); true`)
    await key(ARROW_LEFT)
    await sleep(250)
    check('keyboard: ArrowLeft focuses left path', (await sh(`return document.activeElement?.classList.contains('left')`)) === true)
    await key(ARROW_RIGHT)
    await sleep(250)
    check('keyboard: ArrowRight focuses right path', (await sh(`return document.activeElement?.classList.contains('right')`)) === true)
    await key(ARROW_LEFT)
    await sleep(250)
    await key(ENTER)
    await sleep(1800)
    check('keyboard: Enter on left path activates it', (await sh('return location.href')).includes('/programmers/'))
    check('keyboard: programmers deck reached via keyboard', (await sh('return document.title')) === deckTitles.programmers)

    // ---------- tab order + visible focus
    await goto(`${base}/`)
    await sh(`document.activeElement?.blur?.(); true`)
    await key(TAB)
    await sleep(200)
    check('keyboard: first Tab reaches skip link', (await sh(`return document.activeElement?.classList.contains('skip-link')`)) === true)
    await key(TAB)
    await sleep(200)
    check('keyboard: second Tab reaches left path', (await sh(`return document.activeElement?.classList.contains('left')`)) === true)
    const outline = JSON.parse(
      await sh(
        `return JSON.stringify((() => { const a = document.activeElement; const cs = getComputedStyle(a); return { style: cs.outlineStyle, width: cs.outlineWidth, color: cs.outlineColor }; })())`,
      ),
    )
    check('keyboard: focus outline visible', outline.style !== 'none' && parseFloat(outline.width) > 0, JSON.stringify(outline))
    await shot('02-root-focus-visible')

    // ---------- hard reload (direct entry) on each deck + root
    for (const [label, path, title] of [
      ['root', '/', 'AssemblyP1 — choose your path'],
      ['programmers', '/programmers/', deckTitles.programmers],
      ['biologists', '/biologists/', deckTitles.biologists],
    ]) {
      await goto(`${base}${path}`, 2600)
      await sh(`location.reload(); true`)
      await sleep(2600)
      check(`hard reload ${label}: title survives`, (await sh('return document.title')) === title)
      const failed = await failedResources()
      check(`hard reload ${label}: no failed resources`, failed.length === 0, JSON.stringify(failed.slice(0, 4)))
    }

    // ---------- back-to-root from each deck
    for (const [label, path] of [
      ['programmers', '/programmers/'],
      ['biologists', '/biologists/'],
    ]) {
      await goto(`${base}${path}`, 2400)
      const homeHref = await sh(`return document.querySelector('a.ap1-home')?.getAttribute('href')`)
      check(`deck ${label}: back-to-root link present`, !!homeHref, String(homeHref))
      await sh(`document.querySelector('a.ap1-home').click(); true`)
      await sleep(1800)
      const href = await sh('return location.href')
      check(`deck ${label}: home link returns to root`, href === `${base}/` || href === `${base}`, href)
      check(`deck ${label}: root title after return`, (await sh('return document.title')) === 'AssemblyP1 — choose your path')
    }

    // ---------- slide navigation + presenter mode
    for (const [label, path] of [
      ['programmers', '/programmers/'],
      ['biologists', '/biologists/'],
    ]) {
      await goto(`${base}${path}`, 2400)
      const before = await sh('return location.hash')
      await key(ARROW_RIGHT)
      await sleep(800)
      const after = await sh('return location.hash')
      check(`deck ${label}: ArrowRight advances a slide`, before !== after, `${before} -> ${after}`)
      await key(ARROW_LEFT)
      await sleep(800)
      check(`deck ${label}: ArrowLeft goes back`, (await sh('return location.hash')) === before)
      await shot(`03-deck-${label}`)

      if (label === 'biologists') {
        await goto(`${base}/`)
        const href = await sh(`return document.querySelector('a.presenter-link')?.href`)
        check('root: presenter link targets the biologists’ presenter view', href === `${base}${path}#/presenter/1`, String(href))
        await sh(`document.querySelector('a.presenter-link')?.click()`)
        await sleep(2600)
      } else {
        await goto(`${base}${path}#/presenter/1`, 2600)
      }
      const ptitle = await sh('return document.title')
      check(`deck ${label}: presenter mode loads`, ptitle.includes('Presenter'), ptitle)
      if (label === 'biologists') {
        check('deck biologists: first speaker note matches the deck source',
          Boolean(await waitForPresenterNote(1, notes)))

        await key(ARROW_RIGHT)
        check('deck biologists: presenter advance shows the second source note',
          Boolean(await waitForPresenterNote(2, notes)))

        await goto(`${base}${path}#/presenter/2`, 0)
        check('deck biologists: second speaker note matches the deck source',
          Boolean(await waitForPresenterNote(2, notes)))
        await call('POST', `/session/${sid}/refresh`, {})
        check('deck biologists: presenter deep link retains its note after reload',
          Boolean(await waitForPresenterNote(2, notes)))
        await key(ARROW_LEFT)
        check('deck biologists: presenter back restores the first source note',
          Boolean(await waitForPresenterNote(1, notes)))

        // Up and down change slides even when the current slide has click reveals.
        const forwardFailure = await checkPresenterTraversal(notes, 1, notes.length, ARROW_DOWN, 1)
        check('deck biologists: forward navigation shows every source note', !forwardFailure, forwardFailure)
        if (!forwardFailure) {
          const backwardFailure = await checkPresenterTraversal(notes, notes.length, 1, ARROW_UP, -1)
          check('deck biologists: backward navigation restores every source note', !backwardFailure, backwardFailure)
        }
      }
      const pfailed = await failedResources()
      check(`deck ${label}: presenter mode no failed resources`, pfailed.length === 0, JSON.stringify(pfailed.slice(0, 4)))
      await shot(`04-deck-${label}-presenter`)
    }

    // ---------- mobile layout (390x844): stacking preserves left/right
    await setViewport(390, 844)
    await goto(`${base}/`, 2400)
    const boxes = JSON.parse(
      await sh(
        `return JSON.stringify(Array.from(document.querySelectorAll('a.path')).map(a => { const r = a.getBoundingClientRect(); return { left: a.classList.contains('left'), x: r.x, y: r.y, w: r.width, h: r.height }; }))`,
      ),
    )
    check(
      'mobile: both paths rendered with sane geometry',
      boxes.every((b) => b.w > 100 && b.h > 100 && b.x >= 0 && b.x + b.w <= 390),
      JSON.stringify(boxes),
    )
    check('mobile: paths stacked (left above right)', boxes[0].y < boxes[1].y, JSON.stringify(boxes))
    const rightPath = await sh(`
      const link = document.querySelector('a.path.right')
      link.scrollIntoView({ block: 'center', behavior: 'instant' })
      const rect = link.getBoundingClientRect()
      const hit = document.elementFromPoint(rect.x + rect.width / 2, rect.y + rect.height / 2)
      return { top: rect.top, bottom: rect.bottom, height: window.innerHeight, clickable: link.contains(hit) }
    `)
    check(
      'mobile: right path reachable by scrolling',
      rightPath.top >= -1 && rightPath.bottom <= rightPath.height + 1 && rightPath.clickable,
      JSON.stringify(rightPath),
    )
    check('mobile: no horizontal overflow', (await sh('return document.documentElement.scrollWidth')) <= 390)
    const labels = await sh(`return JSON.stringify(Array.from(document.querySelectorAll('.dir')).map(d => d.textContent.trim()))`)
    check('mobile: explicit Left/Right labels', labels.includes('Left') && labels.includes('Right'), labels)
    await shot('05-root-mobile')
    await goto(`${base}/programmers/`, 2400)
    check('mobile: deck loads', (await sh('return document.title')) === deckTitles.programmers)
    check('mobile: deck no horizontal overflow', (await sh('return document.documentElement.scrollWidth')) <= 390)
    await shot('06-deck-mobile')

    // ---------- projector layout (1920x1080): unmistakable left/right
    await setViewport(1920, 1080)
    await goto(`${base}/`, 2400)
    const pboxes = JSON.parse(
      await sh(
        `return JSON.stringify(Array.from(document.querySelectorAll('a.path')).map(a => { const r = a.getBoundingClientRect(); return { left: a.classList.contains('left'), cx: r.x + r.width / 2 }; }))`,
      ),
    )
    check('projector: paths side by side', pboxes[0].cx < pboxes[1].cx, JSON.stringify(pboxes))
    check('projector: no failed resources', (await failedResources()).length === 0)
    await shot('07-root-projector')
  } finally {
    if (sid) {
      try {
        await call('DELETE', `/session/${sid}`)
      } catch {
        /* ignore */
      }
    }
  }
}

async function fetchPublishedFile(url, acceptedTypes, deadline) {
  const requestTimeout = AbortSignal.timeout(15000)
  const signal = deadline ? AbortSignal.any([requestTimeout, deadline]) : requestTimeout
  const options = { redirect: 'manual', signal }
  async function download(target, allowRetry) {
    let response
    let type
    try {
      response = await fetch(target, options)
      type = response.headers.get('content-type')?.split(';')[0].trim().toLowerCase()
      if (response.status === 200 && (!acceptedTypes || acceptedTypes.includes(type))) {
        return Buffer.from(await response.arrayBuffer())
      }
    } catch (error) {
      const interrupted = ['UND_ERR_SOCKET', 'ECONNRESET', 'EPIPE', 'UND_ERR_CONNECT_TIMEOUT']
        .includes(error.cause?.code)
      if (allowRetry && !signal.aborted && interrupted) return null
      throw error
    }
    await response.body?.cancel()
    if (allowRetry && !signal.aborted && [502, 503, 504].includes(response.status)) return null
    throw new Error(`HTTP ${response.status}, ${type ?? 'missing Content-Type'}`)
  }

  const body = await download(url, true)
  if (body !== null) return body
  // An interrupted or transient CDN response gets one fresh request within the original deadline.
  await sleep(250)
  const retryUrl = new URL(url)
  retryUrl.searchParams.set('retry', '1')
  return download(retryUrl, false)
}

async function checkPaperLinks(base, browserEval) {
  for (const [label, filename] of [
    ['white paper links to the project PDF', pdfName],
    ['LaTeX source links to the project ZIP', zipName],
    ['paper build record links to the project JSON', recordName],
  ]) {
    const url = await browserEval(`return document.querySelector('a[href="./${filename}"]')?.href`)
    check(`root: ${label}`, url === `${base}/${filename}`, url ?? 'missing link')
  }
}

function parsePaperBuildRecord(data) {
  const record = JSON.parse(data.toString('utf8'))
  if (typeof record?.commit !== 'string' || !/^[0-9a-f]{40}$/.test(record.commit)
    || typeof record.sha256 !== 'string' || !/^[0-9a-f]{64}$/.test(record.sha256)
    || typeof record.source_zip_sha256 !== 'string' || !/^[0-9a-f]{64}$/.test(record.source_zip_sha256)) {
    throw new Error('build record must contain a full Git commit and two SHA-256 checksums')
  }
  if (typeof record.edition !== 'string'
    || !/^(?:Development revision|paper-v[0-9]+\.[0-9]+\.[0-9]+)$/.test(record.edition)) {
    throw new Error('edition must be Development revision or a paper-vMAJOR.MINOR.PATCH tag')
  }
  if (!Number.isSafeInteger(record.source_date_epoch) || record.source_date_epoch < 0) {
    throw new Error('source_date_epoch must be a nonnegative safe integer')
  }
  if (typeof record.pdftex_version !== 'string' || !record.pdftex_version.startsWith('pdfTeX ')
    || /[\x00-\x1f\x7f]/.test(record.pdftex_version)) {
    throw new Error('pdftex_version must be a single pdfTeX version line')
  }
  return record
}

function readSiteChecksums() {
  const inlineFlag = '--expected-site-checksums'
  const fileFlag = '--expected-site-checksums-file'
  if (args.includes(fileFlag)) {
    const path = argValue(fileFlag)
    if (!path || path.startsWith('--') || args.includes(inlineFlag) || previewUrl || (liveUrl && !paperOnly)) {
      throw new Error(`${fileFlag} requires a manifest path for a local build or --paper-only and cannot be combined with ${inlineFlag}`)
    }
    return parseSiteChecksums(readFileSync(path, 'utf8'))
  }
  if (!args.includes(inlineFlag)) return null
  const manifest = argValue(inlineFlag)
  if (!paperOnly || !manifest) {
    throw new Error(`${inlineFlag} requires --paper-only and sha256sum output`)
  }
  return parseSiteChecksums(manifest)
}

function parseSiteChecksums(manifest) {
  const checksums = new Map()
  const bundleTypes = new Set()
  for (const line of manifest.replace(/\n$/, '').split('\n')) {
    const [, digest, file] = /^([0-9a-f]{64})  (.+)$/u.exec(line) ?? []
    if (!siteFilePath.test(file ?? '') || dotSegment.test(file)
      || paperFiles.has(file) || checksums.has(file)) {
      throw new Error(`invalid or duplicate Pages checksum entry: ${line}`)
    }
    checksums.set(file, digest)
    const bundle = deckBundle.exec(file)
    if (bundle) bundleTypes.add(`${bundle[1]}/${bundle[2]}`)
  }
  if (!requiredSiteFiles.every((file) => checksums.has(file)) || bundleTypes.size !== 4) {
    throw new Error('expected SHA-256 checksums for all entry pages, deck fallbacks and redirects, and JavaScript and CSS for both decks')
  }
  return checksums
}

async function checkPublishedSite(base, query = '') {
  const files = [...expectedSiteChecksums]
  const errors = []
  // Limit outstanding downloads even when Slidev emits many lazy chunks.
  const parallelDownloads = 8
  const deadline = AbortSignal.timeout(30000)
  let next = 0
  async function checkNextFiles() {
    while (!deadline.aborted && next < files.length) {
      const [file, expected] = files[next++]
      const encodedPath = file.split('/').map(encodeURIComponent).join('/')
      const route = `/${encodedPath}`.replace(/\/index\.html$/, '/')
      const extension = extname(file).toLowerCase()
      const mime = MIME[extension]?.split(';')[0]
      const acceptedTypes = extension === '.js'
        ? [mime, 'application/javascript']
        : mime && [mime]
      try {
        const body = await fetchPublishedFile(`${base}${route}${query}`, acceptedTypes, deadline)
        const actual = createHash('sha256').update(body).digest('hex')
        if (actual !== expected) errors.push(`${route}: download ${actual}, artifact ${expected}`)
      } catch (error) {
        errors.push(`${route}: ${error.message}`)
      }
    }
  }
  await Promise.all(Array.from({ length: Math.min(parallelDownloads, files.length) }, checkNextFiles))
  if (next < files.length) errors.push(`timed out before checking ${files.length - next} files`)
  check(`site files match the Pages artifact (${files.length} files)`, errors.length === 0,
    errors.length ? `${errors.length} errors\n  ${errors.sort().slice(0, 8).join('\n  ')}` : '')
}

async function checkPaperDownloads(base, query = '') {
  const expectedRecord = expectedRecordPath ? readFileSync(expectedRecordPath) : null
  if (expectedRecord) parsePaperBuildRecord(expectedRecord)
  let record
  let recordBytes
  const recordCheck = 'root: paper build record identifies the revision and both checksums'
  try {
    recordBytes = await fetchPublishedFile(`${base}/${recordName}${query}`, ['application/json'])
    record = parsePaperBuildRecord(recordBytes)
    check(recordCheck, !expectedCommit || record.commit === expectedCommit,
      expectedCommit ? `commit ${record.commit}, expected ${expectedCommit}` : record.commit)
  } catch (error) {
    check(recordCheck, false, error.message)
  }

  if (expectedRecord) {
    check('root: public build record matches the workflow artifact byte for byte',
      Boolean(record && expectedRecord.equals(recordBytes)))
  }

  const downloads = [
    {
      filename: pdfName,
      contentTypes: ['application/pdf'],
      valid: (body) => body.subarray(0, 5).toString() === '%PDF-'
        && /%%EOF\s*$/.test(body.subarray(-1024).toString()),
      formatCheck: 'white paper URL serves a complete PDF',
      checksumCheck: 'white paper matches its published build record',
      checksum: record?.sha256,
    },
    {
      filename: zipName,
      contentTypes: ['application/zip', 'application/x-zip-compressed', 'application/octet-stream'],
      valid: (body) => body.subarray(0, 4).equals(Buffer.from([0x50, 0x4b, 0x03, 0x04])),
      formatCheck: 'LaTeX source URL serves a ZIP archive',
      checksumCheck: 'LaTeX source matches its published build record',
      checksum: record?.source_zip_sha256,
    },
  ]
  for (const { filename, contentTypes, valid, formatCheck, checksumCheck, checksum } of downloads) {
    try {
      const body = await fetchPublishedFile(`${base}/${filename}${query}`, contentTypes)
      const validFile = valid(body)
      check(`root: ${formatCheck}`, validFile, `${body.length} bytes`)
      if (validFile && checksum) {
        const actual = createHash('sha256').update(body).digest('hex')
        check(`root: ${checksumCheck}`, actual === checksum, `download ${actual}, record ${checksum}`)
      }
    } catch (error) {
      check(`root: ${formatCheck}`, false, error.message)
    }
  }
}

// ---------------------------------------------------------------- local server
function startLocalServer() {
  const server = createServer((req, res) => {
    let pathname
    try {
      pathname = decodeURIComponent(new URL(req.url, 'http://localhost').pathname)
    } catch {
      res.writeHead(400)
      return res.end()
    }
    if (pathname === '/') {
      res.writeHead(302, { location: `${prefix}/` })
      return res.end()
    }
    if (!pathname.startsWith(prefix)) {
      res.writeHead(404)
      return res.end()
    }
    let rel = pathname.slice(prefix.length)
    if (rel === '' || rel === '/') rel = '/index.html'
    if (rel.endsWith('/')) rel += 'index.html'
    const target = resolve(distDir, `.${normalize(rel)}`)
    if (!target.startsWith(distDir) || !existsSync(target) || !statSync(target).isFile()) {
      console.log(`  [server] 404 ${pathname}`)
      res.writeHead(404)
      return res.end()
    }
    res.writeHead(200, { 'content-type': MIME[extname(target).toLowerCase()] ?? 'application/octet-stream' })
    createReadStream(target).pipe(res)
  })
  return new Promise((resolvePromise, reject) => {
    server.listen(0, '127.0.0.1', () => {
      const port = server.address().port
      resolvePromise({ server, url: `http://127.0.0.1:${port}${prefix}` })
    })
    server.on('error', reject)
  })
}

// ---------------------------------------------------------------- main
if (paperOnly) {
  console.log(`\n== publication acceptance (${liveUrl}) ==`)
  // A fresh query bypasses cached previous deployments and cached 404s.
  const query = `?verify=${Date.now()}`
  await Promise.all([
    checkPaperDownloads(liveUrl, query),
    expectedSiteChecksums && checkPublishedSite(liveUrl, query),
  ])
} else if (liveUrl || previewUrl) {
  await runBrowserChecks(liveUrl ?? previewUrl)
} else {
  staticChecks()
  if (failures > 0) {
    console.log(`\nstatic checks failed: ${failures}`)
    process.exit(1)
  }
  const { server, url } = await startLocalServer()
  try {
    if (expectedSiteChecksums) await checkPublishedSite(url)
    if (failures === 0) await runBrowserChecks(url)
  } finally {
    server.close()
  }
}

console.log(`\n== summary: ${passes} passed, ${failures} failed ==`)
if (failures > 0) {
  console.log('failed checks:')
  for (const f of failuresList) console.log(`  - ${f}`)
  process.exit(1)
}
console.log('acceptance: ALL PASS')
