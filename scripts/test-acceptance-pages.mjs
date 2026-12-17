import assert from 'node:assert/strict'
import { execFile } from 'node:child_process'
import { createHash } from 'node:crypto'
import { cp, mkdir, mkdtemp, readFile, rm, writeFile } from 'node:fs/promises'
import { createServer } from 'node:http'
import { tmpdir } from 'node:os'
import { dirname, join } from 'node:path'
import { after, before, test } from 'node:test'
import { fileURLToPath } from 'node:url'
import { promisify } from 'node:util'

const run = promisify(execFile)
const acceptance = fileURLToPath(new URL('./acceptance-pages.mjs', import.meta.url))
const siteChecksums = fileURLToPath(new URL('./pages-site-checksums.sh', import.meta.url))
const verifyPagesArchive = fileURLToPath(new URL('./verify-pages-artifact.py', import.meta.url))
const sha256 = (body) => createHash('sha256').update(body).digest('hex')
const site = {
  'index.html': ['/assemblyp1/', 'text/html', '<h1>Portal</h1>'],
  'programmers/index.html': ['/assemblyp1/programmers/', 'text/html', '<h1>Programmers</h1>'],
  'biologists/index.html': ['/assemblyp1/biologists/', 'text/html', '<h1>Biologists</h1>'],
  'programmers/404.html': ['/assemblyp1/programmers/404.html', 'text/html', '<h1>Programmers fallback</h1>'],
  'biologists/404.html': ['/assemblyp1/biologists/404.html', 'text/html', '<h1>Biologists fallback</h1>'],
  'programmers/_redirects': ['/assemblyp1/programmers/_redirects', 'application/octet-stream', '/programmers/* /programmers/index.html 200'],
  'biologists/_redirects': ['/assemblyp1/biologists/_redirects', 'application/octet-stream', '/biologists/* /biologists/index.html 200'],
  'programmers/assets/index.js': ['/assemblyp1/programmers/assets/index.js', 'text/javascript', 'export const deck = 1'],
  'programmers/assets/index.css': ['/assemblyp1/programmers/assets/index.css', 'text/css', 'body { color: black }'],
  'biologists/assets/index.js': ['/assemblyp1/biologists/assets/index.js', 'application/javascript', 'export const deck = 2'],
  'biologists/assets/index.css': ['/assemblyp1/biologists/assets/index.css', 'text/css', 'body { color: blue }'],
  'biologists/assets/lazy-slide.js': ['/assemblyp1/biologists/assets/lazy-slide.js', 'text/javascript', 'export const note = "Updated"'],
  'programmers/assets/math/KaTeX.woff2': ['/assemblyp1/programmers/assets/math/KaTeX.woff2', 'font/woff2', Buffer.from([0x77, 0x4f, 0x46, 0x32])],
  'resources/récap 100%.css': ['/assemblyp1/resources/r%C3%A9cap%20100%25.css', 'text/css', 'a { color: navy }'],
  'programmers/handout/index.html': ['/assemblyp1/programmers/handout/', 'text/html', '<h1>Handout</h1>'],
  'biologists/handouts/intro.json': ['/assemblyp1/biologists/handouts/intro.json', 'application/json', '{}'],
  'biologists/assets/logo.png': ['/assemblyp1/biologists/assets/logo.png', 'image/png', Buffer.from([0x89, 0x50, 0x4e, 0x47])],
}
const pdf = Buffer.from('%PDF-1.7\n%%EOF\n')
const zip = Buffer.from([0x50, 0x4b, 0x03, 0x04])
const buildRecord = {
  commit: 'a'.repeat(40),
  edition: 'Development revision',
  source_date_epoch: 1797477829,
  pdftex_version: 'pdfTeX 3.141592653-2.6-1.40.27 (TeX Live 2025/GNU Guix)',
  sha256: sha256(pdf),
  source_zip_sha256: sha256(zip),
}
const recordPath = '/assemblyp1/assemblyp1-white-paper.json'
const downloads = [
  ['/assemblyp1/assemblyp1-white-paper.pdf', 'application/pdf', pdf],
  ['/assemblyp1/assemblyp1-arxiv-source.zip', 'application/zip', zip],
  [recordPath, 'application/json', JSON.stringify(buildRecord)],
]
let dist
let manifest
before(async () => {
  dist = await mkdtemp(join(tmpdir(), 'assemblyp1-pages-fixture-'))
  for (const [file, [, , body]] of Object.entries(site)) {
    const target = join(dist, file)
    await mkdir(dirname(target), { recursive: true })
    await writeFile(target, body)
  }
  for (const [path, , body] of downloads) {
    await writeFile(join(dist, path.split('/').at(-1)), body)
  }
  await mkdir(join(dist, '.github'))
  await writeFile(join(dist, '.github', 'not-published.yml'), '')
  const { stdout } = await run('bash', [siteChecksums], { cwd: dist })
  manifest = stdout.trim()
})

after(async () => {
  if (dist) await rm(dist, { recursive: true, force: true })
})

async function withSite(t, change) {
  const files = new Map([...Object.values(site), ...downloads].map(([path, type, body]) => [path, { type, body }]))
  change?.(files)
  const server = createServer(async (req, res) => {
    const url = new URL(req.url, 'http://localhost')
    const file = files.get(url.pathname)
    if (!file) {
      res.writeHead(404).end()
      return
    }
    if (file.send) {
      file.send(req, res, url)
      return
    }
    const status = await file.beforeSend?.(url) ?? 200
    res.writeHead(status, { 'Content-Type': file.type }).end(file.body)
  })
  await new Promise((resolve, reject) => {
    server.once('error', reject)
    server.listen(0, '127.0.0.1', resolve)
  })
  t.after(() => new Promise(resolve => server.close(resolve)))
  return `http://127.0.0.1:${server.address().port}/assemblyp1`
}

function checkSite(base, checksums = manifest) {
  return run(process.execPath, [acceptance, '--url', base, '--paper-only', '--expected-site-checksums', checksums],
    { timeout: 10000 })
}

test('verifies the uploaded tar before deployment', async (t) => {
  const paperName = 'assemblyp1-white-paper.pdf'
  const assetName = 'biologists/assets/lazy-slide.js'
  const fixtures = await mkdtemp(join(tmpdir(), 'assemblyp1-pages-upload-'))
  t.after(() => rm(fixtures, { recursive: true, force: true }))
  const paper = join(fixtures, 'paper')
  const expectedManifest = join(fixtures, 'archive-checksums.sha256')
  await writeFile(expectedManifest, manifest)
  await mkdir(paper)
  for (const [path, , body] of downloads) {
    const filename = path.split('/').at(-1)
    await writeFile(join(paper, filename === paperName ? 'main.pdf' : filename), body)
  }

  for (const [name, mutate, expectedError] of [
    ['matching archive', async () => {}, null],
    ['changed lazy slide', async tree => writeFile(join(tree, assetName), 'changed'),
      /SHA-256 mismatch.*lazy-slide\.js/],
    ['missing slide', async tree => rm(join(tree, assetName)),
      /Files missing.*lazy-slide\.js/],
    ['unexpected file', async tree => writeFile(join(tree, 'other.html'), 'unexpected'),
      /Unexpected or duplicate file.*other\.html/],
    ['paper from another build', async tree => writeFile(join(tree, paperName), 'old paper'),
      /SHA-256 mismatch.*assemblyp1-white-paper\.pdf/],
    ['different build record', async tree => writeFile(join(tree, recordPath.split('/').at(-1)), '{}'),
      /SHA-256 mismatch.*assemblyp1-white-paper\.json/],
    ['duplicate archive member', async () => {}, /Unexpected or duplicate file.*lazy-slide\.js/],
  ]) {
    await t.test(name, async () => {
      const root = await mkdtemp(join(fixtures, 'fixture-'))
      const tree = join(root, 'site')
      const tar = join(root, 'artifact.tar')
      await cp(dist, tree, { recursive: true })
      await mutate(tree)
      // Mirror the Linux packaging in actions/upload-pages-artifact@v3.
      await run('tar', ['--dereference', '--hard-dereference', '--directory', tree,
        '-cf', tar, '--exclude=.git', '--exclude=.github', '.'])
      if (name === 'duplicate archive member') {
        await run('tar', ['--directory', tree, '-rf', tar, assetName])
      }
      const result = run('python3', [verifyPagesArchive, tar, expectedManifest, paper])
      if (expectedError) {
        await assert.rejects(result, { code: 1, stderr: expectedError })
      } else {
        assert.match((await result).stdout, /Verified 20 files in the uploaded Pages archive/)
      }
    })
  }
})

test('accepts the published paper, entry pages and deck assets from the build', async (t) => {
  const result = await checkSite(await withSite(t))
  assert.match(result.stdout, /site files match the Pages artifact.*17 files/)
  assert.match(result.stdout, /acceptance: ALL PASS/)
})

test('accepts a versioned paper edition in a standalone build record', async (t) => {
  const base = await withSite(t, (files) => {
    files.get(recordPath).body = JSON.stringify({ ...buildRecord, edition: 'paper-v1.2.3' })
  })
  const result = await checkSite(base)
  assert.match(result.stdout, /acceptance: ALL PASS/)
})

test('rejects incomplete or unreproducible build records even when the artifacts match', async (t) => {
  for (const [field, value] of [
    ['edition', undefined],
    ['edition', 'Nightly'],
    ['edition', 'paper-v1.2'],
    ['edition', 'Development revision\n'],
    ['source_date_epoch', undefined],
    ['source_date_epoch', 0.5],
    ['pdftex_version', undefined],
    ['pdftex_version', 'pdfTeX fixture\u0000hidden'],
    ['pdftex_version', 'pdfTeX fixture\nsecond line'],
  ]) {
    await t.test(`${field}: ${JSON.stringify(value)}`, async (subtest) => {
      const base = await withSite(subtest, (files) => {
        files.get(recordPath).body = JSON.stringify({ ...buildRecord, [field]: value })
      })
      await assert.rejects(checkSite(base), (error) => {
        assert.match(error.stdout, /FAIL\s+root: paper build record identifies the revision and both checksums/)
        assert.match(error.stdout, new RegExp(field))
        return true
      })
    })
  }
})

test('reads a checksum manifest larger than a Linux command-line argument from disk', async (t) => {
  const body = 'export const slide = 1'
  const digest = sha256(body)
  const assets = Array.from({ length: 1400 }, (_, index) => `programmers/assets/slide-${index}.js`)
  const checksums = [manifest, ...assets.map(asset => `${digest}  ${asset}`)].join('\n')
  assert.ok(Buffer.byteLength(checksums) >= 128 * 1024)
  const path = join(dist, 'large-manifest.sha256')
  await writeFile(path, checksums)
  const base = await withSite(t, files => {
    for (const asset of assets) files.set(`/assemblyp1/${asset}`, { type: 'text/javascript', body })
  })
  const result = await run(process.execPath,
    [acceptance, '--url', base, '--paper-only', '--expected-site-checksums-file', path],
    { timeout: 10000 })
  assert.match(result.stdout, /site files match the Pages artifact.*1417 files/)
  assert.match(result.stdout, /acceptance: ALL PASS/)
})

test('checks later assets while an earlier download is still pending', async (t) => {
  const lateAsset = Promise.withResolvers()
  let rootSent = false
  let lateAssetRequestedBeforeRoot = false
  const base = await withSite(t, files => {
    files.get('/assemblyp1/').beforeSend = async () => {
      // A fallback lets a checker with a batch barrier finish so the assertion
      // below reports the ordering error instead of waiting for a global timeout.
      let timer
      try {
        await Promise.race([lateAsset.promise, new Promise(resolve => { timer = setTimeout(resolve, 4000) })])
      } finally {
        clearTimeout(timer)
      }
      rootSent = true
    }
    files.get('/assemblyp1/programmers/assets/math/KaTeX.woff2').beforeSend = () => {
      lateAssetRequestedBeforeRoot = !rootSent
      lateAsset.resolve()
    }
  })
  const result = await checkSite(base)
  assert.match(result.stdout, /acceptance: ALL PASS/)
  assert.ok(lateAssetRequestedBeforeRoot, 'a slow first request held up later assets')
})

test('retries a temporary Pages gateway error without redownloading matching files', async (t) => {
  const requests = []
  let rootRequests = 0
  const base = await withSite(t, files => {
    files.get('/assemblyp1/').beforeSend = () => { rootRequests++ }
    files.get('/assemblyp1/biologists/assets/lazy-slide.js').beforeSend = (url) => {
      requests.push(url.search)
      return requests.length === 1 ? 503 : 200
    }
  })
  const result = await checkSite(base)
  assert.match(result.stdout, /acceptance: ALL PASS/)
  assert.equal(requests.length, 2)
  assert.notEqual(requests[0], requests[1], 'retry must bypass the previous cache entry')
  assert.equal(rootRequests, 1)
})

test('retries an interrupted asset response and checks the replacement against the manifest', async (t) => {
  const requests = []
  const base = await withSite(t, files => {
    const asset = files.get('/assemblyp1/biologists/assets/lazy-slide.js')
    asset.send = (req, res, url) => {
      requests.push(url.search)
      res.writeHead(200, { 'Content-Type': asset.type, 'Content-Length': Buffer.byteLength(asset.body) })
      if (requests.length === 1) {
        res.write(asset.body.slice(0, 8), () => req.socket.destroy())
      } else {
        res.end(asset.body)
      }
    }
  })
  const result = await checkSite(base)
  assert.match(result.stdout, /site files match the Pages artifact.*17 files/)
  assert.match(result.stdout, /acceptance: ALL PASS/)
  assert.equal(requests.length, 2)
  assert.notEqual(requests[0], requests[1], 'retry must bypass the partial response')
})

test('reports a Pages gateway error when the one retry also fails', async (t) => {
  let requests = 0
  const base = await withSite(t, files => {
    files.get('/assemblyp1/biologists/assets/lazy-slide.js').beforeSend = () => {
      requests++
      return 503
    }
  })
  await assert.rejects(checkSite(base), error => {
    assert.equal(error.code, 1)
    assert.match(error.stdout, /lazy-slide\.js: HTTP 503/)
    return true
  })
  assert.equal(requests, 2)
})

test('rejects an outdated lazy presenter bundle even when every entry page matches', async (t) => {
  const base = await withSite(t, files => {
    files.get('/assemblyp1/biologists/assets/lazy-slide.js').body = 'export const note = "Old"'
  })
  await assert.rejects(checkSite(base), error => {
    assert.equal(error.code, 1)
    assert.match(error.stdout, /lazy-slide\.js: download [0-9a-f]{64}, artifact [0-9a-f]{64}/)
    return true
  })
})

test('rejects a missing bundle and a stylesheet served as HTML', async (t) => {
  const base = await withSite(t, files => {
    files.delete('/assemblyp1/programmers/assets/index.js')
    files.get('/assemblyp1/biologists/assets/index.css').type = 'text/html'
  })
  await assert.rejects(checkSite(base), error => {
    assert.equal(error.code, 1)
    assert.match(error.stdout, /programmers\/assets\/index\.js: HTTP 404/)
    assert.match(error.stdout, /biologists\/assets\/index\.css: HTTP 200, text\/html/)
    return true
  })
})

test('rejects a manifest missing the programmers stylesheet', async (t) => {
  const incomplete = manifest.split('\n').filter(line => !line.endsWith('programmers/assets/index.css')).join('\n')
  await assert.rejects(checkSite(await withSite(t), incomplete), error => {
    assert.equal(error.code, 1)
    assert.match(error.stderr, /for all entry pages, deck fallbacks and redirects, and JavaScript and CSS for both decks/)
    return true
  })
})

test('rejects a manifest that omits a generated deck fallback', async (t) => {
  const incomplete = manifest.split('\n').filter(line => !line.endsWith('biologists/404.html')).join('\n')
  await assert.rejects(checkSite(await withSite(t), incomplete), error => {
    assert.equal(error.code, 1)
    assert.match(error.stderr, /deck fallbacks and redirects/)
    return true
  })
})

test('rejects an absent font and a changed image even when all code bundles match', async (t) => {
  const base = await withSite(t, files => {
    files.delete('/assemblyp1/programmers/assets/math/KaTeX.woff2')
    files.get('/assemblyp1/biologists/assets/logo.png').body = Buffer.from([0x89, 0x50, 0x4e, 0x47, 0x00])
  })
  await assert.rejects(checkSite(base), error => {
    assert.equal(error.code, 1)
    assert.match(error.stdout, /math\/KaTeX\.woff2: HTTP 404/)
    assert.match(error.stdout, /logo\.png: download [0-9a-f]{64}, artifact [0-9a-f]{64}/)
    return true
  })
})

test('rejects stale or missing published files outside the generated asset folders', async (t) => {
  const base = await withSite(t, files => {
    files.get('/assemblyp1/programmers/handout/').body = '<h1>Old handout</h1>'
    files.delete('/assemblyp1/biologists/handouts/intro.json')
  })
  await assert.rejects(checkSite(base), error => {
    assert.equal(error.code, 1)
    assert.match(error.stdout, /programmers\/handout\/: download [0-9a-f]{64}, artifact [0-9a-f]{64}/)
    assert.match(error.stdout, /biologists\/handouts\/intro\.json: HTTP 404/)
    return true
  })
})

test('rejects a changed deck fallback and missing redirect file', async (t) => {
  const base = await withSite(t, files => {
    files.get('/assemblyp1/biologists/404.html').body = '<h1>Old fallback</h1>'
    files.delete('/assemblyp1/programmers/_redirects')
  })
  await assert.rejects(checkSite(base), error => {
    assert.equal(error.code, 1)
    assert.match(error.stdout, /biologists\/404\.html: download [0-9a-f]{64}, artifact [0-9a-f]{64}/)
    assert.match(error.stdout, /programmers\/_redirects: HTTP 404/)
    return true
  })
})

test('rejects dot segments in asset paths before making a request', async (t) => {
  const invalid = `${manifest}\n${'0'.repeat(64)}  programmers/assets/../index.html`
  await assert.rejects(checkSite(await withSite(t), invalid), error => {
    assert.equal(error.code, 1)
    assert.match(error.stderr, /invalid or duplicate Pages checksum entry/)
    return true
  })
})


test('checks speaker note dependencies before starting a browser', async (t) => {
  const checkout = await mkdtemp(join(tmpdir(), 'assemblyp1-browser-preflight-'))
  t.after(() => rm(checkout, { recursive: true, force: true }))
  const script = join(checkout, 'scripts', 'acceptance-pages.mjs')
  const notes = join(checkout, 'slides', 'scripts', 'speaker-notes.mjs')
  await mkdir(dirname(script), { recursive: true })
  await mkdir(dirname(notes), { recursive: true })
  await writeFile(script, await readFile(acceptance))
  await writeFile(notes, await readFile(new URL('../slides/scripts/speaker-notes.mjs', import.meta.url)))
  const driverRan = join(checkout, 'driver-ran')
  await writeFile(join(checkout, 'chromedriver'), '#!/bin/sh\ntouch "$DRIVER_RAN"\n', { mode: 0o700 })

  await assert.rejects(run(process.execPath, [script, '--url', 'http://127.0.0.1:1/assemblyp1'], {
    env: { ...process.env, CHROME_BIN: '/dev/null', DRIVER_RAN: driverRan, PATH: checkout + ':' + process.env.PATH },
    timeout: 7000,
  }), (error) => {
    assert.equal(error.code, 1)
    assert.match(error.stderr, /npm ci --prefix slides/)
    return true
  })
  await assert.rejects(readFile(driverRan), { code: 'ENOENT' })
})

async function runWithFakeDriver(t, sessionStatus) {
  const bin = await mkdtemp(join(tmpdir(), 'assemblyp1-driver-fixture-'))
  t.after(() => rm(bin, { recursive: true, force: true }))
  const pidFile = join(bin, 'pid')
  const preview = 'http://127.0.0.1:3030/dev/assembly/'
  const socket = 'ws://127.0.0.1:3030/dev/assembly/'
  const events = [
    { method: 'Network.webSocketCreated', params: { requestId: '1', url: socket } },
    { method: 'Network.webSocketHandshakeResponseReceived', params: {
      requestId: '1', response: { status: 101, headers: { 'Sec-WebSocket-Protocol': 'vite-hmr' } },
    } },
    { method: 'Network.webSocketFrameReceived', params: {
      requestId: '1', response: { opcode: 1, payloadData: '{"type":"connected"}' },
    } },
  ].map(message => ({ message: JSON.stringify({ message }) }))

  await writeFile(join(bin, 'chromedriver'), '#!' + process.execPath + '\n' + `
    const { writeFileSync } = require('node:fs')
    const { createServer } = require('node:http')
    writeFileSync(${JSON.stringify(pidFile)}, String(process.pid))
    process.on('SIGTERM', () => {})
    setTimeout(() => process.exit(), 12000).unref()
    const responses = {
      'POST /session': { sessionId: 'fixture' },
      // The audience DOM probe returns null when the active slide is visible.
      'POST /session/fixture/execute/sync': null,
      'POST /session/fixture/se/log': ${JSON.stringify(events)},
    }
    const server = createServer((req, res) => {
      if (req.url === '/session' && ${sessionStatus} !== 200) {
        res.writeHead(${sessionStatus}, { 'Content-Type': 'text/html' }).end('Unavailable')
        return
      }
      const value = responses[req.method + ' ' + req.url] ?? null
      res.writeHead(200, { 'Content-Type': 'application/json' }).end(JSON.stringify({ value }))
    })
    server.listen(0, '127.0.0.1', () => {
      console.log('ChromeDriver was started successfully on port ' + server.address().port + '.')
    })
  `, { mode: 0o700 })
  const result = await run(process.execPath,
    [acceptance, '--preview-url', preview, '--preview-audience-only'], {
      env: { ...process.env, CHROME_BIN: '/dev/null', PATH: bin + ':' + process.env.PATH },
      timeout: 7000,
      killSignal: 'SIGKILL',
    }).catch(error => error)
  const pid = Number(await readFile(pidFile, 'utf8'))
  assert.throws(() => process.kill(pid, 0), { code: 'ESRCH' },
    'the checker exited without reaping its ChromeDriver')
  return result
}

test('finishes a successful browser check when ChromeDriver ignores SIGTERM', async (t) => {
  const result = await runWithFakeDriver(t, 200)
  assert.equal(result.code, undefined, result.stderr)
  assert.match(result.stdout, /== summary: 2 passed, 0 failed ==/)
})

test('reports a non-JSON ChromeDriver gateway error and reaps the driver', async (t) => {
  const result = await runWithFakeDriver(t, 503)
  assert.equal(result.code, 1, result.stderr)
  assert.match(result.stderr, /POST \/session: ChromeDriver returned HTTP 503/)
})
