import assert from 'node:assert/strict'
import { execFile } from 'node:child_process'
import { createHash } from 'node:crypto'
import { createServer } from 'node:http'
import { test } from 'node:test'
import { fileURLToPath } from 'node:url'
import { promisify } from 'node:util'

const run = promisify(execFile)
const acceptance = fileURLToPath(new URL('./acceptance-pages.mjs', import.meta.url))
const sha256 = (body) => createHash('sha256').update(body).digest('hex')
const site = {
  'index.html': ['/assemblyp1/', 'text/html', '<h1>Portal</h1>'],
  'programmers/index.html': ['/assemblyp1/programmers/', 'text/html', '<h1>Programmers</h1>'],
  'biologists/index.html': ['/assemblyp1/biologists/', 'text/html', '<h1>Biologists</h1>'],
  'programmers/assets/index.js': ['/assemblyp1/programmers/assets/index.js', 'text/javascript', 'export const deck = 1'],
  'programmers/assets/index.css': ['/assemblyp1/programmers/assets/index.css', 'text/css', 'body { color: black }'],
  'biologists/assets/index.js': ['/assemblyp1/biologists/assets/index.js', 'application/javascript', 'export const deck = 2'],
  'biologists/assets/index.css': ['/assemblyp1/biologists/assets/index.css', 'text/css', 'body { color: blue }'],
  'biologists/assets/lazy-slide.js': ['/assemblyp1/biologists/assets/lazy-slide.js', 'text/javascript', 'export const note = "Updated"'],
}
const pdf = Buffer.from('%PDF-1.7\n%%EOF\n')
const zip = Buffer.from([0x50, 0x4b, 0x03, 0x04])
const downloads = [
  ['/assemblyp1/assemblyp1-white-paper.pdf', 'application/pdf', pdf],
  ['/assemblyp1/assemblyp1-arxiv-source.zip', 'application/zip', zip],
  ['/assemblyp1/assemblyp1-white-paper.json', 'application/json', JSON.stringify({
    commit: 'a'.repeat(40), sha256: sha256(pdf), source_zip_sha256: sha256(zip),
  })],
]
const manifest = Object.entries(site).map(([file, [, , body]]) => `${sha256(body)}  ${file}`).join('\n')

async function withSite(t, change) {
  const files = new Map([...Object.values(site), ...downloads].map(([path, type, body]) => [path, { type, body }]))
  change?.(files)
  const server = createServer((req, res) => {
    const file = files.get(new URL(req.url, 'http://localhost').pathname)
    if (!file) {
      res.writeHead(404).end()
      return
    }
    res.writeHead(200, { 'Content-Type': file.type }).end(file.body)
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

test('accepts the published paper, entry pages and deck bundles from the build', async (t) => {
  const result = await checkSite(await withSite(t))
  assert.match(result.stdout, /deck bundles match the Pages artifact.*8 files/)
  assert.match(result.stdout, /acceptance: ALL PASS/)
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
    assert.match(error.stderr, /for all three HTML pages and JavaScript and CSS for both decks/)
    return true
  })
})
