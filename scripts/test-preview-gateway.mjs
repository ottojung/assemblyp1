import assert from 'node:assert/strict'
import { execFile } from 'node:child_process'
import { createHash } from 'node:crypto'
import { lookup } from 'node:dns'
import { createServer, request } from 'node:http'
import { fileURLToPath } from 'node:url'
import { promisify } from 'node:util'

const upstream = new URL(process.argv[2])
const acceptance = fileURLToPath(new URL('./acceptance-pages.mjs', import.meta.url))
const run = promisify(execFile)

// Preserve HTTP, including navigation POSTs. The socket fixture can reject
// the upgrade or complete it without forwarding Vite's greeting.
let navigationWrites = 0
let acceptWithoutFrames = false
const idleSockets = new Set()
const gateway = createServer((req, res) => {
  if (req.method === 'POST' && /\/@server-(reactive|ref)\/nav(?:\?|$)/.test(req.url)) {
    navigationWrites += 1
  }
  const forwarded = request(upstream, {
    // Keep IPv6 loopback eligible on machines with no other IPv6 address.
    lookup: (hostname, options, callback) => lookup(hostname, { ...options, hints: 0 }, callback),
    method: req.method,
    path: req.url,
    headers: { ...req.headers, host: upstream.host },
  }, response => {
    res.writeHead(response.statusCode, response.headers)
    response.pipe(res)
  })
  forwarded.on('error', () => res.writeHead(502).end())
  req.pipe(forwarded)
})
gateway.on('upgrade', (req, socket) => {
  if (!acceptWithoutFrames) {
    socket.end('HTTP/1.1 503 Service Unavailable\r\nConnection: close\r\nContent-Length: 0\r\n\r\n')
    return
  }
  const accept = createHash('sha1')
    .update(req.headers['sec-websocket-key'] + '258EAFA5-E914-47DA-95CA-C5AB0DC85B11')
    .digest('base64')
  socket.write([
    'HTTP/1.1 101 Switching Protocols',
    'Connection: Upgrade',
    'Upgrade: websocket',
    'Sec-WebSocket-Accept: ' + accept,
    'Sec-WebSocket-Protocol: vite-hmr',
    '', '',
  ].join('\r\n'))
  // Keep the upgraded connection open without relaying any Vite frames.
  idleSockets.add(socket)
  socket.on('end', () => socket.destroy())
  socket.on('error', () => socket.destroy())
  socket.on('close', () => idleSockets.delete(socket))
  socket.resume()
})
await new Promise((resolve, reject) => {
  gateway.once('error', reject)
  gateway.listen(0, '127.0.0.1', resolve)
})

const previewUrl = 'http://127.0.0.1:' + gateway.address().port + upstream.pathname
try {
  await assert.rejects(run(process.execPath, [acceptance, '--preview-url', previewUrl],
    { timeout: 90000 }), error => {
    const output = error.stdout + '\n' + error.stderr
    assert.equal(error.code, 1, output)
    assert.match(output, /FAIL  preview: audience receives the Vite HMR greeting through the preview base/, output)
    assert.match(output, /PASS  preview: audience follows the presenter to slide 2/, output)
    assert.match(output, /PASS  preview: audience follows the presenter to slide 1/, output)
    assert.match(output, /== summary: \d+ passed, 1 failed ==/, output)
    return true
  }, 'the checker accepted a preview whose gateway refused WebSocket upgrades')
  console.log('Preview acceptance rejected the HTTP-only gateway even though the audience followed the presenter.')
  assert.ok(navigationWrites > 0, 'the full check should generate navigation POSTs')
  navigationWrites = 0

  for (const idleUpgrade of [false, true]) {
    acceptWithoutFrames = idleUpgrade
    const condition = idleUpgrade ? 'an idle upgraded socket' : 'a refused upgrade'
    await assert.rejects(run(process.execPath,
      [acceptance, '--preview-url', previewUrl, '--preview-audience-only'], { timeout: 60000 }), error => {
      const output = error.stdout + '\n' + error.stderr
      assert.equal(error.code, 1, output)
      assert.match(output, /PASS  preview: audience renders a slide/, output)
      assert.match(output, /FAIL  preview: audience receives the Vite HMR greeting through the preview base/, output)
      if (idleUpgrade) assert.match(output, /"status":101,"protocol":"vite-hmr"/, output)
      assert.match(output, /== summary: 1 passed, 1 failed ==/, output)
      return true
    }, 'the audience-only checker accepted ' + condition)
    assert.equal(navigationWrites, 0, 'the audience-only check sent navigation POSTs')
    console.log('Audience-only acceptance rejected ' + condition + ' without sending navigation POSTs.')
  }
} finally {
  for (const socket of idleSockets) socket.destroy()
  await new Promise(resolve => gateway.close(resolve))
}
