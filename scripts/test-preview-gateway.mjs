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

// Preserve HTTP, including navigation POSTs, unless testing a hidden slide.
let navigationWrites = 0
let socketMode = 'refuse'
let hideSlide = false
let outdatedViteDependency = false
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
    headers: { ...req.headers, host: upstream.host, ...(hideSlide && { 'accept-encoding': 'identity' }) },
  }, response => {
    if (response.statusCode === 504 && response.statusMessage === 'Outdated Optimize Dep') {
      outdatedViteDependency = true
    }
    if (hideSlide && response.statusCode === 200 && response.headers['content-type']?.startsWith('text/html')) {
      let html = ''
      response.setEncoding('utf8')
      response.on('data', chunk => { html += chunk })
      response.on('end', () => {
        const hidden = html.replace('</head>', '<style>#slide-content { display: none !important }</style></head>')
        res.writeHead(200, { 'Content-Type': response.headers['content-type'] }).end(hidden)
      })
      return
    }
    res.writeHead(response.statusCode, response.headers)
    response.pipe(res)
  })
  forwarded.on('error', () => res.writeHead(502).end())
  req.pipe(forwarded)
})
gateway.on('upgrade', (req, socket) => {
  if (socketMode === 'refuse') {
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
  if (socketMode === 'greet') {
    const greeting = Buffer.from('{"type":"connected"}')
    socket.write(Buffer.concat([Buffer.from([0x81, greeting.length]), greeting]))
  }
  // Keep the upgraded connection open until the browser leaves.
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

async function runThroughGateway(args, timeout) {
  const runBrowser = () => run(process.execPath, [acceptance, '--preview-url', previewUrl, ...args], { timeout })
  outdatedViteDependency = false
  try {
    return await runBrowser()
  } catch (error) {
    // Cold Vite can invalidate a module URL while optimizing another import.
    // With HMR intentionally unavailable, start one fresh browser to fetch the new URL.
    if (!outdatedViteDependency || !/FAIL  preview: audience .*audience has no active slide/.test(error.stdout)) {
      throw error
    }
    console.log('Retrying the gateway check after Vite replaced an optimized dependency.')
    return runBrowser()
  }
}

try {
  await assert.rejects(runThroughGateway([], 90000), error => {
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
    socketMode = idleUpgrade ? 'idle' : 'refuse'
    const condition = idleUpgrade ? 'an idle upgraded socket' : 'a refused upgrade'
    await assert.rejects(runThroughGateway(['--preview-audience-only'], 60000), error => {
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

  socketMode = 'greet'
  hideSlide = true
  await assert.rejects(runThroughGateway(['--preview-audience-only'], 60000), error => {
    const output = error.stdout + '\n' + error.stderr
    assert.equal(error.code, 1, output)
    assert.match(output, /FAIL  preview: audience renders a slide.*audience slide 1 has no visible content/, output)
    assert.match(output, /== summary: 0 passed, 1 failed ==/, output)
    return true
  }, 'the audience-only checker accepted a hidden slide with working navigation state and HMR')
  assert.equal(navigationWrites, 0, 'the hidden-slide check sent navigation POSTs')
  console.log('Audience-only acceptance rejected a hidden slide without sending navigation POSTs.')
} finally {
  for (const socket of idleSockets) socket.destroy()
  await new Promise(resolve => gateway.close(resolve))
}
