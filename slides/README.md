# AssemblyP1 presentations (Slidev)

Two independent [Slidev](https://sli.dev) decks that share one GitHub Pages
site:

- **programmers.md** — reconstruction, exact likelihood, the same-length counterexample, and the unified comparison of length regimes (the complete-support bridging lemma and unified recovery theorem).
- **biologists.md** — an interactive tour of the known-length sequencing model, historical question, finite counterexample, identifiability, and noise. The animations use Manim-web, Vue, SVG and CSS; no videos or generated animation assets are committed.
- **programmers-research-notes.md** — supporting historical speaker notes, not a separate scientific answer.
- **portal/** — the landing page linking both audiences and the current paper.

This project replaces the former Beamer toolchain. The LaTeX white paper under
[`../paper/`](../paper/) is unrelated and remains in place.

## Requirements

- Node.js `>= 22.12` (pinned in `package.json`; CI uses Node 22).
- `npm`.

## Owner-facing live development

This is the **default workflow for collaborative presentation editing**,
agreed with the owner on December 6, 2026. The development preview is
separate from the canonical GitHub Pages production site.

- Development host: `marceline-dev` (Remote Desktop Commander).
- Shared source checkout: `/workspace/assemblyp1-live`. Check the current
  branch before editing.
- Live biologists' deck: <https://vau.place/dev/assembly/>.
- Services directory: <https://vau.place/dev/>.
- Access: existing Gunter Nginx HTTPS and Basic authentication; never put
  credentials in repository files, command logs, or chat.

Slidev watches the actual Markdown, Vue, SVG, and JavaScript sources.
The local gateway and reverse SSH tunnel forward HTTP and WebSocket
connections to Gunter. The owner can keep the live presentation open and
see edits automatically without a production build or manual refresh.

### Iteration and integration

1. Check `git status --short` and the current branch in the live checkout.
   Preserve outstanding edits; coordinate with anyone using the checkout.
   If clean, safely incorporate relevant upstream changes before editing.
2. Confirm that the live preview is available. Make the requested changes
   directly in `/workspace/assemblyp1-live/slides/`, not in a different
   worktree. Check the rendered slide and relevant interactions locally,
   including animation timing and the mathematical model where applicable.
3. Iterate with the owner using the live URL. Do not trigger production CI
   merely to show each intermediate edit. Keep useful edits even if the
   session ends before approval.
4. When the owner approves the batch, run `npm run check:bio` for the
   biologists' model, the format/math checks, and the appropriate production
   build (normally `npm run build`). Commit and push a reviewable branch,
   integrate through the normal PR workflow, and let CI deploy the final
   production presentation. Do not reset or overwrite the live worktree
   to synchronize it while it contains uncommitted work.

### Restoring the preview

Marceline runs the Slidev server, gateway, and reconnecting SSH tunnel as
s6 services. Check the supervised processes and the local HTTP endpoints.

```sh
for service in assembly-preview-server dev-gateway dev-gateway-tunnel; do
  s6-svstat "/run/service/$service"
done
curl --fail --silent --show-error --output /dev/null http://127.0.0.1:3030/dev/assembly/
curl --fail --silent --show-error --output /dev/null http://127.0.0.1:3031/dev/assembly/
```

Port 3030 serves Slidev directly. Port 3031 serves the local gateway route.
An unauthenticated request to the public URL should receive HTTP 401.
Use the local HTTP checks to verify upstream health. If a service is down,
bring it up with `s6-svc -u` and its `/run/service/` path.

A running Slidev process can serve cached HTML after its dependencies have
been moved by Janise. If the browser shows a blank page or the audience tab
fails to start, check whether
`/workspace/assemblyp1-live/slides/node_modules/.bin/slidev` still exists.
The same missing dependency causes status 127 on restart.

If `node_modules/JANISE_NOTISE.md` points to an intact dependency tree that
matches the current lockfile, move the notice-only directory aside and restore
the tree from the recorded path. Otherwise reinstall with `npm ci` in the
live checkout. Restart the running Slidev process so it uses the restored
files, or bring it up if it is down.

If all three services exit with status 127, inspect the launcher as well as
the Slidev checkout. A missing `/workspace/config-server-assembly-preview/scripts/dev-gateway/client.sh`
prevents the server, gateway, and tunnel from starting. Their logs are
`server.log`, `gateway.log`, and `tunnel.log` under
`~/.local/state/assembly-preview/`.

When a checkout contains Janise notices, check the recorded bin paths before
rebuilding. If the bin entries are gone, preserve the remaining directories
under new names so any local edits and notices are available for inspection.
Re-create the missing checkouts from their corresponding Git remotes at the
last known good revisions. If the rehearsal revision is unavailable, use the
published AssemblyP1 `main` revision and record that choice. Run `npm ci` in
the restored `slides/` directory. Before starting the services, confirm the
live deck, Slidev executable, and config-server launcher all exist at their
expected paths.

```sh
# After restoring node_modules, for a running service
s6-svc -t /run/service/assembly-preview-server
# Bring up the full stack after restoring both checkouts
for service in assembly-preview-server dev-gateway dev-gateway-tunnel; do
  s6-svc -u "/run/service/$service"
done
```

During a rehearsal, check that the audience view renders and connects through
the gateway using the receive-only browser check.

```sh
node scripts/acceptance-pages.mjs \
  --preview-url http://127.0.0.1:3031/dev/assembly/ --preview-audience-only
```

The full check opens a presenter and changes the shared slide. Use it when the
live rehearsal is idle or on an isolated preview. Run it from an up-to-date
AssemblyP1 checkout on Marceline with the locked slide dependencies installed.
Point it at the source served by Slidev to verify the notes used for rehearsal.

```sh
node scripts/acceptance-pages.mjs \
  --preview-url http://127.0.0.1:3031/dev/assembly/ \
  --preview-deck /workspace/assemblyp1-live/slides/biologists.md
```

The services run the gateway scripts in
`/workspace/config-server-assembly-preview`, a checkout of
`git@vau.place:config-server.git`. The scripts' `status` command reports
processes launched by the standalone launcher. Use `s6-svstat` to check
the supervised services on Marceline. Coordinate with the owner before
deploying changes to Gunter's gateway configuration.

The existing gateway route currently serves **biologists.md**. For
programmer-deck live review, arrange an additional named service in the
same gateway with its own port and matching Slidev base path; do not
silently replace the biologists' route or claim a second URL is already
active. The config-server `scripts/dev-gateway/README.md` describes
registration without a Gunter redeployment. Local-only development and
static build preview remain useful for independent testing, not as a
substitute for the owner's live review.

## Local development

```sh
cd slides
npm ci

# Live-reload one deck at a time:
npm run dev:programmers
npm run dev:biologists
```

`npm ci` installs exactly the versions recorded in `package-lock.json`. Use
`npm ci` (not `npm install`) for reproducible installs; only run
`npm install` when you intentionally change `package.json`.

To run the pull request check for the rehearsal subpath, start an isolated
biologists' preview and run browser acceptance against it. Use matching
Chromium and ChromeDriver versions.

```sh
# From the repository root, in separate terminals:
(cd slides && ./node_modules/.bin/slidev biologists.md --base /dev/assembly/ --port 3030)
node scripts/acceptance-pages.mjs --preview-url http://localhost:3030/dev/assembly/
```

The browser checks the first two presenter notes against this checkout's
`slides/biologists.md` as it steps forward and back, and verifies that the
audience tab renders the active slide in both directions. It requires Vite's initial
`connected` message on a WebSocket at the preview URL so the check covers
the gateway as well as Slidev. When the server uses another checkout,
pass its deck Markdown path with `--preview-deck`.
The test sets the audience tab to receive only, matching the gateway's
behavior when the presenter is controlling the rehearsal.
CI also runs `node scripts/test-preview-gateway.mjs http://localhost:3030/dev/assembly/`
against the isolated preview. The fixture checks that acceptance fails if
the gateway refuses the WebSocket upgrade, upgrades without delivering a
greeting, or serves a hidden slide while the navigation state and WebSocket
are working.

## Build

```sh
cd slides
npm run build
```

`npm run build` cleans `dist/` once, then:

1. runs source-format, math-delimiter, and biologists’ model checks (`check:format`, `check:math`, `check:bio`),
2. builds `programmers.md` to `dist/programmers/` at base `/assemblyp1/programmers/`,
3. builds `biologists.md` to `dist/biologists/` at base `/assemblyp1/biologists/`,
4. copies `portal/` to `dist/` (the site root),
5. runs `npm run validate` to check that the portal and both decks exist, use
   the expected base paths, and reference only assets that were actually
   produced.

Individual steps are available as `npm run build:programmers`,
`npm run build:biologists`, `npm run build:portal`, `npm run clean`, and
`npm run validate`.

Both decks use regular Markdown rather than raw HTML layout containers, so
emphasis and KaTeX render correctly.

The biologists' production deck includes speaker notes in
[public presenter mode](https://ottojung.github.io/assemblyp1/biologists/#/presenter/1).
The programmers' deck uses Slidev's `--without-notes` flag.

## Preview the built site

The built site assumes it is served under the `/assemblyp1/` prefix, matching
the GitHub Pages project URL. Use the bundled static server:

```sh
cd slides
npm run preview
# portal:      http://localhost:4173/assemblyp1/
# programmers: http://localhost:4173/assemblyp1/programmers/
# biologists:  http://localhost:4173/assemblyp1/biologists/
```

Both decks use Slidev's `routerMode: hash`, so direct slide links such as
`/assemblyp1/programmers/#/5` survive a hard refresh on GitHub Pages without a
server rewrite.

## Deployment

`.github/workflows/pages.yml` builds the site and deploys `slides/dist` with the
official `configure-pages` / `upload-pages-artifact` / `deploy-pages` actions:

- pull requests build and browser-test the static site without deploying;
- pushes to `main` and manual runs of the **Documents** workflow on `main`
  deploy to GitHub Pages after the verified paper build and release publication;
- the same-run paper PDF, LaTeX source ZIP, and build record are deployed
  together and linked from the portal. GitHub Release downloads remain available.

Before uploading the assembled Pages artifact, CI verifies the checksum
manifest against the locally served build and runs Chromium acceptance.
The browser follows the portal link to the biologists’ presenter view and checks
that each slide visibly renders the complete speaker note from its source
Markdown while navigating through the whole deck in both directions. It also
checks that the second note survives reloading its presenter URL.
On deployment builds it checks the served PDF and ZIP against the Documents
job's checksums and verifies that the record names the commit being deployed.
After deployment, CI repeats the revision and checksum checks against the
public Pages endpoint and compares the public record and every static file
to the exact build artifacts from that run. This includes the portal, deck
entry pages, generated bundles, and files copied from public directories.
The build uploads the checksum manifest as a workflow artifact
named for the same build attempt as the Pages artifact. The deployment
downloads that manifest and verifies the actual uploaded archive against it
and the paper artifact before deploying. The same check runs on a deploy-only
rerun. Public verification retries while the deployment propagates.

To run the suite after the slide build, install Chromium and matching
ChromeDriver, then run `node scripts/acceptance-pages.mjs` from the repository
root. For a local full-site check, unpack the Documents workflow artifact,
copy `main.pdf` to `slides/dist/assemblyp1-white-paper.pdf` and copy
`assemblyp1-arxiv-source.zip` and `assemblyp1-white-paper.json` into
`slides/dist/`. Pass `--require-paper`.
Use `--url` from a checkout of the deployed revision to check the live site
and `--expected-commit` to pin the expected source revision. Add `--paper-only`
with `--url` to check the PDF, LaTeX ZIP, and build record without running
Chromium.

GitHub Pages must use **GitHub Actions** as its source (Settings → Pages →
Build and deployment → Source). The workflow asks `configure-pages` to enable
this automatically, but a repository admin may need to confirm the setting the
first time.

## Layout

```text
slides/
  package.json          pinned dependencies and build scripts
  package-lock.json     reproducible npm ci lockfile
  vite.config.ts        disables CSS minification (see comment)
  programmers.md        programmers' deck entry
  biologists.md         biologists' deck entry
  components/           shared Slidev/Vue components
  portal/index.html     landing page (finished left/right portal)
  scripts/              portal assembly, validation, static preview
  dist/                 generated site (git-ignored)
```

## Coordination contract

Other issues can rely on these stable paths:

- build root: `slides/`
- deck entries: `slides/programmers.md`, `slides/biologists.md`
- published entry points: `/assemblyp1/`, `/assemblyp1/programmers/`,
  `/assemblyp1/biologists/`
- Pages artifact: `slides/dist`

Content owners edit only their own Markdown entry (and, if needed, shared
components); infrastructure changes to `package.json`, the lockfile, the
workflows, or `scripts/` belong to the infrastructure issue.

## Biologists’ animations

The Bio*.vue components and lib/assembly-model.mjs implement interactive,
reproducible demonstrations. Click the visible controls to reveal reads,
or change noise. The biologists’ talk is restricted to the known-length
statistical question, without algorithmic details.
Run npm run check:bio to check the underlying read counts, exact witness,
repetition ambiguity, and noisy distributions. Add new visualizations as
source components; keep generated media out of Git.

The circular sampling (clean and noisy) scenes use pinned
[manim-web](https://github.com/maloyan/manim-web) 0.42.0. The scene source
is in lib/manim-sequencing.mjs; Vue controls and the shared simulation model
remain authoritative. WebGL scenes load lazily and dispose on unmount;
SVG is retained as a fallback if WebGL or the scene fails. The overlap
scene uses SVG transitions to extract three reads from a cloud and align
them; the repeat scene shows two possible local flank pairings. The other
scenes remain Vue/SVG. No video rendering or external CDN is required.

Playback timings live in `lib/bio-pacing.mjs`. The active slide starts
after a reading pause; sequencing keeps sampling, and the step-based demos
repeat after a longer hold on the conclusion. Pause stops future steps (the
current motion can finish), and manual steps stop autoplay. Leaving the slide
stops the timer, revisiting it resumes, and reduced-motion users start paused.
The eight-base sequencing source is shared by both sequencing scenes and the
model introduction. A pending sample is recorded only when the complete read
lands (after the reported substitutions in the noisy scene); both Manim and
SVG completion events drive the same arrival transition. The sequencing
history retains only the latest twelve completed reads and a total count.
