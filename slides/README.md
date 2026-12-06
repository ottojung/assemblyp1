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

## Build

```sh
cd slides
npm run build
```

`npm run build` cleans `dist/` once, then:

1. runs source-format and math-delimiter checks (`check:format`, `check:math`),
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

Speaker notes are excluded from the public build with Slidev's
`--without-notes` flag.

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

- pull requests build and validate the static site but do not deploy;
- pushes to `main` and manual runs of the **Documents** workflow on `main`
  deploy to GitHub Pages after the verified paper build and release publication;
- the same-run PDF artifact is copied to `slides/dist/assemblyp1-white-paper.pdf`
  so the portal opens it in the browser. GitHub Release downloads remain available.

For local preview of the PDF link, build the paper and copy
`paper/main.pdf` to `slides/dist/assemblyp1-white-paper.pdf` after the slide build.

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
