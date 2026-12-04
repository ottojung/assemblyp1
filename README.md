# assemblyp1

**Current paper:** [Paper v1.6.6](https://github.com/ottojung/assemblyp1/releases/tag/paper-v1.6.6) is the current versioned publication. All AssemblyP1 agents have been stopped and all related Antonina board issues closed. The sharp primitive-P2 separation, reverse-complement-class results, and new historical support-feasibility theorem are **paper-level mathematical theorems, not yet Lean-formalized**; historical physical-molecule transfer and bridging-threshold questions remain open. See [verification status](docs/verification.md) and [research closeout / deferred next steps](docs/research-closeout-2026-11-02.md).

AssemblyP1 studies the mathematical properties of genome likelihood, beginning
with the bridging question of Shomorony et al. (2016). Bridging does not
generally guarantee maximum-likelihood recovery: we give counterexamples
even at known length with oriented reads and complete observations.
An additional restriction restores uniqueness: if candidates of the supplied
true length contain exactly the observed read types, any feasible candidate
is the truth up to rotation. The paper also studies unrestricted likelihood,
population identifiability, and finite-sample recovery. Population likelihood
removes sampling fluctuations to investigate whether finite likelihood
failures persist at the level of the exact read distribution.

The operational starting point is reconstruction: short reads overlap,
a graph records those overlaps, and repeats can produce competing paths.
Under coverage and repeat-bridging conditions, the 2016 Not-So-Greedy
algorithm reconstructs a genome by building and pruning a sparse
*read-overlap* graph, then finding a unique Eulerian spelling.

The project proves positive results about complete-spectrum rigidity and
population maximum-likelihood uniqueness, as well as exact finite-sample
examples where a competitor has higher likelihood. It includes Lean proofs,
an explanatory whitepaper, and two audience-specific presentations.

**Download the [latest white paper (PDF)](https://github.com/ottojung/assemblyp1/releases/download/whitepaper-latest/assemblyp1-white-paper.pdf)** for the full mathematical study,
or the [standalone arXiv-ready LaTeX archive](https://github.com/ottojung/assemblyp1/releases/download/whitepaper-latest/assemblyp1-arxiv-source.zip).
Both are automatically updated from successful document builds on main.

**Start with the [programmers' presentation](slides/programmers.md)** for a
worked graph construction and Not-So-Greedy.

See:

- [`docs/open-problem.md`](docs/open-problem.md) — source and informal statement;
- [`docs/formalization-plan.md`](docs/formalization-plan.md) — staged formalization plan;
- [`docs/research-orchestration.md`](docs/research-orchestration.md) — multi-agent research/proof loop;
- [`docs/skills/README.md`](docs/skills/README.md) — operational AI research skills;
- [`AssemblyP1/OpenProblem.lean`](AssemblyP1/OpenProblem.lean) — current formal theorem schema;
- [`docs/bbt-eulerian-cycle-89.md`](docs/bbt-eulerian-cycle-89.md) — the external `thm:BBT` input (issue #89) in its source shape: uniqueness of the Eulerian cycle of the condensed `K`-mer graph;
- [`docs/intent-records/`](docs/intent-records/) — durable project intent.

## Historical research workflow (inactive)

Substantial research work is organized as a durable graph of narrow questions. The orchestrator distributed source research, model auditing, positive proof search, counterexample search, and Lean formalization to independent workers, and reconciled their exact propositions and evidence before integration. Source facts, conjectures, computational evidence, paper proofs, and kernel-checked Lean results remain explicitly distinct.

Historical process documentation: [`docs/skills/research-orchestrator.md`](docs/skills/research-orchestrator.md).

## Licensing and citation

The Lean source, scripts and build automation are free software under
[GNU GPL version 3 or later](LICENSE). Current original manuscript prose
and presentation content are offered under
[Creative Commons Attribution-ShareAlike 4.0 International](LICENSE.paper).
Previous CC BY grants remain valid for material already released under them;
third-party material retains its original rights.

For references, use [CITATION.cff](CITATION.cff). Stable signed publication
tags of the form paper-vX.Y.Z trigger a versioned GitHub Release
containing a PDF of that exact source revision. The whitepaper-latest
download continues to follow the tested main branch. The source and
verification index are bundled with the versioned Git tag.

## Build

```sh
lake build
```

The repository commits `lake-manifest.json` and pins matching Lean and Mathlib `v4.34.0` releases. Run `lake update` only when intentionally changing or regenerating dependency pins.

## Presentations

Two audience-specific [Slidev](https://sli.dev) decks — one for programmers, one
for biologists — live under [`slides/`](slides/) and are published together to
GitHub Pages. See [`slides/README.md`](slides/README.md) for local development,
`npm ci`/`npm run build`, validation, and deployment instructions.

```sh
cd slides
npm ci
npm run build
```

The LaTeX white paper under [`paper/`](paper/) is built by CI and published both as a workflow artifact and as a stable [downloadable PDF](https://github.com/ottojung/assemblyp1/releases/download/whitepaper-latest/assemblyp1-white-paper.pdf).
