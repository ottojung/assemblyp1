# AssemblyP1 white paper

**The Most Likely Genome** begins with an affirmative answer to the
2016 bridging question for oriented circular genomes of supplied length
whose complete read support equals the observed support, whenever such a
candidate exists. A new feasibility theorem derives truth candidacy from
historical bridging. Positive circulation rigidity and unique spelling
then explain why the conclusion holds for both exact and
fixed-size surrogate likelihoods. Known length alone does not suffice:
the paper gives explicit oriented same-length counterexamples as well as
historical reverse-complement and variable-length witnesses.

The subsequent study asks how to obtain statistical guarantees from
genome structure rather than conditions on the realized sample.
Population identifiability distinguishes intrinsic ambiguity from
sampling fluctuation; separation of read laws leads to finite-read
recovery bounds, while unrestricted candidate lengths can cause
asymptotic failure and non-attainment. The paper also gives a
rational-potential optimality certificate, Graver-basis rigidity
criteria, and a length-prior MAP consistency result.

The main text develops the algorithms, models, and proofs; the
appendices distinguish historical source assumptions and levels of
verification. A full [claim-to-proof index](../docs/verification.md)
lives outside the paper.

## Download

The current white paper is available as a
[PDF download](https://github.com/ottojung/assemblyp1/releases/download/whitepaper-latest/assemblyp1-white-paper.pdf).
The corresponding [arXiv-ready LaTeX source ZIP](https://github.com/ottojung/assemblyp1/releases/download/whitepaper-latest/assemblyp1-arxiv-source.zip)
contains only manuscript inputs, with main.tex at the archive root.
After each successful main build, the Documents workflow updates both
assets in the whitepaper-latest GitHub Release. Pull requests build and
validate without publishing.

## Citation and archival revisions

Current manuscript and presentation revisions are offered under
[CC BY-SA 4.0 International](../LICENSE.paper). Earlier CC BY grants remain
irrevocable for material previously released under them; see LICENSE.paper.
Code and build scripts remain [GPL-3.0-or-later](../LICENSE). Metadata for citation is in
[CITATION.cff](../CITATION.cff). The moving whitepaper-latest release is
not an immutable citation. Each signed paper-vX.Y.Z tag builds and
publishes its own versioned PDF with the complete corresponding source
available from that Git tag.

The main manuscript keeps the proofs and principal theorem statements.
Lengthy provenance notes are preserved under paper/technical-notes/
and in the source-level [verification index](../docs/verification.md).
These notes are not substitute premises for any theorem.

## arXiv submission

The upload does not require Git, Guix, Lean, Mathlib, or any generated
build-identity file. From the repository root, prepare the ZIP with:

    python3 paper/package-arxiv.py

Upload paper/assemblyp1-arxiv-source.zip to arXiv and select pdfLaTeX.
arXiv handles the bibliography with Biber directly from references.bib;
do not upload a generated PDF, auxiliary files, or a local Biber .bbl.
The first page declares CC BY-SA 4.0.

To compile a downloaded ZIP locally, extract it into a directory and run
latexmk -pdf main.tex there (with pdfLaTeX and Biber installed).

## Local repository build

The repository build uses a small TeX dependency set with Guix:

```sh
sh paper/build.sh
```

This builds a local Guix profile from [`manifest.scm`](manifest.scm) inside
`paper/.guix-profile/` (ignored by git, so no writable per-user Guix profile is
needed) and runs `latexmk` (pdflatex + biber), producing `main.pdf`. The
equivalent manual command, if your Guix supports ephemeral shells directly, is:

```sh
guix shell -m manifest.scm -- latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```

The TeX dependencies are only `texlive-scheme-basic`, `latexmk`, `biblatex`,
`biber`, `amsmath`, `amsfonts`, `amscls`, `geometry`, `hyperref`, `booktabs`,
`microtype`, `enumitem`, `xcolor`, `pgf`, and `lm` (scalable fonts). Generated
files are ignored by [`.gitignore`](.gitignore); the PDF is a build artifact
rather than a committed binary.

## Layout

```text
paper/
  main.tex                 title, abstract, includes, bibliography
  preamble.tex             packages, theorem environments, status macros
  references.bib           bibliography
  sections/
    01-introduction.tex    genomes, reads, bridging, the ML question, contributions
    02-model.tex           notation, sequencing model, I_s, likelihoods, schemas
    03-open-question.tex   the mathematical question and its ingredients
    04-finite-results.tex  rigidity theorem and finite reweighting counterexamples
    05-population.tex      population ML and the uniqueness theorem
    06-discussion.tex       synthesis, open problems, conclusion
    a-modeling-choices.tex deliberate explanations of modeling decisions
    b-epistemic-ledger.tex compact claim-status summary
    c-reproduction.tex     build and verification-index pointer
    d-referents-audit.tex      condensed source-referent audit
    e-decision-bounds.tex      auxiliary decision-theory estimates
    f-molecular-flow.tex      source-faithful reverse-complement and flow variants
  technical-notes/            full preserved modeling, source and flow audits
  manifest.scm             Guix TeX dependencies for local builds
  build.sh                 local PDF build
  package-arxiv.py         assemble and validate standalone arXiv source ZIP
```

## Relationship to repository research

Theorems, counterexamples, and their epistemic status follow the repository's
research notes and verification artifacts (Lean modules under `../AssemblyP1/`
and exact-rational scripts under `../scripts/`). For each kernel-checked witness, the exact module and theorem are recorded
in the [verification index](../docs/verification.md), rather than
repeated in Appendix B. Source-supported statements, independent finite
computations, and formal results have distinct evidence labels. Reproduction of the finite arithmetic does not by itself
verify the source-correspondence claims that identify a finite objective with
the one the published sentence intends.
