# AssemblyP1 white paper

**The Most Likely Genome** begins with the classical statistical reason
for studying ML: under a uniform prior over finite genome rotation classes,
no deterministic or randomized algorithm can exceed its average probability
of exact reconstruction, even with noisy reads. Four genome-specific Lean
theorems formalize this motivation. The paper then shows that the 2016 bridging guarantee does not
generally extend to maximum likelihood, even at known genome length with
oriented reads and complete observations. An additional observed-only
full-overlap restriction restores uniqueness whenever a candidate exists:
support feasibility, positive circulation rigidity and unique spelling
explain the result. Separate reverse-complement and variable-length
witnesses address other formulations of the question.

To investigate whether likelihood failures persist without sampling
fluctuations, the paper replaces empirical frequencies by the exact read
law. Population identifiability characterizes when different genomes tie,
and separation of read laws leads to finite-read recovery bounds.
At known length, the paper gives the exact exponential base and sharp
polynomial factor for fixed-truth strict ML failure, counting wrong ties.
It also gives exact clean and noisy examples where one additional read
increases that probability.
Unrestricted candidate lengths can cause asymptotic failure and
non-attainment even when the estimated read law is consistent. For a fixed
branching truth with bridgeable full support, bridging and strict ML failure
occur jointly with probability tending to one. A known-length type bound
instead controls wrong candidates on the bridging event without counting
genomes. The introduction maps the conclusions by candidate universe. The paper also gives a rational-potential optimality
certificate, Graver-basis rigidity criteria, and a length-prior MAP
consistency result.

The main text develops the algorithms, models, and proofs; the
appendices distinguish historical source assumptions and levels of
verification. A full [claim-to-proof index](../docs/verification.md)
lives outside the paper.

## Download

The current white paper is available as a
[PDF download](https://github.com/ottojung/assemblyp1/releases/download/whitepaper-latest/assemblyp1-white-paper.pdf).
The corresponding [arXiv-ready LaTeX source ZIP](https://github.com/ottojung/assemblyp1/releases/download/whitepaper-latest/assemblyp1-arxiv-source.zip)
contains only manuscript inputs, with main.tex at the archive root.
The [release build record](https://github.com/ottojung/assemblyp1/releases/download/whitepaper-latest/assemblyp1-white-paper.json)
gives the exact source commit, manuscript edition, PDF build timestamp, pdfTeX version, and
SHA-256 checksums of both downloads.
Compare `sha256` with the PDF's checksum and `source_zip_sha256` with the
LaTeX ZIP's checksum.
After each successful main build, the Documents workflow updates all three
assets in the whitepaper-latest GitHub Release and deploys the same assets
to the [project website](https://ottojung.github.io/assemblyp1/). Pull requests
build and validate without publishing.
Before any upload, both publishers check the build record against the
requested commit, edition, commit timestamp, and PDF and ZIP checksums.
They also require a pdfTeX version in the record.
The rolling publisher checks GitHub's asset digests and downloads all three
files before moving the tag. Pages verifies the tag and downloads again
before deploying.

Before uploading, the workflow runs the same reproduction command readers
use below. It rebuilds the standalone ZIP in a separate directory and checks
that the rebuilt PDF and the repository PDF have the same SHA-256 checksum.
Both builds use the same TeX environment and the source commit's Unix
timestamp as `SOURCE_DATE_EPOCH`. Before publication, the workflow checks
that the PDF shows the requested edition and revision date, records the
timestamp from `SOURCE_DATE_EPOCH` in its CreationDate, names the pinned
Lean toolchain and Mathlib commit, and links to the exact build commit.
The Lean CI job also compares each manuscript proof link with the defining
module and source line recorded by Lean.

## Citation and archival revisions

Current manuscript and presentation revisions are offered under
[CC BY-SA 4.0 International](../LICENSE.paper). Earlier CC BY grants remain
irrevocable for material previously released under them; see LICENSE.paper.
Code and build scripts remain [GPL-3.0-or-later](../LICENSE). Metadata for citation is in
[CITATION.cff](../CITATION.cff). The moving whitepaper-latest release is
not an immutable citation. New builds from signed `paper-vX.Y.Z` tags
publish a versioned PDF, standalone LaTeX source, and build record. Before
publication, the workflow verifies the annotated edition tag against the
repository's pinned signing keys and checks that it names the built commit.
When a rerun finds an already published edition, it checks the three asset
names, upload states, and SHA-256 digests against the verified build. The
workflow then downloads the public files and compares them byte for byte.
The complete repository source is available from each signed tag.

The main manuscript keeps the proofs and principal theorem statements.
Lengthy provenance notes are preserved under paper/technical-notes/
and in the source-level [verification index](../docs/verification.md).
These notes are not substitute premises for any theorem.

## arXiv submission

The upload and compilation of the extracted archive do not require Git,
Python, Guix, Lean, Mathlib, or a metadata-generation step. From a repository
checkout, prepare the ZIP (including frozen revision date, commit URL, dependency versions, and commit-pinned declaration links) with:

    python3 paper/package-arxiv.py

The archive contains the exact manuscript inputs and proof links for the
checked-out commit. Packaging checks that Lean proof references in the main
document and its sections resolve to Appendix B entries. Commit manuscript
edits before packaging. The local PDF build below also works with manuscript drafts.

Local builds use the label “Development revision” by default. To reproduce a
versioned edition from a checkout, fetch the edition tag and set
`ASSEMBLYP1_PAPER_TAG` to its name when packaging or building. The Documents
workflow sets this variable for versioned tag builds. The tag must point to
the commit being built, and the PDF build checks that the manuscript inputs
match that commit before running LaTeX.

For a rolling publication build, run `sh paper/build.sh --publication`.
The Documents workflow uses this mode for both rolling and tagged builds.
Each publication build creates the standalone source ZIP, extracts it into
a fresh directory, and uses the commit's committer timestamp as
`SOURCE_DATE_EPOCH`. On a successful compile it outputs both the PDF and the
ZIP. Publication builds skip automatically loaded latexmk configuration and
leave preview auxiliary files in place. With the same TeX environment they
reproduce the published bytes even after an interrupted draft build.

Upload paper/assemblyp1-arxiv-source.zip to arXiv and select pdfLaTeX.
arXiv handles the bibliography with Biber directly from references.bib;
do not upload a generated PDF, auxiliary files, or a local Biber .bbl.
Appendix C declares CC BY-SA 4.0.

To compile a downloaded ZIP locally, extract it into a fresh directory and
run `latexmk -pdf main.tex` there with pdfLaTeX and Biber installed.

To reproduce the published bytes, download the ZIP and its corresponding build
record into the same directory. The [Documents workflow](../.github/workflows/documents.yml)
at the recorded commit pins the Guix binary by checksum and builds the
[TeX manifest](manifest.scm). Activate a matching TeX profile so `pdflatex`,
`latexmk`, and `biber` are on PATH, then run this from the repository root.

```sh
bash paper/reproduce-published-pdf.sh /path/to/downloads
```

The [reproduction command](reproduce-published-pdf.sh) checks the ZIP checksum,
compares the recorded commit and edition with the manuscript metadata in the
ZIP, and verifies the pdfTeX version. It builds in a temporary directory with
the recorded commit timestamp and compares the rebuilt PDF with the recorded
checksum. If the download directory also contains
`assemblyp1-white-paper.pdf`, it checks that copy before building.

Historical editions `paper-v1.7.0`, `paper-v1.8.0`, and `paper-v1.9.0`
predate the downloadable build record. Their signed tags identify the source
revisions, and their PDFs record the build time in `CreationDate`. Those builds
used the compilation time. Read it from the released PDF when rebuilding.

Each of these three PDFs was reproduced byte for byte with the corresponding
LaTeX ZIP and the Guix TeX Live 2025 profile (pdfTeX 1.40.27, latexmk 4.86a,
and Biber 2.21 beta). With that profile, Poppler, and GNU date on PATH, run the
following from the directory containing both downloaded files.

```sh
(
    set -eu
    creation_date=$(pdfinfo -isodates assemblyp1-white-paper.pdf | sed -n 's/^CreationDate: *//p')
    test -n "$creation_date"
    SOURCE_DATE_EPOCH=$(date -d "$creation_date" +%s)
    export SOURCE_DATE_EPOCH

    build_dir=$(mktemp -d)
    trap 'rm -rf -- "$build_dir"' EXIT
    unzip -q assemblyp1-arxiv-source.zip -d "$build_dir"
    (cd "$build_dir" && latexmk -norc -pdf -interaction=nonstopmode -halt-on-error main.tex)
    cmp assemblyp1-white-paper.pdf "$build_dir/main.pdf"
)
```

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
python3 generate-proof-links.py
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
    01-introduction.tex    ML motivation, genomes, reads, the 2016 question, contributions
    02-model.tex           notation, sequencing model, I_s, likelihoods, schemas
    03-question-and-statistical-reduction.tex  2016 question, finite results, statistical criteria
    04-structural-identifiability.tex           fibre count, primitivity, length-scale ambiguity
    05-unrestricted-likelihood.tex              unrestricted overfitting and nonattainment
    06-bayesian-reconstruction.tex              geometric MAP, general and clean ML optimality, bridging consequences
    07-noisy-reads.tex                         symmetric substitutions, noisy ML optimality and recovery
    08-synthesis-and-open-questions.tex         unified theorem, discussion and conclusion
    a-modeling-choices.tex deliberate explanations of modeling decisions
    b-epistemic-ledger.tex linked claim-status table
    c-reproduction.tex     build and verification-index pointer
    d-referents-audit.tex      condensed source-referent audit
    e-decision-bounds.tex      auxiliary decision-theory estimates
    f-molecular-flow.tex      source-faithful reverse-complement and flow variants
    g-graph-certificates.tex  specialized rigidity, ranking and spelling proofs
  technical-notes/            full preserved modeling, source and flow audits
  manifest.scm             Guix TeX dependencies for local builds
  build.sh                 local PDF build
  generate-proof-links.py freeze exact declaration links for the manuscript
  verify-proof-links.py   verify generated PDF hyperlink annotations
  test-proof-links.py     source-link locator regression tests
  package-arxiv.py         assemble and validate standalone arXiv source ZIP
  reproduce-published-pdf.sh  check a downloaded ZIP against the published build record
```

## Relationship to repository research

Theorems, counterexamples, and their epistemic status follow the repository's
research notes and verification artifacts (Lean modules under `../AssemblyP1/`
and exact-rational scripts under `../scripts/`). Appendix B is the source of truth for its structured claim statuses: the build validates each row and generates the status macros consumed by the manuscript. It names the relevant Lean declarations and links directly to
their source lines at the checked-out revision. The [verification index](../docs/verification.md)
provides additional proof details and independent check scripts. Source-supported statements, independent finite
computations, and formal results have distinct evidence labels. Reproduction of the finite arithmetic does not by itself
verify the source-correspondence claims that identify a finite objective with
the one the published sentence intends.
