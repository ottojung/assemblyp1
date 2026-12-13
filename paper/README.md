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
The publisher checks GitHub's asset digests and downloads all three files
before moving the existing rolling tag. Pages verifies the tag and downloads
again before deploying.

Before uploading, the workflow rebuilds the PDF from the standalone ZIP
in a separate directory and compares the bytes with the repository build.
Both builds use the same TeX environment and the source commit's Unix
timestamp as `SOURCE_DATE_EPOCH`. Before publication, the workflow checks
that the PDF shows the requested edition, names the pinned Lean toolchain
and Mathlib commit, and links to the exact build commit.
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
checked-out commit. Commit manuscript edits before packaging. The local
PDF build below also works with manuscript drafts.

Local builds use the label “Development revision” by default. To reproduce a
versioned edition from a checkout, fetch the edition tag and set
`ASSEMBLYP1_PAPER_TAG` to its name when packaging or building. The Documents
workflow sets this variable for versioned tag builds. The tag must point to
the commit being built, and the PDF build checks that the manuscript inputs
match that commit before running LaTeX. A tagged build uses that commit's
committer timestamp as SOURCE_DATE_EPOCH. It typesets the manuscript in a
fresh directory using the same inputs as the standalone ZIP. It skips
automatically loaded latexmk configuration and leaves existing preview
auxiliary files in place. With the same TeX environment it reproduces the
published bytes even if an interrupted draft build left incomplete files.

Upload paper/assemblyp1-arxiv-source.zip to arXiv and select pdfLaTeX.
arXiv handles the bibliography with Biber directly from references.bib;
do not upload a generated PDF, auxiliary files, or a local Biber .bbl.
Appendix C declares CC BY-SA 4.0.

To compile a downloaded ZIP locally, extract it into a fresh directory and
run `latexmk -pdf main.tex` there with pdfLaTeX and Biber installed.

To reproduce the published bytes, download the ZIP and its corresponding build
record into the same directory, then run the commands below with the TeX
environment used for that release. The [Documents workflow](../.github/workflows/documents.yml)
at the recorded commit pins the Guix binary by checksum and builds the
[TeX manifest](manifest.scm). Use that Guix revision and a fresh profile.
The commands check the pdfTeX version, the downloaded ZIP, and the rebuilt PDF.

~~~sh
set -eu
record=assemblyp1-white-paper.json
epoch=$(jq -er '.source_date_epoch | numbers' "$record")
expected_pdftex=$(jq -er '.pdftex_version | strings' "$record")
actual_pdftex=$(pdflatex --version | sed -n '1p')
if [ "$actual_pdftex" != "$expected_pdftex" ]; then
  printf 'Expected %s\nFound %s\n' "$expected_pdftex" "$actual_pdftex" >&2
  exit 1
fi
zip_sha=$(jq -er '.source_zip_sha256 | strings' "$record")
pdf_sha=$(jq -er '.sha256 | strings' "$record")
printf '%s  %s\n' "$zip_sha" assemblyp1-arxiv-source.zip | sha256sum -c -
source_dir=$(mktemp -d)
unzip -q assemblyp1-arxiv-source.zip -d "$source_dir"
(cd "$source_dir" && SOURCE_DATE_EPOCH="$epoch" latexmk -norc -pdf -interaction=nonstopmode -halt-on-error main.tex)
printf '%s  %s\n' "$pdf_sha" "$source_dir/main.pdf" | sha256sum -c -
~~~

The `source_date_epoch` field is the source commit's committer timestamp in Unix
seconds. For older records, obtain the timestamp with `git show -s --format=%ct COMMIT`
and identify the toolchain in the Documents log.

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
