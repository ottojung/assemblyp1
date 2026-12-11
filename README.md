# AssemblyP1 — The Most Likely Genome

**A mathematical answer to a 2016 genome-assembly question, with formal proofs in Lean.**

Genome assembly reconstructs a long DNA sequence from short reads.
Maximum likelihood (ML) is a fundamental statistical benchmark: for
a uniform prior on a nonempty finite family of circular genome rotation
classes, no reconstruction rule has greater average exact-reconstruction
accuracy, even with sequencing errors or randomized algorithms. This
classical Bayes optimality principle is formalized for both our clean
and noisy genome models. When does this optimal rule actually recover
the truth? In particular, when overlap-based reconstruction recovers
the true genome, does maximum likelihood favor that same genome? [Shomorony et al. (2016)](https://doi.org/10.1093/bioinformatics/btw450)
posed this question. Our answer is **no, even when the true length is known**.
We then determine when likelihood reconstruction succeeds at known length,
what changes without exact length information, and how Bayesian inference
can restore reliable recovery.

## Read the research

- **[Paper (PDF)](https://ottojung.github.io/assemblyp1/assemblyp1-white-paper.pdf)** — *The Most Likely Genome*, by Vitaliy Mysak.
- [Problem and answer](docs/open-problem.md) — the original question, precise model and main theorem.
- [Programmer presentation](https://ottojung.github.io/assemblyp1/programmers/) and [biologist presentation](https://ottojung.github.io/assemblyp1/biologists/) ([presenter view with notes](https://ottojung.github.io/assemblyp1/biologists/#/presenter/1)).
- [Main Lean results](AssemblyP1/MainResults.lean) and [verification index](docs/verification.md).

## A small counterexample

The circular truth AAACCACC generates the eight length-three reads:

~~~text
AAA  AAA  AAA  AAC  ACC  CCA  CAC  CAA
~~~

Every true read type is observed and historical bridging holds.
Nevertheless AAAACACC, also eight bases long, assigns these reads twice
the exact likelihood. It introduces the unobserved window ACA.
If candidates instead must have exactly the observed support and correct
length, historical bridging forces the true rotation class whenever a
candidate exists. This is a distinct, stronger restriction.

## Exact known-length criterion

At the correct genome length, population uniqueness up to rotation
and exponentially reliable simultaneous strict ML recovery are equivalent
to having only one rotation class with the same complete spectrum.
Otherwise a fixed nonrotation ties on every sample.
Bridging is sufficient, not necessary: the family A^mC (2 ≤ L ≤ m−1)
is identifiable despite an unbridgeable maximal triple repeat, whereas
AACAG and AAGAC at L=2 are indistinguishable. Both directions are
kernel-checked.

## Noisy reads

The main paper develops the error-free theory, then extends
known-length ML to independent symmetric substitutions, following
[Lam, Khalak and Tse (2014)](https://doi.org/10.1186/1471-2105-15-S9-S4).
For a known mismatch rate ε in [0,1], the truth always maximizes
population likelihood. Unique population and exponentially reliable
strict ML recovery hold exactly when ε ≠ 3/4 and the clean spectrum
has a unique circular spelling. At ε = 3/4 all noisy read laws are
uniform; at ε = 1 the known forced-substitution channel is informative.
For G = |S| and fixed L, n noisy reads give the simultaneous bound
4^G exp(−n(1−4ε/3)^(2L)/(2G²)) on strict ML failure when identifiable. This is a conservative
worst-case bound: for a distinct pair the near-singular affinity deficit
scales with the smallest distinguishing joint marginal order d, as
|1−4ε/3|^(2d), not necessarily with the full read length. The
asymptotic failure exponent cannot decrease with read length at a
fixed interior rate and fixed genome length (a paper-level deduction).
The three structural and statistical recovery theorems, as well as the
finite-sample noisy ML dominance theorems, are kernel-checked in MainResults.lean.
No bridging assumptions are needed. Injectivity of the channel also
preserves the exact bounded-length and geometric-prior criteria; these
are paper-level consequences, not additional noisy Lean theorems.
Unrestricted noisy-ML overfitting and noisy bridging remain open.

Exact known-length ML optimization with varying genome and read lengths
is NP-hard, by a shortest-superstring reduction in the paper (also for
positive rational noise supplied as input). This is a worst-case
computational result, not a lower bound on statistical recovery by
efficient algorithms.

## Structural identifiability and length information

Fix a circular truth S of length G and read length L, and sample
independent uniform-start oriented error-free reads. Let p_D be the
read frequencies of a candidate D. All comparisons are modulo rotation.
For L ≥ 2 let N be the number of same-length rotation classes with the
truth’s complete spectrum and g the gcd of its positive read counts.
The paper gives an exact weighted Euler-tour and Burnside formula for N.
The shortest genome having the true read law has length G/g, and every
compatible length is a multiple of G/g.

| Candidate universe | Exact criterion and fixed-truth result |
|---|---|
| Known length G | Unique population and exponential strict finite-sample recovery iff N = 1. |
| All lengths ≤ B, B ≥ G | Exact ML exists. Exponential strict recovery and almost-sure eventual uniqueness iff N = 1, S is primitive and B < 2G. |
| All positive lengths | Powers of S always tie. If the support graph branches, strict loss becomes typical; otherwise truth maximality tends to one. A maximum need not exist. |
| Geometric length prior, 0 < β < 1/4 | MAP exists at positive marginal probability; almost-sure eventual unique recovery iff N = 1 and S is primitive. |

A primitive truth with historically bridged complete support satisfies
the intrinsic P2 repeat condition. It therefore meets the bounded-length
criterion for G ≤ B < 2G and the geometric-prior criterion. The same
holds for the unbridgeable A^mC family: the single C determines the scale,
and the equal-length spectrum determines the rotation class.

Within a singleton fibre, gcd one is equivalent to primitivity.
Thus for a primitive truth, known-length ML, any ceiling G ≤ B < 2G,
and geometric MAP recover exactly the same genomes: those with one
circular spelling of their read counts. At B = 2G, S² ties the truth.
The equivalence is of eventual unique recovery, not finite-sample
error rates. Periodic genomes can be identifiable at known length;
a ceiling alone does not resolve their ties with shorter genomes. More reads can
therefore estimate a distribution consistently without recovering the genome.
A hard length bound or a suitable prior changes the model class, not the reads.

The Bayesian optimality theorem motivating the introduction is independent of these
fixed-truth recovery results. The comparison with an overlap decoder
uses its published success guarantee; it does not imply a per-truth or
per-sample likelihood guarantee.

These are fixed-genome asymptotic statements, not a guarantee for growing
genomes at the bridging threshold. The latter remains a question for future
research, as do positive strand-collapsed identifiability criteria and
weaker penalties. The paper distinguishes historical matched-string bridging
from latent sampled placements, oriented from molecule reads, and exact
likelihood from the fixed-N binomial surrogate. It is not a practical assembler.

## Formal verification

[MainResults.lean](AssemblyP1/MainResults.lean) begins with four
average-optimality theorems (clean/noisy, deterministic/randomized)
quantifying over all reconstruction algorithms. It then states the
known-length finite refutation and the positive observed-only theorem,
the population implication, the stronger result without
bridging, uniqueness at known length without primitivity, its
bounded-length extension for primitive truths, and both
nonidentifiability boundaries. The `decay_rate` theorem states exponential
finite-read recovery against a fixed same-length competitor; `decay_rate_iff_identifiable`
is the exact simultaneous criterion without a bridging assumption. The bounded-length exact criteria and the geometric-prior exact criterion are also
in MainResults.lean. The structural endpoints include
`spectrum_fibre_graph_count`, `spectrum_fibre_graph_singleton`,
`shortest_same_law_length`, `bounded_length_structural_criterion`,
`geometric_prior_structural_criterion` and
`geometric_prior_iff_bounded_at_truth`. The sharp known-length error statements are `clean_decay_rate` and
`noisy_decay_rate`, with endpoint classification in `noisy_error_classification`.
They use the readable `asymptotically of n function ... in Θ (...)`
notation defined in [AsymptoticReadModel.lean](AssemblyP1/AsymptoticReadModel.lean)
over Mathlib's asymptotic relations. The failure base is the maximum
optimized one-sided moment over wrong same-length read laws.
The older exponential criteria use the `ProbabilityOf` binder over actual
nonempty samples; the explicit finite-sample bounds remain in the extended index. The known- and bounded-length recovery
theorems connect finite and population observations before the unified recovery theorem
extends the analysis to all four candidate universes. Both `ReadSample S L` and `Population S L` expose
`R.likelihood D`; nonempty finite samples store their size as `R.size`
with positivity built into the type.
[PublicReadModel.lean](AssemblyP1/PublicReadModel.lean) defines these
observations and reusable statistical vocabulary without changing the
underlying model. [Headlines.lean](AssemblyP1/Headlines.lean) is the
extended theorem index. The [verification index](docs/verification.md)
records the authoritative declarations, assumptions, external premises
and computational checks.

With [Lean installed](https://lean-lang.org/install/), run:

~~~sh
lake build --wfail
~~~

Lean and Mathlib are pinned to v4.34.0. CI also replays the library through
the kernel and audits axiom dependencies. See the [paper build](paper/README.md)
and [presentation build](slides/README.md) instructions.

## Repository guide

The public scientific layer consists of this README, the [paper](paper/),
[presentations](slides/), [current documentation](docs/README.md),
and the short [formal entry point](AssemblyP1/MainResults.lean).
The full Lean library and maintained scripts are supporting verification
infrastructure, not alternative versions of the answer.
The [research archive](archive/) contains historical notes and experiments
that may be superseded; the [intent records](docs/intent-records/) and
operational guides remain available for maintainers.

## Citation and license

Cite the versioned manuscript described in [CITATION.cff](CITATION.cff)
and the [paper releases](https://github.com/ottojung/assemblyp1/releases).
The [rolling PDF](https://ottojung.github.io/assemblyp1/assemblyp1-white-paper.pdf)
and [standalone LaTeX source](https://github.com/ottojung/assemblyp1/releases/download/whitepaper-latest/assemblyp1-arxiv-source.zip)
track successful builds of main; use an immutable release for a specific revision.
The [Pages build record](https://ottojung.github.io/assemblyp1/assemblyp1-white-paper.json)
gives the exact source commit and SHA-256 checksum of the PDF served by Pages.

Code: [GNU GPL v3 or later](LICENSE). Current original paper and presentations:
[CC BY-SA 4.0](LICENSE.paper). Earlier grants and third-party rights remain valid.
