# AssemblyP1 — The Most Likely Genome

**A mathematical answer to a 2016 genome-assembly question, with formal proofs in Lean.**

Genome assembly reconstructs a long DNA sequence from short reads. When
overlap-based reconstruction recovers the true genome, does maximum
likelihood favor that same genome? [Shomorony et al. (2016)](https://doi.org/10.1093/bioinformatics/btw450)
posed this question. Our answer is **no, even when the true length is known**.
We then determine when likelihood reconstruction succeeds at known length,
what changes without exact length information, and how Bayesian inference
can restore reliable recovery.

## Read the research

- **[Paper (PDF)](https://ottojung.github.io/assemblyp1/assemblyp1-white-paper.pdf)** — *The Most Likely Genome*, by Vitaliy Mysak.
- [Problem and answer](docs/open-problem.md) — the original question, precise model and main theorem.
- [Programmer presentation](https://ottojung.github.io/assemblyp1/programmers/) and [biologist presentation](https://ottojung.github.io/assemblyp1/biologists/).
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

## Unknown length and Bayesian reconstruction

Consider a fixed primitive circular DNA genome S of length G, sampled
with independent uniform-start, oriented error-free reads of length
2 ≤ L ≤ G. Suppose its complete read support satisfies the historical
bridging conditions. The complete-support bridging lemma proves that this is exactly the intrinsic
P2 repeat condition for primitive genomes.

The unified recovery theorem compares the same truth and sequencing experiment across
four candidate universes:

| Candidate universe | Fixed-truth result |
|---|---|
| Known length | Finite failure is possible even with bridging and complete observations. The probability of bridging and an incorrect tie or win decays exponentially, up to a polynomial factor. |
| All lengths ≤ B, where G ≤ B < 2G | Exact ML exists. Wrong ties or wins become exponentially unlikely; eventually unique recovery holds almost surely, without restricting competitor repeat structure. |
| Unrestricted lengths | If the truth has a repeated (L−1)-mer, bridging and strict ML failure occur jointly with probability approaching one. Without repeated overlap windows, truth maximality tends to one, but powers of the truth always tie. An exact maximizer need not exist. |
| Geometric length prior | With prior weight β^length per rotation class and 0 < β < 1/4, MAP exists for positive-marginal samples and eventually uniquely recovers the truth almost surely. |

The cutoff below 2G is sharp for unrestricted candidate identifiability:
doubling a genome preserves its normalized read law. More reads can
therefore estimate a distribution consistently without recovering the genome.
A hard length bound or a suitable prior changes the model class, not the reads.

A second Bayesian result shows that ML under a uniform prior on a finite
candidate family is optimal on average among reconstruction rules. The
comparison with an overlap decoder uses its published success guarantee;
it does not imply a per-truth or per-sample likelihood guarantee.

These are fixed-genome asymptotic statements, not a guarantee for growing
genomes at the bridging threshold. The latter remains a question for future
research, as do positive strand-collapsed identifiability criteria and
weaker penalties. The paper distinguishes historical matched-string bridging
from latent sampled placements, oriented from molecule reads, and exact
likelihood from the fixed-N binomial surrogate. It is not a practical assembler.

## Formal verification

[MainResults.lean](AssemblyP1/MainResults.lean) begins with the
known-length finite refutation and the positive observed-only theorem.
It then states the population implication, the stronger result without
bridging, uniqueness at known length without primitivity, its
bounded-length extension for primitive truths, and both
nonidentifiability boundaries. The `decay_rate` theorem states exponential
finite-read recovery against a fixed same-length competitor; `decay_rate_iff_identifiable`
is the exact simultaneous criterion without a bridging assumption. Both use the
`ProbabilityOf` binder over actual nonempty samples. The known- and bounded-length recovery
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

Code: [GNU GPL v3 or later](LICENSE). Current original paper and presentations:
[CC BY-SA 4.0](LICENSE.paper). Earlier grants and third-party rights remain valid.
