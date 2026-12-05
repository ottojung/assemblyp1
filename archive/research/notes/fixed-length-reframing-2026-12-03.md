# Fixed-length affirmative framing and its exact boundary (2026-12-03)

The December 3 draft led with the affirmative theorem; the current paper leads with the negative result. The restricted positive theorem states that the
historical bridging conditions imply uniqueness up to rotation in the
oriented, fixed-length, complete-support candidate class. The class
depends only on observed read types and the supplied length. Its nonemptiness
forces truth candidacy: a new proof shows that historical bridging and strong
connectivity of the observed full-overlap graph force complete support.
The historical adapter and uniqueness endpoint are now kernel-checked (December 4).

## Source scope

* The accepted 2016 article, Discussion, p. i502, does not specify a hard
  length constraint, read-orientation convention or candidate class:
  <https://people.eecs.berkeley.edu/~courtade/pdfs/InfoOptimalAssy.pdf>.
* The earlier manuscript, Discussion, pp. 16–17, motivates a known-length
  generalized Hamiltonian cycle, not a uniquely specified likelihood:
  <https://web.stanford.edu/~gkamath/nsgIlan.pdf>.
* Medvedev–Brudno 2009, §6.1, supplies the target length to the separable
  binomial approximation, distinct from imposing a hard equality on
  candidate length. Their §6.2 optimizes a bidirected flow with vertex
  lower bounds, not necessarily one circular genome:
  <https://www.cs.toronto.edu/~brudno/medvedev_MLA.pdf>.

Thus we can give a historically motivated affirmative special case, but
cannot assert that it is the unique interpretation or that length alone
proves the historical conjecture.

## New finite mathematical results

Both witnesses below have fixed equal genome lengths, oriented observations,
the original matched-string coverage, literal all-occurrences triple
bridging, and maximal-pair interleaving with the source's shared middle
endpoint allowed. Both truth and competitor are spelled by positive-overlap
spanning closed walks in the raw observed-read graph. No claim is made
about the precise historical transitive reduction.

| Truth | Competitor | L | Exact ratio | Observation support |
|---|---|---:|---:|---|
| AAACCACC | AAAACACC | 3 | 2 | Complete truth support, extra candidate type ACA |
| AAAACCACC | AAAAACACC | 4 | 2 | Partial truth support; candidate adds two types |

The fixed-N binomial ratios (including all zero-count factors) also exceed
one: (7/3)(49/48)^8 and 16/7 respectively. See the paper's finite section
and `scripts/verify_historical_oriented_support_boundary.py`.
The first witness proves that even complete truth observations do not
suffice if competitors can introduce unobserved types. The second closes
the particular open possibility of an oriented historical failure with
partial observed support **over all same-length circular candidates**.
The strengthened affirmative theorem closes the narrower support-only
question: under literal historical bridging, no circular candidate at any
length can have exactly the observed support of a partial-support truth.
The proof contracts double-edge paths into noninterleaving maximal repeat
pairs. An omitted excursion would create a literal triple repeat whose
middle copy cannot be bridged. An independent exhaustive check covers
2,113 proper strongly connected supports of binary words through length
10 and ternary words through length 7. The general proof is now kernel-checked (December 4).

The older interpretation matrix and dated research closeout are historical
snapshots; neither is silently overwritten. Their settled rows remain
valid. This update extends them without reopening the larger research
programme. The independent verifier is included in CI; the same-length oriented witnesses and the historical support and uniqueness theorems now have kernel-checked endpoints.

## Population and statistical motivation

The population model is not a fallback for finite-sample failure. It
separates intrinsic indistinguishability of read laws from empirical
fluctuation and makes it possible to derive statistical recovery
guarantees from genome structure and candidate restrictions rather
than realized bridging alone. Pointwise population optimality does not
control a sequence of sample-dependent unrestricted competitors.
The revised abstract, introduction, population section, and conclusion
make this distinction explicit.


**Verification update (December 4, 2026).** The historical
support-feasibility and observed-only fixed-length uniqueness results
have since been kernel-checked in `HistoricalSupportFeasibility.lean`
and `HistoricalObservedOnlyUniqueness.lean`. Earlier descriptions
of their proof status in this historical note are superseded.
