# Conceptual referee response, 2026-12-04

The owner explicitly approved the existing abstract and emphasized that the
answer to the independently posed 2016 open question is a major selling point.
The abstract is preserved byte-for-byte and guarded by a regression check.
The paper body—not the abstract—is the place for the expanded conceptual
synthesis. The original question and its oriented, fixed-length counterexample
remain central.

## Mathematical changes

- Known length + historical bridging: a nonrotational competitor with
  positive likelihood must spend at least 1/G of its probability on unobserved
  read types. Normalization on the observed types and a type count give
  P(bridging AND wrong candidate ties/beats truth) <= (n+1)^m (1-1/G)^n,
  where m counts the truth's read types. This is not an unconditional bound
  or a growing-genome threshold theorem. Conditioning requires division by
  P(bridging).
- Fixed branching truth whose full read support historically bridges:
  the probability of bridging and strict unrestricted ML failure tends to
  one. This follows from full read-type coverage and the branching rate.
  Exact maximality is distinct from attainment; no argmax is needed.
- Approximate likelihood read-law consistency: sublinear total log-likelihood
  regret relative to the truth forces L1 convergence of the estimated read
  law, even without a finite candidate family. Exact ML may fail at the
  genome level while estimating the correct law consistently.
- A uniform prior on rotation classes turns ML into MAP. A correct
  overlap decoder on a certificate gives a bound on prior-average ML error,
  including ties. Uniform sampling of literal strings is not in general
  uniform sampling of rotation classes. No per-genome conclusion follows.

The introduction's candidate-universe map separates these regimes.
Specialized integral-flow/score certificates and overlap reductions have
been moved to Appendix G without removing their proofs. The main narrative
distinguishes the word, spectrum, normalized law, and support. Counts can
distinguish some arrangements but not genomes inducing identical laws.

## Independent exact check of the review's numerical example

For truth AAACCACC, read length 3, and competitors comprising all 4^8
oriented circular strings of length 8, the script
[verify_conceptual_fixed_length.py](../../../scripts/verify_conceptual_fixed_length.py)
enumerates all projected count vectors, discards componentwise dominated
vectors, and sums multinomial probabilities using integer arithmetic.

| n | strict defeat (%) | strict defeat given complete truth read support (%) |
|---:|---:|---:|
| 8 | 23.8317489624 | 1.9607843137 |
| 16 | 4.2340929086 | 1.2760164938 |
| 32 | 0.2301292055 | 0.1160257081 |
| 64 | not evaluated | 0.001189493420 |
| 128 | not evaluated | 0.000000169280 |

These are strict defeat probabilities, not probabilities of incorrect
tie-breaking. Conditioning is on complete read-type support, not on sampled
placements. With full support, the only maximal projected competitor vector
other than the truth is (2,1,1,1,1,1), in order AAA,AAC,ACC,CAA,CAC,CCA.
It wins exactly when the count of AAA exceeds the combined ACC and CCA
counts. Inclusion-exclusion on these groups gives the large-n values.
The reviewer simulation captures the qualitative trend, but zero sampled
failures do not imply zero probability. Repeating the original witness
multiset provides a strict counterexample at every positive multiple of
eight reads. The exact calculation confirms that the conditional probability
is positive even at n=256.

## Scope and literature

The literal 2016 question and the growing-length near-coverage-threshold
question (Q8) are not identical. The latter is a worthwhile statistical
extension but is not a prerequisite for publication. Prior-average MAP
dominance is not a substitute for resolving Q8 for individual truths.

The analogy to Csiszar and Shields' BIC Markov-order consistency concerns
penalized likelihood and not equality of sampling experiments or exponents.
Whittle's transition-count enumeration and sequence-shuffling literature
are antecedents of the spectrum-fibre calculation; priority of the exact
rotation-class formula is not claimed. The general optimal length penalty,
shortest approximate maximizer length, and growing-genome threshold remain
open. The main paper contains the source references and precise caveats.

The strong unrestricted negative result requires branching and the
full-support historical feasibility premise. A repeated (L-1)-word
characterizes branching for primitive circular truths; the corresponding
unqualified claim for arbitrary periodic truths is false.
