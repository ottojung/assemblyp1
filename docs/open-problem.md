# The 2016 question and our answer

Why study ML? Under a uniform prior on any nonempty finite family of
actual circular genome rotation classes, exact ML maximizes the average
probability of exact reconstruction at every finite read count. This
classical Bayesian decision result holds against all deterministic and
randomized algorithms, in both our clean and known symmetric-substitution
models (including the uninformative rate). The four genome-specific
statements are kernel-checked in [MainResults.lean](../AssemblyP1/MainResults.lean).
It does not assert per-truth optimality, identifiability or computational
efficiency. The open question below concerns actual recovery.

Ilan Shomorony, Samuel H. Kim, Thomas A. Courtade, and David N. C. Tse,
[Information-optimal genome assembly via sparse read-overlap graphs](https://doi.org/10.1093/bioinformatics/btw450),
*Bioinformatics* 32(17), 2016, i494–i502, ask in the Discussion:

> “Understanding whether bridging conditions can be used to guarantee that the maximum-likelihood sequence is the true sequence is currently an open question.”

**For ordinary exact likelihood of circular genomes, the answer is no,
even at the correct known genome length.** At that length, the exact
criterion for population uniqueness and exponentially reliable strict ML
recovery is a singleton complete-spectrum fibre, not historical bridging.
The length-window and unrestricted results then explain how the answer
changes when the candidate universe is enlarged.

## Model and scope

The main theorem concerns nonempty circular DNA genomes, oriented error-free
reads of fixed length L, and independent uniform sampling of start positions.
For a candidate D, the probability of a read w is its circular window
multiplicity divided by |D|. Exact multinomial likelihood is the product
of these read probabilities, with a candidate-independent count factor.
Genomes are compared modulo rotation; an incorrect tie is a failure of
unique recovery.

Historical matched-string coverage and repeat bridging, written
I_s^match in the paper, are predicates on the observed read strings:
each overlap-length start window contains a matched read start;
every literal triple-repeat copy is bridged; and at least one constituent
of each interleaved maximal-repeat pair is bridged (including the shared
middle endpoint). A bridging read strictly extends past both ends of a copy.
This differs from the project’s latent sampled-placement predicate I_s.
The published Not-So-Greedy reconstruction theorem is an external result
under its full source assumptions; a deterministic reconstruction guarantee
does not force an ordinary likelihood ranking.

## Negative answer and its positive boundary

For S = AAACCACC, L = 3, observe AAA three times and AAC, ACC, CCA, CAC,
CAA once each. All true read types are observed and historical bridging
holds. The same-length candidate AAAACACC assigns the sample twice the
exact likelihood of S. This refutes both truth maximality and uniqueness,
even within the primitive complete-support class.

The additional restriction to the correct length and exactly the observed
read support restores uniqueness: if a circular candidate exists under
historical bridging, the observed support is complete and that candidate
is a rotation of S. If the support is incomplete, the class is empty.

## Exact identifiability criterion at known length

The spectrum fibre consists of the rotation classes of all genomes of
the correct length with exactly the truth's complete read counts.
The following are equivalent, without primitivity or bridging:
the fibre has one element; population ML strictly prefers the truth to
every nonrotation; and the probability of simultaneously beating every
same-length nonrotation tends to one exponentially. If the fibre is
ambiguous, a fixed nonrotation ties for every possible sample, so
strict recovery has probability zero at every sample size.

Historical bridging suffices for a singleton fibre, but is not necessary.
For each 2 ≤ L ≤ m−1, the primitive circle A^mC has just one rotation
class with the same spectrum (the spectrum determines the single C).
Three maximal repeat copies of A^(L−1) cannot be bridged by any length-L
read, yet a sample observing each start exactly once has strict unique
ML. In contrast, AACAG and AAGAC at L=2 are different rotation classes
with identical complete spectra. The spectrum-fibre enumeration and
graph-factorial criterion in the paper make this distinction exact.

## Sharp fixed-truth error rates

With the candidate length fixed to the true length, let eₙ be the
probability that any incorrect rotation class ties or beats the truth
after n reads. The limit of eₙ^(1/n) is the exact exponential base b.
It is the largest of the individual competitors' bases. For an
identifiable truth, b < 1.

- If b = 0, strict failure is impossible at every positive sample size.
- If b > 0 and every competitor attaining b satisfies the conditions
  below, the sharp order is Θ(bⁿ/√n).
- If b > 0 and at least one competitor attaining b fails either
  condition, the sharp order is Θ(bⁿ).

The two conditions are that some read of positive true probability
favors the competitor, and that the sum of log likelihood ratios over
the shared support, weighted by their true probabilities, is negative.
The [manuscript](../paper/sections/03-question-and-statistical-reduction.tex)
defines the individual bases. The root limit and the sharp orders are
kernel-checked for each fixed truth and read length.

Strict failure can increase when a read is added, even for an
identifiable truth. The paper gives exact examples in both models.
Optimal prior-averaged accuracy is nondecreasing because an estimator
can ignore the additional observation. Its success probability averages
over truths and permits an optimal choice among tied candidates.

## Independent substitution noise

The focused noisy extension uses a known symmetric mismatch probability
ε: correct base 1−ε, each alternative ε/3. The product channel is
invertible except at ε=3/4, where all read laws are uniform.
The truth maximizes population likelihood at all valid rates. At
known length, unique population and exponentially reliable strict
ML recovery hold iff ε≠3/4 and the error-free fibre is a singleton.
The explicit failure exponent (1−4ε/3)^(2L)/(2G²), with prefactor
4^G, is a kernel-checked worst-case bound. For an identifiable truth
and 0 < ε < 1 with ε ≠ 3/4, the strict failure probability has sharp order
Θ(bⁿ/√n) with the exact noisy base b. At ε = 0 or ε = 1, the three
support-dependent cases above apply to the corresponding read laws.
A distinguishing joint marginal on d positions gives the sharper
pairwise affinity deficit bound |1−4ε/3|^(2d)/(2G²), and near the
singular rate its exact asymptotic order is |1−4ε/3|^(2d).
Prefix marginalization implies a nondecreasing exact asymptotic
failure exponent with read length at fixed interior error rate.
The paper proves the marginal refinement, near-singular order, and
read-length monotonicity. If the channel is uninformative or the fibre
has multiple classes, a wrong class ties at every sample size. Channel
injectivity preserves the bounded ML and geometric-prior criteria, by
the general statistical arguments.
The historical bridging question and unrestricted-length overfitting
results still concern error-free reads.

## Exact structural criteria beyond known length

For L ≥ 2, the gcd g of positive read counts determines the shortest
compatible genome length G/g. Dividing the balanced connected spectrum
by g preserves balance and support, so this integer spectrum is realized
by a circular genome. Every same-law genome has length a positive
multiple of G/g.

Let N denote the number of same-length rotation classes with the true
spectrum, calculated by the exact fibre formula in the main paper.
For a ceiling B ≥ G, population uniqueness, exponential strict ML
recovery and almost-sure eventual unique ML hold exactly when
N = 1, S is primitive and B < 2G. Equivalently, replace primitivity
by g = 1. Otherwise a fixed competitor ties the truth
on every sample. A finite maximum always exists for a positive ceiling.

For a geometric length prior (0 < β < 1/4), MAP exists at positive
marginal probability and almost-sure eventual unique MAP holds exactly
when N = 1 and S is primitive. Thus it recovers the same truths as ML with
a ceiling equal to G, without knowing G; this equivalence concerns
eventual unique recovery, not finite-sample rankings or rates.
If a same-law competitor is shorter or of equal length it ties or
beats the posterior score forever.

The two conditions N = 1 and g = 1 imply primitivity; conversely a
primitive singleton must have g = 1, since otherwise lifting a divided
Eulerian spelling gives a proper power in the same fibre. Therefore
for primitive genomes all three regimes have the same criterion,
N = 1, whenever the supplied ceiling lies in [G, 2G).
The unbridgeable A^mC family satisfies it. ACAC at L = 2 has N = 1
and g = 2: known-length ML can identify it, bounded ML ties with AC,
and MAP eventually selects AC. A periodic genome with an ambiguous
spectrum need not have its own primitive root as the shortest representative.

## The unified recovery theorem

Fix a primitive truth S of length G and 2 ≤ L ≤ G whose **complete**
read support satisfies historical bridging. The complete-support bridging lemma proves that this
is equivalent to the intrinsic P2 repeat condition: no maximal triple
repeat of length at least L−1 and no strictly interleaved maximal pair
with both lengths at least L−1. The equivalence includes the historical
literal triples and shared endpoints; it does not assert that every
finite sample bridges.

| Candidate universe | What happens as the number of reads grows, with S and L fixed |
|---|---|
| Known length G | Exponential strict recovery iff the spectrum fibre is a singleton, even without primitivity or bridging. Under the unified theorem’s extra hypotheses, wrong ties or strict wins on the bridging event have a bound (n+1)^m exp(−n/G), with m the number of true read types, and bridging tends to certainty. |
| All lengths at most B, with G ≤ B < 2G | Exact ML exists; wrong ties or wins have exponentially small probability. Almost surely the true rotation class is the unique maximizer eventually. No repeat restrictions on competitors. |
| All positive lengths | If an (L−1)-mer repeats, bridging and strict failure occur together with probability tending to one. Otherwise truth maximality tends to one. Powers of S always tie with S; a maximizer need not exist on every sample. |
| Geometric length prior, weight β^|D| per rotation class, 0 < β < 1/4 | MAP exists for positive-marginal samples and eventually uniquely recovers the true class almost surely. |

The upper length cutoff is sharp for identifiability: S² has length 2G
and precisely the same read law. This is why the permitted model class,
not just the amount of data, matters. Approximate unrestricted ML can
still estimate the read law consistently even when exact genome selection
fails. No assertion about a practical assembler follows automatically.

## What this resolves — and what it does not

The source attributes its likelihood formulation to Medvedev and Brudno
(2009). Their fixed-N binomial surrogate, physical reverse-complement
read types, bidirected flows, and a hard genome-length constraint are
distinct modeling choices. The historical sentence does not uniquely
specify the candidate universe or tie convention. Our strict refutations
resolve the ordinary oriented exact formulation and the other precisely
specified negative readings; the positive observed-only result has an
explicit extra constraint. The remaining ambiguity about historical
intent is not a missing proof of the unified recovery theorem. See the paper's referent
appendix and the [archived source audit](../archive/research/source-notes/).

The fixed-truth limit is not the growing-genome coverage/bridging threshold.
Prior-average ML guarantees follow from Bayes optimality under a uniform
prior and a valid reconstruction premise; a per-genome threshold guarantee
for a specified estimator remains open. Strand-collapsed molecule
identifiability (P2 alone is insufficient) and weaker length penalties
are further directions, not prerequisites to the present result.

## Read the results and proofs

In the public Lean notation, a nonempty `ReadSample S L` stores `R.size`
and sampled starts, with positivity part of its type; a `Population S L` is the unique uniform-start law
of the truth. Both use `R.likelihood D`, meaning exact multiset
probability and expected log likelihood, respectively. The principal
statements start with `known_length_conjecture_false` and
`finite_version_true`. The three population statements are
`population_version_true` (with historical bridging),
`population_version_true_without_bridging` (the stronger Gibbs result),
and `population_version_unique` (uniqueness up to rotation at known
length, without a primitivity assumption). The bounded-length extension
`population_version_unique_bounded_length` assumes primitivity and allows
all competitors strictly shorter than twice the truth. The `decay_rate`
theorem connects the known-length population uniqueness result to
finite-sample comparison, with exponentially small failure probability
for each fixed same-length competitor. The exact criterion is exposed in
`decay_rate_iff_identifiable` and `population_version_unique_iff_identifiable`;
`same_length_nonidentifiability_persists` gives the fixed tied competitor,
and `same_length_population_identifiability_without_bridging` gives the identifiable but
unbridgeable family at every read length L ≥ 2 and genome length G ≥ L+2. The doubled genome marks the sharp length
boundary; the primitive AACAG/AAGAC pair demonstrates failure of
identifiability even at known length without bridging. The exact endpoints are
bounded_length_population_unique_iff_identifiable,
bounded_length_decay_iff_identifiable,
bounded_length_recovery_iff_identifiable and
geometric_prior_recovery_iff_identifiable. The fixed-truth failure base
is checked in `clean_failure_root` and `noisy_failure_root`, with the
sharp orders in `clean_decay_rate`, `noisy_decay_rate` and
`noisy_error_classification`. The known- and
bounded-length statistical recovery results lead into the unified recovery theorem and its
unrestricted-length and geometric-prior contrasts. The technical indexed
representation remains losslessly accessible.

- [Paper PDF](https://ottojung.github.io/assemblyp1/assemblyp1-white-paper.pdf)
- [MainResults.lean](../AssemblyP1/MainResults.lean) — short explicit formal statements.
- [Headlines.lean](../AssemblyP1/Headlines.lean) — extended index with all formal endpoints.
- [Verification index](verification.md) — claims, proof declarations and limits.
- [Research archive](../archive/) — historical records, not the current answer.
