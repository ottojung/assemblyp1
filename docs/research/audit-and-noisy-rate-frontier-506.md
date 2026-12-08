# Round-2 audit and noisy explicit-rate frontier (#506)

2026-12-07. Research status only. This reconciles the first worker round
and one completed second-round lower-bound packet, and preserves a
new constructive test for near-length competitors. It is not a
claim that the general noisy explicit-rate problem is solved.

## 1. Independent evidence and rejected overclaims

* First-round structural-singleton packet independently proved heavy
  outdegree/indegree <=1 and existence of a count-one edge using the
  kernel-checked gcd-one BEST formula. Root at a vertex with two heavy
  outgoing types. Choose an in-tree by following strictly decreasing
  shortest-path distance to the root; multiplying choices of parallel
  copies at nonbranching vertices gives the tree lower bound
  \(\tau_r\ge\prod_{u:k_u=1}d_u\).
  Each branching vertex contributes factorial ratio
  \((d_u-1)!/\prod_{e\text{ out of }u}c_e!\ge1\), and a vertex
  with two heavy outgoing types contributes at least 3/2.
  This contradicts BEST count one. Reverse the graph for incoming types.
  The excursion proof also immediately excludes three or more outgoing
  types: group excursions of each type into one cyclic block, then
  interchange two blocks while retaining a third as anchor. The cyclic
  order of distinct outgoing labels changes, so the fibre is not a
  singleton. Thus all singleton support vertices have outdegree and
  indegree at most two, and a branching vertex has exactly two types,
  one of count one. This is an additional local restriction, not needed
  for the sharp clean bound. The independent BEST argument supports
  the simpler excursion proof in
  the main research note. The worker's additional census found no
  violation in 95,433 primitive singleton instances.
* The fixed-length-rate packet independently obtained the fixed-L
  noisy B^4 order and count-one lemma. Its clean upper was only B^4;
  that is not an objection to the later sharp clean synthesis, which
  uses a different length-sensitive separation argument.
* The first uniform-noisy-upper packet's Farey method has a correctable
  cap mismatch: its stated cap inequality used untruncated depth
  floor(log2(4U)) and log(8U²/δ), while the claimed sufficient n used
  min(L,floor(log2(4G))) and log(8GL/δ). Do not use that inequality
  unchanged to conclude U>=G. Repair below.
* The first literature packet did not independently prove count-one,
  and its assertion that no prior work contains the precise benchmark
  is not a novelty certificate. The benchmark explicitly quantifies
  one implication for each B, not a common finite n for all B; geometric
  MAP and minimax are distinct. Published sparse population recovery
  (De, Saks, Tang, FOCS 2016, https://eccc.weizmann.ac.il/report/2016/026/),
  unrestricted population recovery (De, O'Donnell, Servedio,
  https://doi.org/10.4086/toc.2020.v016a006; Polyanskiy, Suresh, Wu,
  https://proceedings.mlr.press/v65/polyanskiy17a.html), and Boolean
  multireference alignment (Abbe, Pereira, Singer,
  https://pmc.ncbi.nlm.nih.gov/articles/PMC5947970/) are genuine related
  work. No claim of exhaustiveness or novelty of their general methods.
* The second-round noisy-optimal-rate packet obtained the interpolating
  two-point lower bound below. Its suggested general noisy minimax
  formula is conjectural; in particular #505 parity-cactus lower
  bounds already obstruct a universal B^4/L formula at sufficiently
  high noise. Its displayed third-order Taylor remainder is not
  sufficient for the near-length asymptotics by itself; use the
  factored difference identity below instead.
* The other second-round independent reviews are separate packets;
  do not treat their incomplete execution as mathematical approval.

## 2. Interpolating noisy lower bound

For B>=2L, let g=B-1,h=B and use the adjacent one-C circles.
The clean KL bound and data processing give the clean term
\(\Omega((B^3/L)\log(1/\delta))\) at every noise rate.
For \(0<\varepsilon<1\), \(\varepsilon\ne3/4\), let
\[
 v_\varepsilon=\chi^2(K_C\Vert K_A)
 =\lambda^2\left(1/(1-\varepsilon)+3/\varepsilon\right).
\]
Under the all-A noisy product law P0 define
\(Z=\sum_{j=1}^L(P_j/P_0-1)\), so E Z=0 and
E Z²=L vε, and \(q_g=P_0(1+Z/g)\), \(q_h=P_0(1+Z/h)\).
Because h>=2L, \(q_h\ge P_0/2\), so
\[
 \chi^2(q_g,q_h)\le 2L v_\varepsilon/(g^2h^2).
\]
Combining the two KL bounds with binary testing yields, with an
absolute c>0,
\[
 N^*\ge c\max\{B^3/L,\ B^4/(L v_\varepsilon)\}\log(1/\delta).
\]
At ε<=1/2, \(v_\varepsilon\le 8/\varepsilon\), giving the lower
bound \(c' (B^3/L)\max(1,\varepsilon B)\log(1/\delta)\).
This describes a clean-to-noisy transition; not a matching general
upper bound. At fixed ε>0 it agrees with the earlier order.
At B>L but B<2L use the general clean lower and the positive
rε product-background bound from the competitiveness note.

For fixed L and fixed informative ε in (0,1), Z is bounded, and the
exact difference identity
\[
 H^2(q_g,q_h)=\frac{(1/g-1/h)^2}{2}
 E_{P_0}\left[\frac{Z^2}{(\sqrt{1+Z/g}+\sqrt{1+Z/h})^2}\right]
\]
gives \(H^2\sim L v_\varepsilon/(8g^2h^2)\) as h=g+1→∞.
Likewise expand \((1+w)\log(1+w)=w+w^2/2+O(w^3)\)
at \(w=(q_g-q_h)/q_h=Z(1/g-1/h)/(1+Z/h)\), under q_h;
the linear term integrates to zero, and the remainder is
relative O(max|w|). Thus \(D(q_g\Vert q_h)\sim L v_\varepsilon/(2g^2h^2)\).
No uniform varying-L asymptotic is asserted here.

## 3. Repaired generic length-blind polynomial estimator at all informative rates

For any fixed rational ε in [0,1] except 3/4, let
\(b=(1-\varepsilon/3)/|\lambda|\), \(D(u)=\min(L,\lfloor\log_2(4u)\rfloor)\).
Define U as the largest integer u>=L satisfying
\[
 n\ge 32u^4 b^{2D(u)}\,\left\lceil\log(8uL/\delta)\right\rceil
\]
(using a conservative integer logarithm bound and adjusting absolute
constant; if none return fallback). This monotone cap is computed
without G or B. If the inequality holds at G, U>=G. Set
\(t=1/(4U^2)\). Every true clean cylinder probability is a rational
of denominator <=G<=U; distinct rationals of denominator <=U
are separated by at least 1/U². Estimate it by the ordinary
product inverse statistic using all n reads and decode to the
unique rational within t, or abort on failure. Each fixed query
failure <=2 exp(-n/(32U^4 b^{2D(U)})), by Hoeffding. Use
the #505 prefix isolation procedure with rational weights,
subtracting previously assigned exact rational contributions
after decoding the total cylinder. Enforce nonnegative decoded
child weights of denominator <=U, consistency, total one and
at most U positive types. On the exact oracle path <=4GL
queries; first-error coupling and the defining U inequality
give failure <=δ. The corrected cap uses precisely the same
depth/log expression in its definition and its sufficient bound
at G, so there is no cap overshoot gap.
A count-one edge ensures the largest reduced denominator of the
recovered law is G. Multiply by it and validate integer balanced
connected counts before spelling; on invalid input abort with
bounded fallback. Rational grid decoding can simply enumerate
denominators 1..U and nearest numerators (polynomial, since U<=n),
no continued-fraction subtlety. Thus one length-blind polynomial-time
algorithm works at every fixed informative rate with sufficient
\(O(G^4b^{2D(G)}\log(GL/\delta))\) samples. This is not minimax-optimal.
For ε<3/4 one could replace plain peeling by variance-guided
peeling with cap U and denominator-grid decoding after subtracting
assigned fractional terms, changing the amplification to U^α
and using median-of-means; the same proof gives
\(O_\varepsilon(G^{4+\alpha}\log(GL/\delta))\).
Keep this generic baseline separate from the competitive list
algorithm, which avoids the denominator precision cost.

## 4. Constructive noisy test for near-length cycle increments

This is a more structural approach to the still-open explicit
noisy minimax rate. Assume known candidate spectra c,d at lengths
g,h=g+Δ, close enough in normalized law that d-c is a
nonnegative integer circulation supported on heavy cycles of
the singleton truth, as in the clean separation proof.
Let their changed cycles have periods p_i. Suppose an integer
lag \(1\le t<L\) is a multiple of all p_i (e.g. one changed
cycle of period p<=L/2, or Δ=1 and t=1).
For any candidate circular spelling, define
\(M_t=\#\{i:S_i\ne S_{i+t}\}\) over circular positions.
It equals the sum over the read spectrum of counts times
\(1_{w_0\ne w_t}\). The inserted periodic cycles contribute
zero at this lag. Thus the two candidates have the same M_t=M.
If one is primitive and t< its length, M>0 (invariance under
shift t would imply a proper power).

For an observed noisy read Y define the unbiased statistic
\[
 T(Y)=\frac1{L-t}\sum_{j=0}^{L-t-1}
 \left(1-\sum_{a\in\{A,C,G,T\}}Z_a(Y_j)Z_a(Y_{j+t})\right),
\qquad
 Z_a(y)=(1_{\{y=a\}}-\varepsilon/3)/\lambda .
\]
Conditional on the clean read, distinct coordinates' channel
noise is independent and each summand has the clean mismatch
indicator as expectation. The conditional mean of T is the
average of mismatch indicators in the latent read; under
a length-k genome its expectation is M/k. Each summand
has bounded absolute size Cε. Two summands are conditionally
independent unless their coordinate pairs share an endpoint;
each pair shares an endpoint with at most two others.
Hence conditional variance of T is <=Cε/(L-t).
The latent number of mismatches in a read is at most M (the
L-t circular starts are distinct) and has expectation
(L-t)M/k. Its variance is at most its second moment, bounded
by (L-t)M²/k. Total variance of T is therefore
\[
 \operatorname{Var}_k T\le \frac{C_\varepsilon+M^2/k}{L-t}.
\]
The expectation gap is \(M\Delta/(gh)\).
For comparable g,h≈G, median-of-means threshold testing midway
between these known means distinguishes the two candidates with
both errors <=δ using
\[
 O_\varepsilon\left(
   \left[\frac{G^4}{(L-t)M^2\Delta^2}
        +\frac{G^3}{(L-t)\Delta^2}\right]\log(1/\delta)
 \right)
 \subseteq O_\varepsilon\left(\frac{G^4}{(L-t)\Delta^2}\log(1/\delta)\right)
\]
samples and O(nL+G) word operations for fixed rational noise
(the summands use a constant denominator and bounded counters).
For t<=L/2 this matches the one-defect B^4/L length-testing
order, with a quadratic improvement in Δ. It is a rigorous
binary test for this structural subproblem, not a uniform
reconstruction theorem. Several distinct changed periods can
have lcm exceeding L; a general replacement test or a
different proof of noisy separation remains open. Also
the noisy candidate generator does not by itself guarantee
all wrong candidates satisfy the clean closeness hypothesis.
This identifies concrete next obstacles rather than claiming
a solved explicit noisy rate.


## Independent clean review received at 16:56 UTC

The isolated second-round clean reviewer checked the original uniform
clean theorem and the new all-length extension. They found the structural,
monotone-count, periodicity and Hellinger lemmas sound, and also checked
the new chain representative, two-read support generation, variance-adapted
Bernstein, guarded length cap and penalized likelihood arguments.
No blocking mathematical counterexample or gap was found. They requested
an explicit shortcut probability union term in the earlier note (now
added), and cautioned that the older input-linear word-RAM log table
implementation is still proof-sketch level; the new all-length result
claims polynomial bit time only. This is independent analytical review,
not kernel verification. Other reviews remain incomplete.


## Round-3 reconciliation

The completed independent competitiveness and new-clean/variance
reviews found no fatal mathematical gap. Clarifications are now
incorporated into the corresponding research notes. In particular
the finite-list selector is independently checked as a proof,
not an implementation or kernel theorem, and variance-guided
peeling was independently checked including its first-error coupling.

Do not promote the round-2 improve-noisy worker's claimed
unconditional L-competitive plain-ML selection: its proposed
uniform Hellinger lower bound is supported only by small examples
and a special pair, not a general proof. Its small-Delta
amplification argument also cannot simply absorb a positive power
of G into a constant sample order. The new cross-validated
periodic test gives a rigorous restricted separation instead.

New round-3 proof candidates:
* full-length-noisy-sharp-506.md: sharp full-length noisy minimax
  and hybrid extension of the competitiveness theorem to B=L;
* parity-padding-stretch-506.md: extend parity hard pairs to
  composite odd lengths, arbitrary common padding, and spaced
  long-read families;
* cross-validated-periodic-test-506.md: noisy separation for
  multiple short changed cycles without requiring a short lcm;
* fixed-L-maximal-noise-506.md: fixed-L sharp order at ε=1.
These are not yet independently audited or Lean-verified.


## Round-4 reconciliation (2026-12-08 UTC)

The independent round-3 full-length audit found the Fano lower bound,
moment estimator, phase identities and CRT alignment sound as analytical
arguments. Certified numerical precision remains an implementation
obligation. The earlier parity/stretch, cross-validated periodic test
and near-full estimator were also independently audited, with no
load-bearing mathematical contradiction found under their dependencies.
The new round-4 proofs still require independent review.

New analytical candidates:
- branch-compressed-singleton-506.md: exact graph criterion and linear-time validation;
- heavy-cycle-runs-506.md: periodic run packing and lap-edit bijection;
- six-moment-near-full-506.md: degree-six phase recovery, competitiveness
  for 5B<6L at every fixed informative 0<epsilon<1;
- high-noise-second-interval-506.md: all-B competitiveness at fixed
  rational epsilon in [39/40,1);
- maximal-noise-endpoint-506.md: corrected uniform B^3/L lower bound
  and restricted near-full competitive regime at epsilon=1.

The formal-structure worker produced partial Lean lemmas for the
nonbranching case and a conditional heavy-degree consequence, but did
not establish the singleton heavy-degree lemma end-to-end. We have
not imported its partial file or promoted it to a headline.

Do not adopt the prior high-noise worker's claimed exact
one-coordinate threshold or its erroneous linear-in-query-count
Fourier sample factor. The explicit new contrasts suffice for the
stated interval. The prior endpoint worker's one-A support condition
and mass are corrected by the exact enumeration in the endpoint note.
No general explicit noisy rate or all-noise competitiveness is claimed.


## Round-5 reconciliation (2026-12-08 UTC)

The independent audit of commit 2913031 checked branch compression,
heavy-cycle runs, six-moment phase reconstruction and maximal-noise
endpoint laws. It found no blocking counterexample in its reviewed
proof arguments or bounded tests. It requested explicit BEST
conventions and clearer directed-cycle reasoning; numerical
phase precision is still an implementation obligation. A separate
partial census checked 10,745 fibres and 4,536 lap edits; an extra
targeted lap deletion scan passed 834 deletions. These are not
kernel proofs. The endpoint, lower-bound and beyond-near-full
workers did not close the remaining general noisy frontier.
Do not adopt the beyond-near-full worker's single-largest-gap
placement count as an equality (multiple gaps may admit placements);
the union-bound placement inequality used in the six-moment proof
is valid. Do not adopt the lower-bound worker's clean B³/L
claim near B=L: the correct clean all-length formula is
B²(B−L)/L; noisy positive-entry B⁴/L is valid.

New round-5 research proof candidates and checks:
* clean-linear-all-lengths-506.md: deterministic uniform
  input-linear clean reconstruction at the sharp minimax order
  across every B>=L; eight end-to-end reference cases, incomplete
  first support case and 177 bounded log checks passed.
* branch-packing-506.md: (b+1)(L+1)<=3G for the number b of
  out-branching vertices; 26,176 singleton spectra and 16,705
  expanded cycles checked.
* relative-risk-selector-506.md: replace additive δ^-4 dependence
  of simulation count in moderate-confidence MW selector with
  δ^-2 (up to logs), binary-search prefixes and deterministic
  final plurality. Exact-risk toy check passed.
* short-read-noisy-competitiveness-506.md: optimized symmetric
  active-letter contrasts and dual depth/cardinality potential.
  Explicit additional competitive read-length regimes at every
  fixed positive informative rate; second all-length interval
  improved to eps>0.9739646377 (defined by exact root).
  4,389 exact rational contrast checks passed.

The new claims await independent review and Lean verification.
The explicit general noisy minimax formula and general high-noise
competitiveness remain open. No manuscript claim promoted.


The round-5 independent selector/short-read audit found no blocking
arithmetic error in the relative-risk proof or the optimized contrasts.
Its interface, freshness and fallback clarifications are incorporated.
The generator's older exact-parent machinery and the information
lower bounds remain explicit dependencies of that proof.


The independent packing reviewer accepted the expansion and
summation but raised a substantive window-realization objection.
The response is now explicit: one de Bruijn edge is a full
L-nucleotide word, and overlap implies its coordinates equal
the corresponding periodic cycle restriction even if the next
actual graph edge leaves that cycle. This does not require L
consecutive graph edges on the cycle. The response awaits
independent re-review; do not describe the theorem as fully
audited or Lean-verified.

The independent clean-linear reviewer found no blocking runtime or
likelihood-independence contradiction. The exact imported statistical
lemmas, split sizes, shortcut and confidence guard, rounded-balance
rejection, Hellinger convention, concentration event bounds and total
failure budget are now explicit. The imported statistical results
remain analytical dependencies; the suffix-tree implementation and
full Lean verification are not completed.


## Round-6 reconciliation (2026-12-08 UTC)

New proof candidates (all analytical, not Lean-verified):
- rational-six-moment-reconstruction-506.md: exact rational projected
  feature-space multiplication matrices and exact mixed-correlation
  shift alignment replace numerical phase roots. Six raw cyclic-moment
  reconstructions and 23 projected-oracle cases passed. Odd h uses
  degree five; a full-rank color-shift class uses degree-three
  color-indexed moments. The uniform all-genome near-full cap is
  unchanged (5B<6L).
- fixed-L-exact-minimax-506.md: exact minimax Gaussian lattice risk
  limit at fixed L, B->infinity: scale B^3 and information L in the
  clean case, scale B^4 and finite positive ray-information minimum
  at every fixed rational informative positive rate, including 1.
  A length-blind deterministic input-linear (fixed-L) estimator
  attains the same limit, with neither B, G nor delta as input.
  This is a sharp leading-constant result, not just a sample order.
- fixed-L-information-examples-506.md: exact L=2 ray optimization
  at epsilon=1/4 and 1/2; at the singular rate approached from
  either side, I_{2,epsilon}~256 lambda^4, with the two-run ray
  minimizing for sufficiently small |lambda|. This contradicts
  extrapolating the one-defect coefficient to all noise rates.
  The census checked 7,442 ray increments, and the L=2 exhaustive
  finite computations use the analytical representative bound.
- annihilating-recurrence-noisy-506.md: a quadratic residual
  statistic separates close length pairs without a common short
  period, whenever the sum of distinct changed periods P<L.
  For bounded G/L and Delta<=L/2 it attains the target inverse
  Hellinger order G^4/(L Delta²), without a log G restriction.

The round-6 practical-runtime worker independently confirmed the
previous fixed-L order-optimal inverse estimator and the high cost
of synthetic relative-risk selection. Its result does not give a
uniform-in-L near-linear selector. The exact minimax limit above
is a stronger new proof candidate, not a claim that the worker
independently audited it.

The maximal-noise worker found that the six-moment near-full
generator costs O(B² log(B/delta)) at epsilon=1, so for B>L
and 5B<6L it is at most logarithmically competitive, and is
constant-factor competitive at delta<=1/L. This is a simple
consequence of the existing uniform B³/L lower bound. The
worker's wording about absorbing log B into a constant at
ordinary confidence must not be used. At B=L the log L gap
at constant confidence remains open.

The middle-noise worker exhibited exact two-coordinate contrasts
at epsilon=0.53 for special active patterns (00 versus 11, and
00 versus 11 and 22). This is evidence that a multi-coordinate
isolation scheme can help when patterns differ in multiple sites.
It is not a uniform block-peeling theorem: arbitrary active sets
may differ at only one coordinate, and a cardinality potential
needs a group-size-aware selection rule and strict exponent slack
to absorb the logarithmic query factor. Do not infer general
middle-noise competitiveness from those certificates.

The full fixed-L exact limit, rational reconstruction, and
annihilator results require fresh independent audit. General
variable-L noisy minimax, all-middle-noise competitiveness, and
uniform-L efficient reconstruction remain open. No new Lean
or manuscript statement is promoted in this integration.


## Round-7 reconciliation (2026-12-08 UTC)

Independent cactus audit: no fatal flaw; clarified compressed
cycle incidence, terminal count-one invariant and general
BEST adapter. Stronger Fine--Wilf packing gives m(L+1)<=G and
(b+1)(L+2)<=3G, with equality examples at L=2. Do not adopt
the review's forced-path edge-disjoint claim.
Independent recurrence audit: conditional binary separation
proof sound on the specified structural domain, not a uniform
noisy result. Independent rational six-moment audit: core
algebra sound; bit-complexity accounting and larger raw-moment
tests remain implementation obligations. Independent exact
minimax audit: clarified the min-Lipschitz argument on common
support; the review's concern about different minimizing
coordinates is not a counterexample. Other audited steps
were found sound conditional on structural lemmas.

New round-7 proof candidates:
- singular-ray-exponent-506.md: fixed-L ordered singular limit
  with effectively computable r_L,J_L, rank and ILP reduction,
  r_2=r_3=2 and 2<=r_L<=L-1 for L>=3. Audit confirmed core
  algebra, requested parametrization clarification, now added.
- odd-four-moment-reconstruction-506.md: odd proposed lengths
  h<4L/3, with constructive four-moment phases, 398 bounded tests.
  This does not expand uniform all-length competitiveness.
- periodic-mixture-generator-506.md: bounded number M of
  expanded periodic cycles of periods <=L, using unbordered
  rotation filtering, moment matrices and exact rational
  orbit reconstruction. O_{epsilon,M}(G² log(GL/delta))
  generation, no common-period assumption; 5 exact cases.
- partial-periodic-mixture-filter-506.md: one distinct long
  period group with explicit placement condition; 13,181
  exact summand checks. This is a restricted truth-specific
  generator, not a growing-L uniform result.
- Exact L=2 ray search at epsilon=3/5 completed: minimum
  36/125 at the two-run family, 989,273 representatives.

No new Lean or manuscript statements. All newer generator
results require independent audit, and general uniform noisy
minimax/competitiveness remains open.
