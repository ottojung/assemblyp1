# Fixed-L scope: one finite-sample and exact-asymptotic estimator

Issue #506, 2026-12-08 UTC. Analytical theorem candidate.
The owner has dropped variable read length as a research goal.
All constants below may depend on fixed L>=2 and the fixed known
rational channel. Genome length remains unknown, and branching
is allowed. The promise is the primitive singleton own-length
complete-spectrum class C(B,L). This note unifies two previous
estimators, rather than seeking a new growing-L bound.

## 1. Result

At every fixed rational informative substitution rate
0<epsilon<=1, epsilon!=3/4, there is a single deterministic
confidence-aware estimator A(n,L,epsilon,delta) with these properties:
- It is given neither the true genome length G nor evaluation
  ceiling B. It runs in O_{L,epsilon}(n+1) word operations,
  including output, with the confidence encoding convention below.
- For all B>=L and 0<delta<=1/8, its maximum error is <=delta
  whenever n>=C_{L,epsilon} B^4 log(1/delta). Together with the
  fixed-L order lower bounds (including epsilon=1), this is
  constant-factor finite-sample minimax competitiveness.
- At every fixed delta in (0,1/8], and n/B^4->t>0, its worst-case
  risk tends to 2 Phi(-sqrt(t I_{L,epsilon})/2), the exact
  unrestricted minimax limit from fixed-L-exact-minimax-506.md.

At epsilon=0 the same algorithm uses a simpler support detector,
requires no confidence input at all, and achieves finite-sample
error <=delta at n>=C_L B^3 log(1/delta) for B>L. For B=L it is
exact with one or more clean reads. It achieves the exact clean
risk limit 2 Phi(-sqrt(t L)/2) at n/B^3->t.

The exact limits depend on the analytical fixed-L lattice theorem
and structural lemmas, not yet Lean-verified. The finite-sample
part has a shorter direct empirical-divergence proof below. The
confidence parameter in the noisy algorithm is essential for a
uniform all-confidence guarantee (see companion impossibility note).

## 2. Algorithm using the entire histogram

Let D=4^L, fixed. Use exact rational observed histogram frequencies
hat q and inverse-channel clean estimate hat p=hat q K^{-1}.
At epsilon=0, K=I. For n=0 return bounded fallback.

In the clean case, first check whether the first read is primitive
as an L-letter circular word and all observed reads are rotations
of it. If so return that word. Otherwise use E={w:hat p_w>0}.
In the noisy case use E={w:hat p_w>2u}, where u is a positive
dyadic number within a fixed factor of
\[
 u=A_{L,\varepsilon}
 \sqrt{\frac{\lceil\log_2(1/\delta)\rceil+
             \lceil\log_2(n+2)\rceil+C_D}{n}}.
\]
Choose A,C_D sufficiently large for the inverse-channel Hoeffding
bound; there is no need to compute a real square root. For instance
compare squared dyadic powers with the rational inside the root.
The additive log(n+2) is for asymptotic inclusion, not a sample
complexity loss. This threshold is used only to find a candidate
length interval, not to recover exact length by rounding its inverse.

If E is empty return bounded fallback. Let m=min_{w in E}hat p_w.
Enumerate all integers h in
\[
 [L,L+\lceil\sqrt n\rceil]\ \cap\
 [9/(10m),11/(10m)].
\]
For each h, round h hat p_w to an integer on E, set other counts
to zero, and retain only positive-on-E integer spectra of total h
with balanced strongly connected support and primitive singleton
fibre. Use the direct BEST validator described below; invalid spectra are
discarded. One candidate per h. The exact channel gives its noisy
law q_h.

Score every retained candidate using the **entire** observed
histogram, not an independent second block. Score = sum_y n_y log
q_h(y). If a positive observed count has candidate probability zero
the score is minus infinity. For other terms approximate each
log probability to absolute error <=1/n², so the total score error
is <=1/n. Select a maximizer of the approximate score with a fixed
tie rule, spell via Hierholzer, and fallback if there is no usable
candidate. The sample splitting of the earlier asymptotic estimator
is unnecessary: a selected wrong candidate must beat truth within
score slack 2/n among a deterministic comparison class, irrespective
of how the list was generated.

## 3. Candidate inclusion and length cap

The count-one theorem gives min_{p_w>0}p_w=1/G for every truth.
For clean reads let the good event be
||hat p-p||_infty<=1/(10B). Its failure probability is <=
2D exp(-c n/B²) by bounded-coordinate Hoeffding. On it all
positive coordinates are observed, no zero coordinate is observed,
and E is exactly the true support. For noisy reads use
||hat p-p||_infty<=u. The choice of A,C_D yields failure <=
min(delta/4,(n+2)^(-2)) by coordinatewise Hoeffding and union bound.
If u<=1/(10B), threshold 2u excludes zeros and retains positives.
On either good event m differs from 1/G by <=1/(10G), since the
minimum is 1-Lipschitz on a common finite support. Consequently
G lies in the proposed interval, every proposed h<= (11/9)G<2G,
and h=G rounds to the exact spectrum. In the clean case the
full-length shortcut is correct on this good event, even for
G>L: if support is contained in the rotations of a primitive
L-word, those rotations have distinct (L-1)-prefixes. Indeed two
equal length-(L-1) windows force equal missing letters by the
common letter multiset, hence equal full rotations. The support
is contained in a directed simple cycle; a nonempty balanced
circulation on it must use the entire cycle with equal counts.
Primitivity then forces G=L. If G=L initially, the shortcut is
always correct, without conditioning. Any wrong shortcut at G>L
therefore lies in the complement of this same good event, already
charged in the error bound. Alternatively, each primitive L-word
rotation class omits at least one of the G starts when G>L, so
the probability of a wrong shortcut is at most D exp(-n/G) by
a union bound. This alternative bound can also be charged explicitly.

For n>=C B^a log(1/delta) (a=3 clean, a=4 noisy), take C large
enough that G<=L+ceil sqrt n, the good-event failure <=delta/4,
and, in the noisy case, u<=1/(10B). The last fact follows
uniformly in B,delta: write k=ceil log2(1/delta)>=3.
Both k/n and log(n+2)/n decrease beyond n>=C B^a k,
and multiplying their upper bounds there by B² gives
O((k+1+log C+log B+log k)/(C B^{a-2}k)). This tends to zero uniformly
for B>=L,k>=3 as C grows. Thus the log n in the radius does
not cost an extra factor in the sample bound; candidate inclusion
needs only O(1/G) accuracy, not O(1/G²).

## 4. Elementary finite-sample likelihood argument

Use H²(p,q)=1-sum sqrt(p_i q_i). Any two distinct valid spectra
with lengths g,h<=2B have
\[
 H^2(q,q')\ge c_{L,\varepsilon}/B^4
\]
in the informative noisy model. To see this, if clean supports
differ, the sup-norm difference is at least 1/(2B). If supports
coincide and g!=h, the Lipschitz minimum inequality gives
sup difference >=|1/g-1/h|>=1/(4B²). If same length and
distinct rotation classes, the singleton hypothesis forces
different integer counts, hence sup difference >=1/(2B).
Invertibility of the fixed finite channel and H²>=||q-q'||²/8
give the assertion. In the clean model the sharper
\[
 H^2(p,p')\ge c/B^3
\]
holds: differing supports give H²>=1/(4B), different lengths
on common support give
sqrt(2) H>=|1/sqrt g-1/sqrt h|>=1/(2(2B)^{3/2}),
and same-length count differences give H²>=1/(32 B²).
All constants are independent of B and delta at fixed L.

For the full empirical histogram hat q, write D0=D(hat q||q).
For every x>0,
\[
 \Pr[D0\ge x]\le 2D\exp(-nx/D).                 \tag{A}
\]
Proof: for each coordinate i let d_i be the Bernoulli KL
between hat q_i and q_i. Sum_i d_i>=D0, because the sum
of the complementary terms
(1-hat q_i)log((1-hat q_i)/(1-q_i)) is nonnegative by
the log-sum inequality (both totals are D-1). Coordinates
of true probability 0 or 1 are deterministic and interpreted
by continuity. For a binomial empirical frequency, ordinary
one-sided Chernoff bounds on the two sides of q_i give
Pr[d_i>=v]<=2 exp(-nv). A union bound proves (A).
No type-counting factor depending on n is required.

On the good event truth is retained. If a wrong candidate
is selected, total log-likelihood score slack is 2/n. Dividing
by n to obtain per-read empirical KL gives
D(hat q||q')<=D0+2/n².
The Hellinger triangle inequality and D>=2H² imply
\[
 H^2(q,q')\le 2D0+2/n^2 .
\]
(Use (a+b)²<=2a²+2b².) Thus distinct-candidate separation
forces D0>=c'/B^a once n>=C B^a log(1/delta).
By (A) the probability is <=delta/2 for sufficiently large
C; adding good-event failure proves the finite-sample bound.
This argument works even when candidate generation and scoring
use the same observations and even for epsilon=1 with zeros.

## 5. Exact fixed-confidence asymptotic risk

At fixed delta and n/B^a->t>0, u=o(1/B) and the good-event
failure tends to zero uniformly over truths. The cap includes
G<=B for large B. A wrong output on the good event must be
a member of C(2B,L) beating truth up to slack 2/n on the
full sample. The uniform local-shell likelihood bound and
Gaussian lattice expansion of fixed-L-exact-minimax-506.md
therefore apply without conditioning on the generated list.
More explicitly the error event is contained in the union
of the good-event failure and the event that *any* fixed
competitor of length <=2B beats the truth at slack 2/n.
The prior uniform upper proof bounds the latter event by
the exact Gaussian risk limit. Independence was only used
in the older algorithm to justify conditioning, and is not
needed for this unconditional inclusion argument.
The minimax lower bound applies to any estimator, including
this confidence-aware one at a fixed confidence. This proves
the claimed exact limits, conditional on the earlier theorem.

## 6. Runtime and confidence representation

The observed histogram has constant dimension at fixed L.
Exact channel inversion uses fixed rational coefficients,
with histogram counts and denominators of O(log(n+2)) bits.
The output cap makes every candidate length O(sqrt n+L);
there are at most that many candidates, including on malformed
or unlucky data. Spectrum rounding, graph validation (without
spelling), and law construction require a fixed number of word
operations per candidate. Computing a positive rational log
to 1/n² accuracy uses O(log(n+2)) word operations by range
reduction and the convergent atanh series, with word size
O(log(n+2)) and a sufficiently large constant multiplier.
The final spelling costs O(sqrt n+L). Total O_{L,epsilon}(n+1)
word operations because sqrt(n) log(n+2)=O(n+1).
Only the selected spectrum is spelled; the algorithm does not
write a full genome for every candidate. At clean B=L one
can check the observed rotation set from the constant-size
histogram.

The confidence input can be the integer exponent k of a dyadic
upper confidence target 2^-k<=delta, with k chosen within one
of log2(1/delta). Clamp k at n+1 and return bounded fallback
if the requested confidence is beyond that cap. With C large
the sufficient sample condition never enters that fallback.
Runtime counts reading the confidence encoding separately if
it is supplied as an arbitrarily long rational; with the
bounded integer exponent convention the word-RAM statement
above is literal. No arbitrary-precision log of delta is needed.

## 7. Status

This is a fixed-L analytical unification. It does not extend
any variable-L claim and does not depend on the later
periodic-mixture generator. The prior fixed-L lower bounds
are sufficient, and the exact leading constant remains the
main mathematical target. Independent audit and complete Lean formalization remain appropriate next steps.
The reference implementation is now algorithms/length_blind_fixed_L.py.
Both modes use the entire histogram and certified fixed-point likelihood
intervals. The executable checks in verify_506_fixed_L_estimator.py
validate normalized forward and inverse channel arithmetic and recover
50 singleton population-histogram cases in each mode. These are exact
algebraic tests, not finite-sample simulations or performance benchmarks. The comparison
uses fixed-L constants; it does not imply practical speed
when L=150, since the full histogram has 4^L coordinates.

## Reference implementation mapping

The clean confidence-free implementation in algorithms/length_blind_fixed_L.py
uses all coordinates, cap L+floor(n^(2/5)), and exact observed-support
validation. Its guarantee is the alternative clean analysis in section 5.4
of fixed-L-pointwise-reliability-506.md, not literally the interval generator
in section 2 above. Both have input-linear fixed-L runtime and the same
statistical order. The noisy confidence-aware path implements the interval
generator.

### Clean implementation mapping

The reference implementation deliberately uses the clean branch of the
pointwise-reliability construction: all coordinates are rounded, the cap
is L+floor(n^(2/5)), and candidates must match observed support.
Its finite-sample and exact asymptotic guarantees are justified by
fixed-L-pointwise-reliability-506.md. The alternative clean interval
algorithm above has the same stated guarantees but is not the exact code.
The verified clean_same_support_gap and clean_support_selection_bound
in SingletonLengthSeparation and UnknownLengthSelection require no
candidate length ceiling on the exact-support event.

### Direct factorial-free validation (round 13)

The reference estimator now uses best_singleton rather than compressed_singleton.
The direct BEST criterion has a kernel-checked equivalence on actual genome
spectra in SingletonBESTValidation.primitive_singleton_iff_validator:
gcd one, at most two outgoing positive types with one light when two,
and treeCount equal to the product of capacities of vertices with exactly
one outgoing type. This follows by cancelling factorials in the existing
BEST formula. The weighted type-tree sum enumerates at most two choices
per nonroot active vertex, tests that all paths reach the root, and sums
products of selected capacities. For fixed L the number of choices is a
constant independent of genome length. All integer products have O_L(log G)
bits. Even elementary Euclidean gcd costs O_L(log G) word operations per
candidate, so the previous O(n+1) word-RAM bound survives the change.
Balance and weak connectivity of the active graph give realizability by
a circular Euler spelling. The implementation of this graph check and
tree enumeration has not been transported into Lean.

The direct validator agrees with the complete circular fibre census and
the old compressed validator on 11,116 bounded spectra, and accepts nine
valid spectra with counts up to 10^100 without factorial evaluation.
All 50 existing population-histogram estimator cases pass after switching.
The compressed-cactus result remains important for the asymptotic ray
classification, but is no longer a dependency of finite-sample validation.
