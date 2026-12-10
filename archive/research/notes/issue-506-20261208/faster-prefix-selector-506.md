# Faster certified selectors with no illicit minimax-count input

Issue #506, round 3. Analytical refinements of the independently
reviewed finite-list selector. They do not change its constant-factor
guarantee or prove a deterministic universal noisy assembler.

## 1. Binary search for a safe prefix

Let k* be a prefix size containing truth whose minimax risk at the
held-out sample count m is <=δ/8. All smaller prefixes also have
risk <=δ/8 by restricting the decision rule and redirecting outside
outputs. The original multiplicative-weights certificate has two
properties on its simultaneous good estimation event:
(i) every prefix <=k* certifies; (ii) every certified prefix has
true risk <=δ/2+α. No assertion of monotonicity above k* is needed.

Start lo=0, hi=M. Query the upper midpoint; if certified set lo=mid,
otherwise hi=mid-1. At every step, either lo>=k* or hi>=k*,
since a rejected prefix must be >k*. Termination gives lo>=k*.
Return the stored certified mixture at lo. At most ceil(log2(M+1))
prefixes are queried, rather than all M. Estimate training risks
with the original conditional Hoeffding argument using a deterministic
upper bound on the total number of queried rounds/hypotheses (or
retain the larger original M² T_max budget). Adaptively chosen prefix
indices do not invalidate this argument: each new risk estimate is
conditionally sampled after its query has been fixed.

This is a drop-in reduction in computational work; it requires no
statistical relaxation. Ties use a fixed order, and if no prefix
certifies outside the guarantee regime return fallback.

## 2. Variance-sensitive Hellinger certification

For a pair P,Q, draw Y from (P+Q)/2 and evaluate
\[
 Z(Y)=1-\frac{2\sqrt{P(Y)Q(Y)}}{P(Y)+Q(Y)}\in[0,1].
\]
Its mean is h=H²(P,Q), and Var Z<=h. At any threshold
0<τ<=1/16, draw
\[
 R=\left\lceil C\tau^{-1}\log(8M^2/\delta)\right\rceil
\]
independent samples. Compute each Z to absolute error <=τ/8
by rational bisection on the square-root ratio in [0,1].
Certify the pair if the approximate mean is >=2τ.

If h<=τ, a false certificate requires the exact mean >=15τ/8,
an upward deviation >=7τ/8; Bernstein gives exp(-c R τ).
If h>=4τ, rejection requires exact mean <17τ/8, a downward
deviation at least a constant fraction of h; the bounded-variable
lower-tail Chernoff/Bernstein bound gives exp(-c R h)<=exp(-c R τ).
Thus with probability >=1-δ/8, simultaneously for all pairs,
every distance >=4τ passes, and every passed pair has distance >τ.
Gray-zone behavior is irrelevant. This replaces the previous
O(τ^-2 log(M/δ)) Hoeffding sample count with O(τ^-1 log(M/δ)),
a full factor 1/τ improvement. Bounded sampling and approximation
error are charged as in the original proof.

## 3. A substantially faster log-competitive alternative

The round-3 selector worker proposed a Hellinger-only alternative
but set its threshold using the unknown optimum s; that is not a
valid length-blind algorithm. Repair by setting the threshold from
the actual held-out m and list size M:
\[
 t=\lceil\log_2(1/\delta)\rceil,\quad
 u=t+\lceil\log_2\max(2,M)\rceil,\quad
 \tau=4u/m.
\]
Return fallback if τ>1/16. Certify each pair as in §2 and
take the longest prefix with all its pairs passing; ML within
it on the independent held-out block. Cache each pair certificate
and binary search prefixes (here monotone even off the good event).

If the prefix containing truth admits a risk-δ rule at s samples,
every pair in that prefix satisfies
\(h\ge1-\exp(-(t-2)\log 2/(2s))\) for dyadic δ (round down
non-dyadic δ with constant amplification overhead).
For \(m\ge C s u/t\) and \(m\ge64u\), sufficiently large absolute
C ensures h>=4τ, by the same affinity argument as the companion
note. The true prefix certifies. Within any certified prefix
h>τ, and ML error is bounded by
\(M e^{-m\tau}=M e^{-4u}\le\delta/8\).
Training failure <=δ/8 plus bounded sampling coupling <=δ/16.
No input s or B is needed.

This is a polynomial-time selector with guarantee
\(m=O(s(1+\log M/\log(1/\delta))+\log(M/\delta))\);
it trades at most a logarithmic sample factor for avoiding all
multiplicative-weights rounds. Its Hellinger certification needs
only O(m) simulated **single reads** per tested pair, because
τ^-1 log(M/δ)=O(m). When δ<1/M the sample factor is absolute
and this recovers the high-confidence constant-factor selector.
At fixed confidence and large M the extra log M factor is real
for this proof route; it is not an information lower bound.

At moderate confidence, if all pairs in the full list certify
at this threshold, the original constant-factor algorithm may
immediately run ML and skip minimax simulation. Otherwise use
the multiplicative-weights branch. This fast-path guard never
compromises the guarantee: if it fires, the list contains truth
on the generator's good event and all pairs are certified.
If it does not, the original proof applies. Allocate a separate failure budget to the fast-path certificate (e.g. run both at internal confidence δ/4); constant-repetition amplification absorbs the change in N*. No claim that the
fast path always fires or that this is input-linear time.

## 4. What remains

A deterministic constant-factor noisy selector without simulation,
or a direct explicit sharp noisy rate allowing graded likelihood
comparison, remains open. These improvements concern practical
computation of the theoretical competitor, not the primary
sample-order theorem. Prior finite-list/minimax and concentration
methods are established; this is a refinement of our own selector.
