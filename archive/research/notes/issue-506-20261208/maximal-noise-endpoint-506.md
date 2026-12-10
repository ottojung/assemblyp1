# Corrected maximal-noise endpoint bounds and a length-blind near-full regime

Issue #506, 2026-12-08 UTC. Analytical proof candidate. Complements
fixed-L-maximal-noise-506.md. The exclusion channel at epsilon=1
is informative but has zeros, so the previous positive-entry KL
argument cannot simply be continued to this endpoint.

## 1. Exact adjacent-length laws

Let \(S_g=A^{g-1}C,\ S_h=A^{h-1}C,\ h=g+1\ge L+1\).
Both are primitive singleton spectra at read length L: exactly one
C in the entire circle fixes the word up to rotation. At epsilon=1
the channel uniformly emits one of the three letters other than
its input. For a noisy L-word y write X=N_C(y). Then
\[
 q_g(y)=
 \begin{cases}
 3^{-L}(1-X/g),&y\in\{C,G,T\}^L,\\
 3^{-L}/g,&y\text{ has exactly one A},\\
 0,&y\text{ has two or more A's}.
 \end{cases}
\]
In the second case the position of the A is the unique possible
defect position, and all other outputs are non-A, with no further
restriction. Its total mass is \(L/(3g)\), not \(2L/(3g)\).
The earlier endpoint worker's extra condition on the very
position containing A was erroneous. This corrected law sums to one.

Since h>L, q_h is strictly positive on both relevant support
pieces. The one-A part of \(\chi^2(q_g,q_h)\) is exactly
\(L/(3g^2h)\). The no-A part is
\[
 \frac1{g^2 h^2}
 E_{X\sim\operatorname{Bin}(L,1/3)}
       \left[\frac{X^2}{1-X/h}\right].
\]
For X<=2L/3 the integrand is <=3X²; its expectation is O(L²).
For X>2L/3, the integrand is <=L² h/(h-L)<=L²(L+1),
and this event has probability <=exp(-2L/9) by Hoeffding.
Consequently the entire expectation is O(L²) with an absolute
constant, uniformly h>=L+1. This avoids the spurious extra L
factor from replacing the denominator by its minimum everywhere.
Hence for every B=h>=L+1,
\[
 D(q_{B-1}\Vert q_B)\le\chi^2(q_{B-1},q_B)
 \le C L/B^3,\qquad
 N^*(B,L,1,\delta)\ge c\frac{B^3}{L}\log(1/\delta).
\]
Use Bretagnolle-Huber binary testing and g=B-1>=B/2.
In particular at B=L+1 the uniform endpoint lower is
Omega(L² log(1/delta)), not just Omega(L log(1/delta)).
It does not give the positive-noise B^4/L order.

## 2. Full-length endpoint bracket

For \(S_C=A^{L-1}C\) and \(S_G=A^{L-1}G\), their one-A
components coincide exactly (mass 1/3). For no-A outputs their
densities relative to uniform are \(a=1-N_C/L\) and \(b=1-N_G/L\).
With H²=1-affinity,
\[
 H^2(q_C,q_G)=\frac12 E(\sqrt a-\sqrt b)^2=\Theta(1/L).
\]
For the lower bound, factor the squared difference and use
\((\sqrt a+\sqrt b)^2\le4\) and
\(E(N_C-N_G)^2=2L/3\). For the upper bound use the event
\(N_C,N_G\le2L/3\), where a,b>=1/3 and the denominator
is >=4/3. The complementary event is exponentially small by
Hoeffding and the squared difference is <=1. Binary testing
via affinity gives Omega(L log(1/delta)) uniformly for L>=2
(adjust constants for finitely many small L). The full-length
cyclic moment estimator gives O(L log(L/delta)), also at
epsilon=1 by invertibility and bounded inverse statistics.

The two-defect spacing family from the positive-entry lower
bound is NOT hard at epsilon=1: with probability 1/9 both
defects emit A and their spacing is revealed. Thus its Fano
argument cannot establish the log L factor here. The exact
full-length order at constant confidence remains open.
At delta<=1/L the bracket matches to absolute constants.

## 3. A narrow length-blind competitive endpoint regime

Let \(k_{\max}(L)=\lfloor L/(12\lceil\sqrt{\log_2(2L)}\rceil)\rfloor\).
At epsilon=1 enumerate h from L to L+k_max. For each h
use the six-moment reconstruction, averaging all valid
translations of each tuple within the observed read.
Writing k=h-L, valid count >=h-6k>=h/2. As in the earlier
partial-moment proof, conditional noise variance is O(1/h),
since each translated bounded product intersects only a
constant number of others. The conditional mean differs
from the full cyclic mean by O(k/h), so start variance is
O(k²/h²). Hence generation of the true candidate costs
\[
 O((h+k^2)\log(h/\delta))
 \le O(L^2\log(1/\delta)).
\]
The latter uses k²=O(L²/log(2L)), h comparable to L,
and delta<=1/8. Validate each candidate at its own h.

For B>L in this cap, the adjacent-length lower in section 1
pays for generation plus the certified finite-list selector.
The algorithm knows neither B nor G. To cover the B=L
boundary at high confidence as well, use a threshold
\(T=K L^2\lceil\log(16/\delta)\rceil\). Below T run the
full-length moment estimator, above T generate candidates
and use the selector. At B>L, n>=C N* implies the second
branch. At B=L, delta<=1/L, the matching full-length
bracket pays for the first branch; for n>=T the generator
is affordable and the certified prefix through L contains
the truth. Thus constant-factor competitiveness is proved
for B in this restricted cap with B>L, and for B=L at
delta<=1/L. For B=L at general confidence the same algorithm
has at most a logarithmic competitive factor.

This is a restricted endpoint result, not a uniform all-length
epsilon=1 theorem. The channel is a mathematical stress test
rather than a realistic biological sequencing regime.

The exact reference script independently enumerates the channel laws at L=2..7 and g=L,L+1,2L, verifying all 18 laws, normalization, chi-square decomposition, and equality of one-A components for the two defect colors.
