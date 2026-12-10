# Noisy separation by a common annihilating recurrence

Issue #506, 2026-12-08 UTC, round 6. Analytical lemma, pending audit.
This is a binary separation theorem under the clean close-count
hypothesis, not a candidate generator or a uniform noisy minimax result.

Let c,d be primitive singleton spectra of lengths g,h=g+Delta,
g,h comparable to G, and k=d-c a nonzero nonnegative circulation
supported on heavy cycles of c (the close-count regime). Let the
distinct periods of those changed cycles be p_1,...,p_m.
Here a period is the number of edges of the simple cycle; its
bi-infinite spelling is periodic with that period. Write
\[
 A(z)=\prod_{i=1}^m(1-z^{p_i})=\sum_{j=0}^P a_jz^j,\qquad
 P=\sum_i p_i.
\]
Suppose P<L. Let s be the number of nonzero coefficients, and
A_1=sum_j |a_j|. For every fixed informative substitution rate
0<epsilon<=1, epsilon!=3/4,
\[
 H^2(cK/g,dK/h)
 \ \ge\ c_\varepsilon\frac{(L-P)\Delta^2}{G^4 A_1^4 s^2}
 \ \ge\ c_\varepsilon\frac{(L-P)\Delta^2}{G^4\,2^{6m}}. \tag{1}
\]
Constants also depend on the fixed comparability constants for g,h,G.
In particular if Delta<=L/2 and G/L is bounded by a fixed constant,
then this is Omega(L Delta²/G⁴), with no common short period and no
log G requirement. The number of changed cycles is <=floor(g/L)
by heavy-cycle packing, so m is bounded in this regime.
The result also covers every close pair with g<=(2-eta)L for
fixed eta>0: there is one heavy cycle at most, with period <=g/2,
so L-P>=eta L/2, even if Delta is large.

## Proof

Encode letters by distinct integers f=1,2,3,4. On a circular spelling
write its recurrence residual
\(D(x)=\sum_{j=0}^P a_j f(x+j)\).
It vanishes on all windows of each changed periodic cycle, because
one factor of A annihilates the periodic sequence and the shift
operators commute. In the smaller spelling let M=sum_x D(x)^2.
Then M is a positive integer. Indeed each changed cycle occurs in
one run, whose periodic extension agrees with the spelling over at
least L consecutive positions. If every residual were zero, the
linear recurrence of order P (nonzero leading and constant
coefficients, in fact +/-1) would propagate agreement with this
periodic extension forward and backward from P consecutive
positions to every integer position. All circular windows would
then lie on that same cycle, contradicting the unchanged count-one
edge. Thus M>=1.

The number M is a linear statistic of the L-spectrum (evaluate D^2
on the first P+1 positions). All added edge types have residual
zero, so its value is the same in both spellings.

For an observed noisy letter Y, let F(Y), F2(Y) be the bounded
unbiased inverse-channel statistics for f and f². For a noisy read
define, at offset t,
\[
 Z_t=\left(\sum_j a_j F(Y_{t+j})\right)^2
      -\sum_j a_j^2(F(Y_{t+j})^2-F2(Y_{t+j})).
\]
Conditional on the latent read, independent substitution errors
give E[Z_t]=D(t)^2, including diagonal terms. The magnitude of Z_t
is at most C_epsilon A_1². Average over T=L-P valid translations
\(Z=T^{-1}\sum_{t=0}^{T-1}Z_t\).
Two summands are conditionally independent unless their coefficient
supports intersect; each support intersects at most s² translated
supports (offset differences). Thus conditional variance is at
most C_epsilon A_1⁴ s²/T.

The conditional mean of Z is an average of nonnegative residual
squares at T distinct circular starts (since L<=g,h), at most M/T.
Its expectation in a length-b spelling is M/b, so its second
moment is at most M²/(bT). Total second moment of Z is at most
\(C_\varepsilon A_1^4 s^2/T+M^2/(bT)\).
The difference of its means under c/g and d/h is M Delta/(gh).
Cauchy-Schwarz on the difference of densities factored into
the difference and sum of square roots yields
\[
 (E_q Z-E_{q'} Z)^2
 \le 4 H^2(q,q')(E_q Z^2+E_{q'}Z^2).
\]
Combining, and using M>=1 and g,h comparable to G, gives
\[
 H^2\ge c_\varepsilon
 \frac{T\Delta^2}{G^4}\frac{M^2}{A_1^4s^2+M^2/G}
 \ge c'_\varepsilon\frac{T\Delta^2}{G^4 A_1^4s^2}.
\]
The last step uses monotonicity of x/(a+x/G) in x>=1 and
A_1,s>=1. Finally A_1,s<=2^m by multiplying binomials.
This proves (1). For the stated regimes, P<=Delta and also
P<=g/2 because distinct heavy-cycle edge sets are disjoint and
each edge has count at least two. A likelihood-ratio test for
two explicit known candidates therefore attains the corresponding
inverse-Hellinger sample order, using polynomial bit time at fixed
rational epsilon. No common multiple of periods is needed.

## Scope

Unlike the cross-validated template test, this uses only order-two
inverse moments and no noisy classification. It can tolerate
Delta of order L when the number of distinct changed periods is
bounded. It does not handle all close pairs with P>=L, and the
constant can be exponentially bad in m when G/L grows. In
particular it does not show that all candidate spectra produced
by the noisy generator satisfy the clean close-count hypothesis.
The annihilating recurrence is a known elementary algebraic
construction; no novelty of that device is claimed.


The companion verifier checks exact noisy expectation identities in
four L=4 cases, including a period-one/period-two pair of changed
cycles and epsilon=1. All passed. These checks do not independently
establish the general Hellinger bound.
