# Confidence-free noisy reconstruction cannot be uniformly finite-sample competitive

Issue #506, 2026-12-08 UTC. Analytical proof candidate.
Fixed L>=2 throughout, unknown G and no supplied evaluation ceiling B.
This distinguishes exact fixed-confidence asymptotic optimality
from a stronger all-confidence requirement.

## Theorem

Fix any informative positive substitution rate 0<epsilon<=1,
epsilon!=3/4, and fixed L>=2. There is no sequence of estimators
A_n, even computationally unrestricted and randomized, given
n,L,epsilon and the reads but neither B,G nor a confidence
parameter, such that for a finite constant C depending on L,epsilon,
for all B>=L and delta in (0,1/8],
\[
 n\ge C N^*(B,L,\varepsilon,\delta)
 \quad\Longrightarrow\quad
 \sup_{S\in C(B,L)}\Pr_S[A_n\ne S]\le\delta .
\]
The obstruction is stronger: any estimator sequence consistent
at every primitive singleton truth has zero exponential error
rate at some fixed nonbranching primitive truth. The conclusion
does not apply to confidence-dependent estimators or contradict
the exact fixed-confidence Gaussian minimax limit.

## 1. A fixed truth approached by arbitrarily long singleton truths

Take S to be one lap of a ternary de Bruijn Hamilton cycle on
(L-1)-mer vertices, over A,C,G, of length P=3^{L-1}.
Every vertex is distinct, so S is primitive, with singleton
length-L spectrum and nonbranching support. The loop A^L is
not an edge of this Hamilton cycle. For m>=1 form T_m by taking
m laps of the background cycle plus one traversal of the loop.
It has length mP+1, with a unique circular spelling: cut at the
single loop and the rest consists of forced laps. The count-one
loop ensures primitivity. These are legitimate distinct truths
for every m, not powers of S.

The observed laws satisfy
\[
 q_{T_m}=(1-1/(mP+1))q_S+(1/(mP+1))q_{\rm loop}.
\]
For 0<epsilon<1 all observed words have positive q_S.
At epsilon=1, q_S also has full support: for any observed L-word
choose a ternary (L-2)-suffix avoiding its internal symbols,
then at least two preceding letters avoid its first symbol.
The Hamilton successor map permutes the ternary choices for
that suffix (the next vertices must be distinct), so at least
one of those choices also avoids its final symbol. The associated
edge can emit the observed word under the exclusion channel.
This is the same full-support construction used in
fixed-L-maximal-noise-506.md. Consequently
\[
 D(q_{T_m}\Vert q_S)\le
 \chi^2(q_{T_m},q_S)
 =\chi^2(q_{\rm loop},q_S)/(mP+1)^2\to0.
\]
The law is informative, so the distinct clean spectra give
distinct noisy laws, though this strict distinction is not
needed for the upper bound.

## 2. Universal consistency precludes a positive exponent at S

For any estimator sequence consistent at every fixed truth,
let E_{m,n} be the event that the output equals T_m up to
rotation. Under T_m its probability a_n->1 for each fixed m.
Under S its probability b_n is at most e_n=P_S[A_n!=S].
By data processing for KL on the output event (including
independent estimator randomization),
\[
 nD(q_{T_m}\Vert q_S)\ge
 d_{\rm Bern}(a_n\Vert b_n)\ge a_n\log(1/e_n)-\log 2.
\]
If e_n=0 while a_n>0, this contradicts finite KL directly.
Otherwise divide by n a_n and take limsup as n->infty:
\[
 \limsup_{n\to\infty}(-n^{-1}\log e_n)
 \le D(q_{T_m}\Vert q_S).
\]
Let m->infty. The left side is nonnegative and therefore zero.
This proves the stronger assertion. A fixed truth S with
arbitrarily close alternatives in this directed KL sense
cannot have exponential pointwise reliability in any universally
consistent confidence-free procedure.

## 3. Contradiction with all-confidence competitiveness

The fixed-L finite-sample upper bound gives, for the fixed
ceiling B0=P, N*(B0,L,epsilon,delta)<=K log(1/delta) for
0<delta<=1/8, adjusting K for integer rounding.
If the claimed simultaneous competitiveness held, choose
delta_n=exp(-n/(2 C K)) for sufficiently large n. Then
n>=C N*(B0,L,epsilon,delta_n), hence e_n<=delta_n,
a strictly positive exponential rate at S.

The same assumed guarantee implies consistency at every fixed
truth T_m: for each fixed delta>0, N*(mP+1,L,epsilon,delta)
is finite, so eventually the error is <=delta. Let delta
decrease after taking n->infty. This contradicts section 2.
No dependence of T_m on n or unknown constants is needed.

## 4. Clean contrast and scope

At epsilon=0 the background S lacks the extra loop of T_m;
the directed divergence D(q_{T_m}||q_S) is infinite, so the
impossibility proof does not apply. In fact the companion
fixed-L unified estimator proves that the clean model *does*
permit confidence-free finite-sample competitiveness at every
B and delta, using exact observed support and the full-length
rotation shortcut. The noisy version uses confidence to set
the support threshold. It still attains the exact minimax
constant for each fixed delta.

This is not an obstruction to fixed-L polynomial reconstruction,
nor to a confidence-free algorithm attaining the exact asymptotic
constant at every fixed delta separately. It only rules out one
confidence-free algorithm being competitive uniformly over all
B,delta at finite n. It also does not rule out a sequential
procedure with an explicit confidence level; no such procedure
is claimed here. The special epsilon=3/4 channel is excluded
because all truths are indistinguishable. This proof is self-contained
apart from standard KL data processing and the established fixed-L
upper bound. It awaits independent and Lean verification.
