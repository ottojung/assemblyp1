# Competitive noisy reconstruction in additional short/intermediate-read regimes

Issue #506, 2026-12-08 UTC, round 5. Analytical extension of the
variance-guided generator and certified selector, not a universal
noisy minimax formula. The point is to obtain uniform-in-L guarantees
at **every** informative fixed positive noise rate in additional
regions beyond the near-full moment regime.

## 1. General symmetric active-letter contrasts

Write p=epsilon/3 and lambda=1-4p!=0. At an isolation step
with k>=2 active letters H, choose an arbitrary rational z and
the following inverse statistic for each a in H:
\[
 Z_a(y)=\begin{cases}
 U+(1_{y=a}-1/k)/\lambda,&y\in H,\\
 R,&y\notin H,
 \end{cases}
 \quad U=1/k-Dz,\quad R=1/k+Az,
\]
where \(A=1-(4-k)p,\ D=1-A\).
Its mean under a latent active letter x is 1 if x=a and
0 otherwise, and under an inactive letter is \(1/k+\lambda z\).
This follows from the channel inverse (as in the high-noise
second-interval note). For k=4, inactive letters are absent and
take z=0.

For a fixed latent x, let w=P(Y in H | x). The average second
moment across the k choices is
\[
 Q_k(w,z)=1/k^2+2(A-w)z/k+
 [wD^2+(1-w)A^2]z^2+\frac{w(k-1)}{k^2\lambda^2}.
\]
Here w=A for active letters, and w=kp for inactive letters.
In particular z=0 gives a valid uniform bound for every
informative rate, including epsilon=1.

For lambda>0 the uniform maximum at z=0 is the active w=A;
this is the minimum possible within these symmetric contrasts,
because Q_k(A,z) is minimized at zero.

For lambda<0 and k=2,3, put \(s=-\lambda=4p-1\in(0,1/3]\),
\(w_0=kp>A\), and
\[
 a_k=w_0D^2+(1-w_0)A^2,\qquad
 z_k^*=\frac{s}{k a_k}.
\]
This minimizes the inactive value Q_k(w_0,z).
It also minimizes the worst of both values: at this choice
the inactive value is the larger one.
For k=2, \(a_2=(1+3s^2)/4,\ z^*_2=2s/(1+3s^2)\le1/2\).
For k=3, \(a_3=1-5p+7p^2\), and
\(3a_3-s=(3p-1)(7p-4)\ge0\) for 1/4<=p<=1/3,
so \(z^*_3\le1\).
The coefficient of w in the original moment expression is
\[
 U^2-R^2+(k-1)/(k^2\lambda^2)
 =-2z/k+(1-2A)z^2+(k-1)/(k^2\lambda^2).
\]
At z=z*, for k=2 it is >=-1/2+9/4>0
(as A<=1/2), and for k=3 it is >=-2/3-1/2+2>0
(as A<=3/4). Thus the larger w indeed dominates.
All these choices are rational at fixed rational epsilon.

Define q_k as the resulting worst moment:
\[
 q_k=\begin{cases}
 1/k^2+A(k-1)/(k^2\lambda^2), &\lambda>0,\ k<4,\\
 1/k^2+w_0(k-1)/(k^2\lambda^2)-s^2/(k^2 a_k),
      &\lambda<0,\ k<4,\\
 1/16+3/(16\lambda^2),& k=4.
 \end{cases}
\]
This is a valid pointwise bound on k^{-1}sum_a E Z_a^2,
not an assertion about all possible non-symmetric multi-coordinate
estimators. In particular at epsilon=1, q_2=5/3,
q_3=2, q_4=7/4. Set
\(q=\max(1,q_2,q_3,q_4)\) and choose any fixed positive
rational alpha satisfying \(k^\alpha\ge q_k\) for k=2,3,4.
Alpha may be arbitrarily close above
\(\max(0,\log_2 q_2,\log_3 q_3,\log_4 q_4)\).

### A slightly sharper explicit high-rate interval

For lambda<0, q_2=1/4+(1+s)/(8s²)-s²/(1+3s²),
strictly decreasing in s. Its crossing of two is the
unique root s_* in (0,1/3) of
\[
 1+s-11s^2+3s^3-50s^4=0.
\]
At s>=s_*, q3<3 and q4<4, since s_*>0.29 and
q3<=1/9+2/(9s²)<3, q4<=1/16+3/(16s²)<4.
Thus for epsilon>3(1+s_*)/4 and epsilon<1
choose alpha<1 and obtain all-B constant competitiveness
by the previous positive-entry lower-bound argument.
The endpoint epsilon=1 still requires a different length
lower bound. This is a sufficient noise interval for this
specific generator proof, not an information threshold.

## 2. Two complementary isolation potentials

In the exact-parent reconstruction of variance-guided-peeling,
let M(T) be the total conditional second moment under the
known parent distribution. For any coordinate distinguishing
the remaining active parents, the k possible appended factors
satisfy \(\sum_a M(T Z_a)\le k q_k M(T)\).

Rule A (cardinality potential): choose a group of relative
cardinality f with \(M(T Z_a)\le M(T) f^{-\alpha}\),
which exists by Jensen as previously proved. Telescoping
gives M(T)<=h^alpha at correct proposed length h.

Rule B (depth potential): choose the factor with the smallest
M(T Z_a), so M(T Z_a)<=q M(T). No selected coordinate repeats
within one isolation, so there are at most j-1<=L-1 factors
at prefix level j. Thus M(T)<=q^{L-1}.

For each proposed h choose whichever rule has the smaller
a priori bound, with fixed ties. Exact comparisons of the
fixed rational powers are polynomial-bit-time.
Both rules isolate a single parent and vanish on all other
unassigned parents after taking conditional means; a parent
discarded earlier has a zero factor, and already assigned
parents' contributions are subtracted exactly. These are
the same integer-rounding steps as in variance-guided peeling.
The inactive mean need not vanish.

The final child statistic uses an ordinary singleton inverse,
whose conditional second moment is bounded by a fixed
epsilon-dependent constant for any nonsingular rate.
Consequently median-of-means gives a sufficient generation
sample count
\[
 n_1\ge C_\varepsilon h^2\min(h^\alpha,q^L)
      \log(8\min(hL,4^L)/\delta).
\]
There are at most 4hL queries along the correct deterministic
oracle path, but also at most
\(4\sum_{j=0}^{L-1}4^j <(4/3)4^L\) queries, by counting
all possible parent words at each level. This justifies
the smaller log factor (absorb absolute factors).
The exact-path first-error union bound and false-h guards
are unchanged. All guesses h=L,...,n are attempted.
The algorithm does not receive G or B.

## 3. When the minimax lower bound pays for generation

Fix any rational \(0<\varepsilon<1,\varepsilon\ne3/4\).
Use the above generator and the certified selector on independent
held-out observations, with the full-length hybrid for B=L.
For B>L, the lower bound
\(N^*\ge c_\varepsilon B^4/L\log(1/\delta)\)
pays for true length G<=B whenever the following explicit
condition holds:
\[
 L\min(B^\alpha,q^L)\log(8\min(BL,4^L))\le B^2 .
 \tag{P}
\]
Indeed the generation bound is monotone in h and
\(\log(D/\delta)\le C \log(8D)\log(1/\delta)\).
The constant 1 on the RHS may be replaced by any fixed
constant (change C_epsilon accordingly).
The selector needs no B and applies to the prefix of
retained candidates through B. The candidate laws satisfy its
interface: an explicit h-letter circle has a rational noisy read law
evaluated at a given word by summing h products of L known channel
entries divided by h, and can be sampled by a uniform start followed
by independent substitutions. Since h<=n for the peeling list and
h<6L/5 for the moment list, exact likelihood products and bounded
rational sampling have polynomial bit cost, with the same truncation
coupling budget as the selector proof. Keep only primitive singleton
candidates by the validated membership criterion and sort by length.
A fixed rational alpha with the required inequalities can be found
before any data by enumerating positive rationals and checking the
equivalent integer-power inequalities exactly; for the parameter
regions with strict slack choose it below the stated exponent cap. Thus the **same algorithm**
is constant-factor competitive in every parameter pair
satisfying (P); the algorithm does not test (P) using
the unknown B. One can union its candidate list with the
six-moment near-full generator (one or two candidates per
length, deduplicated), and use a polynomial-list version of
the same selector. For positive nonsingular rates use the union with the
six-moment generator, including its full-length h=L candidate.
At B=L use the earlier threshold T=K_epsilon L³ ceil(log(16/δ)):
below T use the full-length estimator, above T the union list.
The moment generator at h=L costs at most O_epsilon(L log(L/δ)),
so is paid above T even when the variance generator at h=L is
not competitive. For B>L, n large enough for the guarantee
exceeds T by the adjacent-length lower bound. The polynomial-list
selector works for M<=2n (adjust constants or confidence cutoff). In the all-B intervals choose alpha<1 and use
the earlier absorption argument directly instead of (P).

In particular if q>1, for any fixed eta>0, all sufficiently
large B and
\[
 L\le (2-\eta)\log_q B
\]
satisfy (P), since L^2 q^L=O((log B)^2 B^{2-eta}).
For q=1 use the cardinality potential with arbitrary
small alpha. Also when alpha<2, the power-law regime
\(L\le B^{2-\alpha-\eta}\) (for positive exponent)
satisfies (P). For a fixed eta the finitely many small B
can be absorbed into the competitiveness constant if desired.
Thus the open middle-noise region is not entirely open:
there are uniform logarithmic-read and sometimes polynomial
short-read regions far from full-length reads. A fixed
rate-dependent constant is allowed; no L-dependent
hidden constant is used.

For epsilon=1 and B>L, replace the RHS of (P) by B
using the corrected \(N^*\ge c B^3/L\log(1/\delta)\)
endpoint bound. The same generator/selector is competitive
where this condition holds. In particular it covers
\(L\le(1-\eta)\log_q B\) and also
\(L\le B^{1-\alpha-\eta}\) when alpha<1.
At maximal substitution alpha can be chosen <1
since q2=5/3, q3=2, q4=7/4. Use the separately
proved narrow near-full endpoint generator as well (union lists),
with its endpoint threshold T=K L² ceil(log(16/δ)), paid for
B>L by the endpoint lower bound.
The B=L endpoint at constant confidence remains open.

## 4. Scope and limitations

The region (P) is a sufficient condition, not a characterization.
At high noise near the singular channel, the known lower bounds
and these generation estimates still leave a wide intermediate
length range. In particular no explicit general noisy sample
order or all-informative-rate competitiveness follows.
The derivation is independent of the unsupported claim in a
worker packet that a fixed coordinate variance bound is a
computational impossibility theorem for all estimators.
The reference check `verify_506_relative_risk_contrasts.py`
verified 4,389 exact rational conditional-mean and moment-bound
identities (all active subsets of sizes 2,3,4 on the 1/400
noise-rate grid, excluding the singular value). It verified
the endpoint values and the crossing lies between eps=0.9739
and 0.974. Bisection gives eps_* approximately 0.9739646377;
the root equation, not the decimal, defines the threshold. Independent review and
Lean verification remain outstanding.
