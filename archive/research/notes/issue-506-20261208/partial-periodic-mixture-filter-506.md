# Partial cyclic-moment filtering of one long period group

Issue #506, 2026-12-08 UTC, round 7. Analytical extension of
periodic-mixture-generator-506.md. It covers additional
singleton spectra with a long expanded cycle, not all B/L.

Fix M and an informative rational substitution rate. Consider
the same mixture of <=M distinct periodic orbits furnished
by the compressed cactus. Suppose exactly one distinct period
p>L is present, with s>=1 orbits of that period; every other
distinct period q belongs to a set Q in {1,...,L-1}.
Write r=p-L and R=6(2s-1). Assume the placement condition
\[
 (|Q|+R)r+\sum_{q\in Q}q < p. \tag{P}
\]
Then the long period group and all remaining short groups can
be recovered from exact raw moments of degree at most
14M-8. Thus the generator and sample bound
\(O_{\varepsilon,M}(G^2\log(GL/\delta))\) of the companion
note apply also to these truths. As before, at positive-entry
informative rates and B>L this generation cost is paid by
the all-length minimax lower bound, and the certified list
selector makes the estimator competitive on the additional
truths. At maximal substitution apply the same restricted
comparison as in the companion note.

For the common case s=1, R=6 and the long component's weight
and invariant vector are obtained by a ratio, with no
multi-atom moment reconstruction needed. In particular
the condition permits p only slightly greater than L
while G is substantially greater than L due to repeated
short periodic components. It does not follow merely from
G<2L or from singleton membership.

## 1. Whole-period residual filter, computed from partial reads

On a hypothetical full p-period define
\[
 D_q(x)=\sum_{t=0}^{p-1}(f(x_t)-f(x_{t+q\bmod p}))^2,
 \qquad F(x)=\prod_{q\in Q}D_q(x).
\]
On every p-orbit of minimal period p, D_q is positive
(because q<p), and invariant under cyclic shift; so F
is a strictly positive constant on that orbit.
The difficulty is that the observer has only L<p
consecutive positions.

For H a product of at most 2s-1 coordinates of the
full-period cyclic moment vector V through degree six,
expand F H as a sum over choices of one anchor t_q
for each residual factor and one cyclic translation for
each V factor. Each summand has the form
\[
 \prod_{q\in Q}(f(x_{t_q})-f(x_{t_q+q\bmod p}))^2
       \prod_{i=1}^{u} f(x_{a_i}),\qquad u\le R,
\]
with every position a residue modulo p. We do not split
the squared differences into separately placed terms yet.

Choose a common cyclic cut b so that the L positions
b,b+1,...,b+L-1 modulo p contain all a_i and each
pair (t_q,t_q+q) in that forward order with **linear**
separation exactly q. A given a_i forbids r choices of b.
A pair at forward distance q<L allows exactly L-q
choices of b (its first position can lie at any offset
0,...,L-q-1), hence forbids r+q choices. Union bound
over all factors forbids at most
\[
 u r+\sum_{q\in Q}(r+q)\le (R+|Q|)r+\sum_q q<p
\]
cuts. A valid cut exists by (P) and can be found by
enumerating p cuts. Relabel positions to read coordinates
0,...,L-1. In particular every compared pair has
ordinary difference q, not q-p.

Now evaluate the expectation of the placed summand using
the recovered raw moments (expand squared differences
only after this common placement). On a p-periodic
component, uniform start makes this equal to the
expectation of the original summand on its full p-circle.
On every smaller q-periodic component in the mixture,
the corresponding squared difference vanishes identically
at the placed coordinates. Hence the expectation is zero
on that component, regardless of the other factors.
This is the central identity: using a common cut preserves
the cancellation on smaller periods. Arbitrarily placing
each individual monomial after splitting differences would
not justify the same cancellation.

Summing over the expanded choices gives exactly
\[
 E_\mathrm{mixture}[\text{placed sum}]
 =\sum_{i:\,p_i=p}\alpha_i F(W_i) H(V(W_i)).
\]
The placed sum need not be cyclically invariant as a
function of the actual L-read; only the displayed
expectation identity is used.

## 2. Recover the long group and finish the short groups

Compute these exact expectations for all monomials H
in the invariant coordinates through degree 2s-1, by
the bounded expansion and placement procedure. They are
moments of a positive measure on s distinct invariant
vectors, with weights beta_i=alpha_i F(W_i)>0.
The Gram and multiplication-operator finite-support
algorithm of periodic-mixture-generator-506.md recovers
all invariant vectors and weights exactly; reconstruct
each p-word by the rational six-moment algorithm.
Then alpha_i=beta_i/F(W_i), since F is constant on its
orbit. For s=1 simply compute beta=E F and each V
coordinate as E(F V_coord)/beta.

Subtract the recovered long p-orbit contributions from
the raw moment table on the L observed coordinates.
The remaining mixture has all periods <=L. Apply the
unbordered-rotation filters and invariant atom solver
from the companion note. At the correct guesses the
residual measure is positive and all weights are exact.
Validate the resulting integer spectrum at its proposed
length and spell the singleton.

The algorithm is not given p, Q or s. At a proposed h,
enumerate all long p with L<p<=h, all short period sets
of size <=M-1, and s in 1,...,M. Keep only guesses
satisfying (P) and the obvious component-count bound.
There are polynomially many guesses for fixed M and
h<=n+L. The raw moments needed by the long-group
calculation have degree <=2|Q|+6(2s-1)<=14M-8
(using s+|Q|<=M for valid guesses; enforce it).
All moment expansions, cut enumerations, linear algebra
and spectrum validation are polynomial-bit-time with
M fixed. At invalid guesses cap every iteration and
rank and reject failed consistency/positivity checks.
As in the companion note, exact moment rounding uses
bounded per-read inverse products only; the potentially
large cyclic filter polynomials are evaluated after
rounding, so they cause no additional sample precision
cost.

## 3. Scope

This handles one distinct long period (possibly multiple
orbits of that period). It does not handle two distinct
long periods, a short period exactly L in the same
mixture, or failures of (P). It is not a claim that all
long-cycle singleton spectra satisfy the condition.
It is useful when a long component is close to a full
read and short repeated cycles explain the remaining
length. The bounded reference will check the placement
identity on exact raw moments, including a case with
p+q>L and nontrivial cyclic wrapping. This is new
analytical work, pending independent audit.



The exact reference verifier checked 13,181 summands in three
mixtures (including two valid singleton spectra with p=9,L=8
and p=10,L=9). 3,717 summands used a nonzero cut or an originally
wrapping filter pair. All expectation identities passed exactly.
The multi-orbit long group test used p=23,L=22 and two long
orbits. This checks the common-cut identity, not a full
long-group end-to-end reconstruction or finite-sample bound.
