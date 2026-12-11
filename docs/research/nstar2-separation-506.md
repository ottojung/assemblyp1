# Same-length and survivor separation at 5% noise: one refutation, one partial proof (#506)

Status: **partial analytical result, independently audited**. Independently audited in `nstar-audit-506.md` (commit `855561a`, 2026-12-11). 
A later audit, `nstar3-audit-506.md`, finds that the proof of Theorem B
holds only for `k* = 2`: for `k* >= 3` equal contiguous marginals do not
make every partial sum vanish (counterexample `0000101`/`0001001` at
`L = 3`). The refutation of same-length `c/h` separation and Theorem B pass with
repairs (`2 lambda^4 = 1.518`; the shipped tilted check used a wrong weight).
Session 49, branch
`research/506-s49-nstar2-20261211`, built on
[nstar-scale-506.md](nstar-scale-506.md) (commit `847c9bd`, not on main,
not independently audited). No Lean formalization, no manuscript claim,
and no claim that milestone 2 is complete.

## 1. Question

In the benchmark of [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
fix epsilon = 1/20. Let N*(B,L,delta) be the unrestricted minimax sample
count for primitive circular singleton-fibre truths of unknown length
h in [L,B]. The packet asks for a uniform-in-L upper bound
N* = O(B^4 t/L), t = log2(1/delta).

[nstar-scale-506.md](nstar-scale-506.md) Sec. 4.4 gives a frequency
pre-filter: at O(B^4 t/L) reads every surviving candidate length is a
multiple of d = h/gcd(c), d >= 2, and every surviving pair has exactly
proportional letter counts. It leaves two conjectures:

* **(i)** same-length separation: distinct same-length primitive
  singleton-fibre truths S,T of length h have KL(q_S||q_T) >= c/h (or
  another bound strong enough for a same-length tournament);
* **(ii)** survivor separation: proportional-composition survivors of
  different lengths have KL >= c L/B^4, plus a parametric estimate of
  the multiplier m in h = m d.

This note answers the packet as follows.

| Item | Status here |
| --- | --- |
| (i), all same-length promised pairs | **REFUTED** as stated (Theorem A) |
| (i), same-length pre-filter survivors (equal composition) | c/h is not supported: exact KL of an explicit promised pair has h*KL decreasing from 5.50 to 1.25 (finite evidence, Sec. 4) |
| (ii), if some 2-window distribution differs (k*=2) | **PROVED** with constant 2 lambda^4, uniformly (Theorem B) |
| (ii), general k* | **PROVED** as KL >= 2 lambda^(2k*)/h'^2; it implies (ii) whenever L <= c log B (Corollary B2), open for larger L |
| N* = Theta(B^4 t/L) for each fixed L | TRUE from recorded bounds (Sec. 6) |
| N* = Theta(B^4 t/L) uniformly in L | **OPEN**; no estimator at the target is obtained |

## 2. Setting and notation

The 5% channel is K(a,a) = 19/20 and K(a,b) = 1/60 for a != b. Write
lambda = 14/15 and K = (1/60) 1 1^T + lambda I. For a circular word S of
length h let W_x(S) be its length-L window at start x,

    p_S(w) = (1/h) #{x in Z_h : W_x(S) = w},     q_S = K^{tensor L} p_S.

The read law of S is q_S. A truth is a primitive circular DNA word whose
own-length L-spectrum fibre is a singleton (one rotation class), L <= h <= B.

For the all-A product law q_A = K_A^{tensor L} and one read position put

    Z_a(y) = K(y|a)/K(y|A) - 1,    v5 = E Z_a^2 = 45472/855,
    beta = E[Z_a Z_b] = 784/855 (a != b),    alpha = v5 - beta = 784/15.

These are exact rationals; `verify_506_nstar2_separation.py` checks the
Gram structure and the identities below. The inverse channel M = K^{-1}
has diagonal 59/56 and off-diagonal -1/56.

## 3. The pre-filter, re-checked

From n iid reads the read-letter frequency estimates K pi, pi = c/h, in
l_inf to O(sqrt(t/(nL))) with probability at least 1 - 2^-t (Hoeffding
per coordinate, then M bounded in l_inf by 60/56). At n = C B^4 t/L this
is at most 1/(100 B^2) once C >= 4 * 10^4.

**Lemma P.** If |pi_hat - pi|_inf <= 1/(100 B^2) and h' in [L,B] admits a
nonnegative integer composition c' with sum h' and
|c'/h' - pi_hat|_inf <= 1/(100 B^2), then c' h = c h'.

Proof. |c'/h' - c/h|_inf <= 1/(50 B^2). Multiply by h h' <= B^2:
|c'_a h - c_a h'| <= 1/50 for every a. The left side is an integer, so
it is zero. Hence h' is a multiple of d = h/gcd(c). If d = 1 then
gcd(c) = h, so c = h e_a, contradicting primitivity; thus d >= 2.

The integer step is checked exhaustively for B <= 10 in the verifier.
Consequently two same-length survivors have *exactly* equal compositions,
and two different-length survivors have exactly proportional ones.

## 4. Conjecture (i) is false

### 4.1 An exact pair

Fix L >= 2, h >= L and distinct letters B, C different from A. Put

    S = A^(h-1) B,    T = A^(h-1) C.

Both are primitive and singleton-fibre: the L-spectrum of S has exactly L
windows containing a single B (one at each offset) and h-L all-A windows.
A word with j B's has jL window incidences of B, while the spectrum has
only L incidences and none with two B's, so jL = L, j = 1; hence it is a
rotation of S. (The verifier checks this exhaustively for small h.)

Every L-window of S contains at most one B, and for each offset i exactly
one window has B at position i. Therefore, exactly,

    q_S = q_A (1 + S_B/h),    S_B = sum_{i=0}^{L-1} Z_B(Y_i),
    q_T = q_A (1 + S_C/h),    S_C = sum_{i=0}^{L-1} Z_C(Y_i),

with Y ~ q_A. This identity is checked exactly in the verifier for
(L,h) = (2,2),(2,3),(2,4),(3,3),(3,4),(3,5).

### 4.2 Theorem A

**Theorem A.** For h >= 112 L,

    0.7 L alpha/h^2 <= KL(q_S||q_T) <= 4 L alpha/h^2.

In particular, for every c > 0 and h >= max(112L, 8 L alpha/c) one has
KL(q_S||q_T) <= c/h. Hence (i) fails for every fixed c > 0.

**Proof.** Put u = S_B/h, v = S_C/h. Since |S_B|,|S_C| <= 56L, h >= 112L
gives |u|,|v| <= 1/2. Let chi^2 be the chi-square divergence. Using
log(1+x) <= x and E_{q_T}[q_S/q_T - 1] = 0,

    KL(q_S||q_T) <= chi^2(q_S||q_T) = E_{q_A}[(u-v)^2/(1+v)]
                    <= 2 E[(u-v)^2] = 2 * (2L alpha)/h^2 = 4L alpha/h^2.

For the lower side use the Taylor expansion of
f(u,v) = (1+u) log((1+u)/(1+v)) through order three. With
E u = E v = 0, E u^2 = E v^2 = L v5/h^2 and E u v = L beta/h^2,

    E f = L alpha/h^2 + R,
    R = -(1/6) L E[Z^3]/h^3 + (1/2) L E[Z_B Z_C^2]/h^3
        - (1/3) L E[Z_C^3]/h^3 + O(L^2/h^4).

The coordinate sums only share coordinates when all indices coincide,
which is why the cubic terms are O(L/h^3) and not O(L^2/h^3). Exactly,
E[Z^3] = 2926.03..., E[Z_B Z_C^2] = -0.9009..., so
|R| <= 1465 L/h^3 + O(L^2/h^4) <= 0.26 L alpha/h^2 for h >= 112L.
The verifier evaluates the exact tilted KL at (L,h) = (2,1000), (3,1000)
and confirms that KL h^2/(L alpha) is within 2% of 1. The constants are
not optimized. []

So the c/h separation used in nstar-scale-506.md Sec. 4.3 for *all*
same-length pairs is false, with an explicit promised pair and an exact
rate L alpha/h^2.

### 4.3 The pre-filter survivors

The pair of Theorem A has different compositions, so Lemma P removes it
once pi is estimated to 1/(100 B^2). The natural repair is:

* **(i')** distinct same-length promised truths with equal composition
  have KL >= c/h.

The verifier computes exact KL for the equal-composition pair

    S = A^(h-2) B C,    T = A^(h-2) C B,

which is primitive and singleton-fibre for every h > L: the spectrum has
exactly one window starting with B, namely BC, so a word with that
spectrum has exactly one B, followed by C, and similarly exactly one C;
all other windows are all-A, so it is a rotation of S. The exact values are:

| L | h | KL | h*KL |
| --- | --- | --- | --- |
| 2 | 16 | 0.343993 | 5.5039 |
| 2 | 64 | 0.0570300 | 3.6499 |
| 2 | 256 | 0.00899791 | 2.3035 |
| 2 | 1024 | 0.00121593 | 1.2451 |
| 2 | 4096 | 0.000124114 | 0.5084 |
| 3 | 16 | 0.589269 | 9.4283 |
| 3 | 64 | 0.107673 | 6.8911 |
| 3 | 256 | 0.0177965 | 4.5559 |

The product h*KL is strictly decreasing, so the data are consistent with
KL = o(1/h), and in particular do not support (i'). This is finite
evidence, not a proof of the asymptotic; the exact KLs are rational
probabilities with a floating-point logarithm. A rigorous general
same-length bound from Sec. 5 with m = 1 is only
KL >= 2 lambda^(2k*)/h^2, exponentially weak in L in the worst case.

## 5. Survivor separation (ii): a partial theorem

Let S,T be primitive circular words of lengths h < h' = m h, m >= 2,
with c^T = m c^S (exactly proportional compositions), and let L <= h be
the read length. For k <= L let P_S^(k), P_T^(k) be the k-window
distributions and let

    k* = min {k <= L : P_T^(k) != P_S^(k)}.

Such a k* exists for distinct singleton-fibre truths: k* = L would give
P_T = P_S, so the L-spectrum of T is m times that of S, the rotation
class of S^m lies in T's fibre, and T is not singleton-fibre.

**Theorem B.** KL(q_S||q_T) >= 2 lambda^(2k*)/h'^2.

**Proof.** The distribution difference at order k* is
D = C_T/mh - C_S/h = (C_T/m - C_S)/h, where C_S, C_T are the integer
k*-window count vectors. Its entries are integer multiples of 1/m, its
total mass is zero, and its marginal over any one coordinate is zero
(both compositions normalize to pi). If D != 0 its l1 norm is at least 2/m.

For a matrix (or tensor) D with zero one-coordinate marginals,
K^{tensor k} D = lambda^k D: in K = (1/60) 1 1^T + lambda I every term
containing a factor 1 1^T contracts D over that coordinate and vanishes.
The noisy k*-marginals of the two read laws are K^{tensor k*} P_S and
K^{tensor k*} P_T, whose difference is lambda^k* D. Data processing and
Pinsker give

    KL(q_S||q_T) >= KL(noisy k*-marginals) >= (1/2) lambda^(2k*) ||D||_1^2
                  >= (1/2) lambda^(2k*) (2/m)^2 / h^2 = 2 lambda^(2k*)/h'^2.

The exact matrix identity K D K^T = lambda^2 D is checked with rationals
in the verifier for two integer D with zero row and column sums. []

**Corollary B1.** If k* = 2, in particular if any length-2 window
distribution differs, then

    KL(q_S||q_T) >= 2 lambda^4/h'^2 >= 2 lambda^4 L/B^4.

So (ii) holds with c = 2 lambda^4 = 1.417... in this case, uniformly in
all parameters.

**Corollary B2.** In general KL >= 2 lambda^(2L)/h'^2 >= 2 lambda^(2L)/B^2.
This implies (ii) with constant c whenever 2 lambda^(2L) B^2 >= c L; for
c = 1 a sufficient condition is L <= (ln 2 + 2 ln B - ln L)/(2 ln(15/14)),
which is implied by L <= 5 + 7.25 ln B.

The exponential factor cannot be removed from Theorem B as stated:
k* = L occurs. For L = 4, S = AAAB and T = AAAABAAB are both primitive
singleton-fibre, k* = 4, and the exact KL is 0.402, while the theorem
only gives 2 lambda^8/8^2 = 0.0180. The pair is in the verifier.

Finally, no counterexample to (ii) was found. The proportional pairs
checked in the verifier have KL at least 234, 249 and 412 times
L/h'^4 (L = 2,3,4), the smallest being the pair AABB / AAAABBBB with
exact KL 0.114 at h' = 8.

## 6. Estimator consequence

The packet asks for the resulting unrestricted estimator and its sample
count. The honest consequence of Sec. 4 is that the route does not
produce one.

* **Same-length stage.** With (i) false, there is no c/h separation to
  charge a same-length tournament. The rigorous general bound is
  Theorem B with m = 1: KL >= 2 lambda^(2k*)/h^2, i.e. c_L/h^2 at fixed
  L and only lambda^(2L)/h^2 in the worst case. The Fano accounting of
  nstar-scale-506.md Sec. 4.3 with c/h^2 gives a *lower* bound of order
  B^4/L, not an estimator. The recorded same-length procedures are the
  dense table O_L(B^4 t) and the filtered ones under local ambiguity;
  neither closes the unrestricted same-length stage at O(B^4 t/L).
* **Survivor stage.** With Corollary B1 (k* = 2), a binary search over the
  at most B/d <= B/2 surviving lengths costs ceil(log2(B/d))
  comparisons. At constant delta each comparison at the hardest scale
  needs Theta(B^4/L) reads, so the chain costs O(B^4 t log B/L): the
  logarithm is reintroduced. A 1-D parametric estimate of m would remove
  it: if m -> q_{m d} is differentiable with Fisher information at least
  c L/B^4 (the separation scale), the MLE from n = C B^4 t/L reads has
  local error O(1/sqrt(Ct)), so the integer m is recovered with error
  <= 2^-t for C large. This is a statistical argument only; no
  O(nL)-time implementation of the MLE is given here, and k* > 2 weakens
  the information below c L/B^4.
* **What is settled.** For every fixed L, the recorded lower bound and
  the dense split estimator give N* = Theta_L(B^4 t/L) for all B > L.
  Uniformly in L no estimator at O(B^4 t/L) is known, and no sub-range
  of B is fully settled in the uniform sense. The survivor-length part
  is settled (up to the parametric step) for k* = 2 at all parameters
  and for L <= c log B in general.

## 7. Evidence

Run `python3 docs/research/verify_506_nstar2_separation.py`. It checks,
with exact `fractions.Fraction` probabilities:

* the one-C identity q_S = q_A(1 + S_B/h) against exact read laws for six
  (L,h) instances;
* the Theorem A rate: exact tilted KL at L = 2,3 and h = 100,1000, with
  KL < 1/h at h = 1000 (h^2 KL/(L alpha) within 2% of 1);
* that the refutation pair and the transposition pair are primitive and
  singleton-fibre for small h by exhaustive enumeration of rotation
  classes;
* the transposition KL table above and its strictly decreasing h*KL;
* K D K^T = lambda^2 D exactly for two integer matrices with zero row and
  column sums;
* two k* examples, including k* = L = 4, with KL at least ten times the
  Theorem B bound;
* three explicit promised proportional pairs with KL at least ten times
  L/h'^4;
* the integer step of Lemma P exhaustively for B <= 10.

These are finite checks of identities and small cases. They do not prove
the asymptotic h*KL -> 0 for the transposition pair, the general form of
(ii), or any estimator claim.

## 8. Failed approaches and limitations

* **Proving (i) via c/h.** False; the one-defect pair has KL = L alpha/h^2.
* **Proving (i') for equal composition via c/h.** The transposition pair's
  exact h*KL decreases over four orders of magnitude in h; the observed
  scale is closer to (log h)^2/h^2 than to c/h. Not proved.
* **Improving Theorem B beyond lambda^(2L).** The k*-marginal bound is
  tight for its method: at k* = L the only differing marginal is the full
  one, and the noise factor lambda^L is exact. Better constants would need
  a direct lower bound on the KL of the full read laws, which the exact
  examples suggest is much larger than the Pinsker bound.
* **Uniform estimator.** No construction at O(B^4 t/L) is given. The
  dense split pays V^L; the filtered and marker routes need local
  ambiguity or a short marker; a direct estimate of p through M costs
  (15/14)^L per coordinate.

## 9. Session ledger

* **Question:** close the uniform upper bound N* = O(B^4 t/L) via the
  same-length and survivor separation conjectures, or refute them.
* **Result:** (i) is refuted as stated, with an exact promised pair of
  rate L alpha/h^2; among pre-filter survivors the same c/h scale is not
  supported (finite evidence). (ii) is proved when k* = 2 with constant
  2 lambda^4, and in general as 2 lambda^(2k*)/h'^2, which gives (ii) for
  L <= c log B. The uniform estimator is not obtained.
* **Epistemic class:** one analytical refutation, one analytical partial
  theorem, one finite-evidence table, and an explicitly conjectural
  estimator discussion.
* **Assumptions:** epsilon = 1/20, primitive circular singleton-fibre
  truths, L <= h <= B, common read length L, B > L, 0 < delta <= 1/8.
* **Evidence:** `verify_506_nstar2_separation.py`; exact KL tables in
  Sec. 4 and 5.
* **Failed approaches:** c/h same-length separation; the k*-marginal
  route at k* = L; a nonparametric length chain without a log factor.
* **Recommended next packet:** determine the true scaling of the
  transposition KL (is it Theta((log h)^2/h^2)?), and either prove (ii)
  uniformly by bounding KL below for k* > 2 pairs, or refute the uniform
  B^4 t/L target by finding a proportional pair with KL below
  L/B^4.
* **Branch and commit:** `research/506-s49-nstar2-20261211`, commit
  recorded in the branch history; base `847c9bd`.
