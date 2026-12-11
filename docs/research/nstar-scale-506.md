# The minimax sample scale N*(B,L,1/20,delta) for B>L (#506)

Status: **partial analytical answer, independently audited**. Independently audited in `nstar-audit-506.md` (commit `855561a`, 2026-12-11). 
The sharpened one-C bound passes with repairs (the corollary needs the
`(B-1,B)` pair at `h=B`). The frequency pre-filter's integer lemma passes, but
its `O(B^4 t/L)` rate **fails**: the honest letter-frequency cost is `O(B^4 t)`.
Session 49, branch
`research/506-s49-nstar-20261211`. No Lean formalization, no manuscript
claim, and no claim that milestone 2 is complete.

## 1. Question

In the benchmark of [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(fix the noise rate epsilon = 1/20), let N*(B,L,delta) be the unrestricted
minimax sample count for primitive circular singleton-fibre truths of
unknown length h with L <= h <= B; the competitor may know B. Every
competitiveness claim in #506 is relative to N*. The packet asks whether,
uniformly in B > L, L >= 2 and 0 < delta <= 1/8,

* **(a)** N* = Theta(B^4 t/L), witnessed by a computationally unrestricted
  length-blind estimator, or
* **(b)** N* is larger on some subfamily, witnessed by a Fano/Assouad or
  two-point construction.

The only lower bound recorded on main is N* >= c B^4 t/L, with
t = log2(1/delta) [bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md)
Sec. 7 and [gap-elimination-markers-506.md](gap-elimination-markers-506.md)
Sec. 6. This note does not settle the packet. It sharpens the lower-bound
constant, proves the leading-order optimality of the same one-C witness
among adjacent-length witnesses, and records exactly what is and is not
known in each regime.

## 2. What this note establishes

1. **Sharpened lower bound (Theorem A).** The adjacent one-C pair at
   lengths h and h+1 has

       KL(q_h || q_{h+1}) = (L v5/(2 h^4)) (1 + theta),
       v5 = 45472/855,  |theta| <= 0.1 for h >= 1000 L.

   Consequently N*(B,L,2^-t) >= (t-2) ln2 * (2/(1.1 v5)) * B^4/L for
   B >= 1000 L and t >= 3. The constant is about 410 times the recorded
   (ln2)/(684 v5) at t = 3, and about 1240 times it as t grows. The order
   B^4/L is unchanged.
2. **Degree-one optimality of one-C (Lemma B).** For adjacent lengths and
   primitive words, the letter-count difference vector Delta cannot
   vanish; the degree-one part of the q_A-chi-square between the read laws
   is L * Delta^T G Delta >= L v5, with equality exactly when the non-A
   part of Delta is +-e_a, i.e. for one-C-like pairs. So the one-C pair is the smallest adjacent-length pair to
   leading chi-square order.
3. **Regime ledger (Sec. 5).** For every fixed L, N* = Theta_L(B^4 t/L)
   for B > L, using the recorded lower bound and the dense-split upper
   bound. The constants of that upper bound are exponential in L, and no
   uniform-in-L upper bound is proved here.
4. **No witness for (b).** An exhaustive small-case search and the
   degree-one lemma both point to the one-C pair being the hardest pair.
   A Fano family cannot beat the pair scale because same-length pairs are
   much farther apart than adjacent-length pairs. This obstruction is
   recorded as a conjecture, not a theorem (Sec. 4.3).

## 3. The one-C adjacent pair

### 3.1 Exact reduction

Let L >= 2, h >= L, A a DNA letter, and consider on the circle of length h
the word with one C and h-1 A's, and on the circle of length h+1 the word
with one C and h A's. Their L-window multisets give

    q_h = q_A (1 + S/h),     S = sum_{i=0}^{L-1} Z_i,

where q_A = K_A^{tensor L} is the all-A read law and the Z_i are iid under
q_A, Z_i = K_C(Y_i)/K_A(Y_i) - 1. This is exact: L windows contain the C
once each, and h-L windows are all-A. Thus

    KL(q_h || q_{h+1})
      = E_{q_A}[ (1+S/h) log((1+S/h)/(1+S/(h+1))) ].        (3.1)

The identity was checked exactly (Sec. 7).

### 3.2 Theorem A

The 5% channel has v5 = E_{q_A}[Z^2] = 45472/855, and |Z| <= 56.

**Theorem A.** Uniformly for L >= 2 and h >= 1000 L,

    0.9 * L v5/(2 h^4)  <=  KL(q_h || q_{h+1})  <=  1.1 * L v5/(2 h^4).

**Proof sketch.** Put a = S/h, b = S/(h+1), tau = a - b = S/(h(h+1)).
Then |a| <= 56L/h <= 1/2 and

    (1+a) log((1+a)/(1+b))
      = tau + tau^2/(2(1+a)) + O(|tau|^3/(1-|a|)^3).

E[tau] = 0, E[tau^2] = L v5/(h^2(h+1)^2) and E[tau^3] = O(L/h^6). Next

    E[tau^2/(1+a)] = E[tau^2] - E[S^3]/(h^3(h+1)^2)
                     + O(E[S^4]/(h^4(h+1)^2)),

with E[S^3] = L E[Z^3] and E[S^4] <= 3(L v5)^2 + L E[Z^4]. Since
E[Z^3] < 3000 and E[Z^4] < 2*10^5, the middle term is at most
3000 L/(h^3(h+1)^2), i.e. at most (113/h) times the leading term, and the
last is at most (160 L + 3800)/(h^2) times it. Both ratios are below 0.06
once h >= 1000 L. The cubic remainder is O(L/h^6), negligible. This gives
the stated bracket; constants are not optimized.

**Corollary A.** For B >= 1000 L, delta = 2^-t with t >= 3 and any pair
of truths among those of length at most B, binary testing gives
n * KL >= kl(delta || 1-delta) >= (t-2) ln 2 for the tested direction.
Applying this to the one-C pair at h = B yields

    N*(B,L,delta) >= (t-2) ln2 * (2/(1.1 v5)) * B^4/L.

The recorded bound is N* >= (ln2)/(684 v5) B^4 t/L. The ratio is
1244 (t-2)/t: about 410 at t = 3 and about 1240 for large t. Both use the
same witness; the gain is only in the constant, not the order.

**Remark.** The exact one-C KL is not monotone in h at small h: at h = L
the ratio to L v5/(2h^4) is about 0.09 (L=2), 0.21 (L=3) and 6.5 (L=100).
Theorem A is only a large-h statement. It covers B >= 1000 L, in
particular the regime B >= 2L; it says nothing at B = L + O(1) beyond
the recorded lower bound.

## 4. No visible subfamily with a larger rate

### 4.1 The adjacent-length letter-count invariant

For a circular word S of length h let c_a(S) be the number of letters a.
For two truths of lengths h < h' define

    Delta_a = h' c_a(S) - h c_a(S').

In the expansion of q_S = sum_w p_S(w) q_w around q_A (A a reference
letter), the coefficient of Z_j^{(a)} at every read position j is
Delta_a/(h h') (for fixed j, the windows of S read at offset j run through
every letter of S exactly once). Hence the degree-one part of
||q_S - q_{S'}||^2_{L2(q_A)} is

    L * Delta^T G Delta,     G_{ab} = E_{q_A}[Z^a Z^b].

Since Delta_0 drops out (Z^A = 0), and Delta_1 + Delta_2 + Delta_3 = 0
when A is the reference, this is a positive definite form on the non-A
letters.

### 4.2 Lemma B

**Lemma B.** Let h' = h+1 and let S, S' be primitive circular words of
lengths h, h+1. Then Delta != 0, and
Delta^T G Delta >= v5, with equality exactly when the non-A part of Delta
is +-e_a (Delta = +-(e_a - e_A)), up to permutation of letters.

**Proof.** Delta = h' c - h c'. Since sum c = h and sum c' = h+1,
sum Delta = 0. If Delta = 0 then c' = h' c/h, so h divides every c_a;
writing c = h pi with pi a probability vector with integer entries forces
pi to be a point mass, so S is a power of one letter, contradicting
primitivity. For the form: G is the covariance of the three nonconstant
functions Z^a, a != A, which are linearly independent, so G is positive
definite on that 3-space; its smallest eigenvalue is 52.27 for the 5%
channel (> v5/2). The vector e_a - e_A (a != A) has value v5 = 53.18.
Any integer vector whose non-A part has squared norm at least two has
value at least 2 * 52.27 = 104.5 > v5. Hence the minimum over nonzero
Delta with coordinate sum zero is v5, attained exactly when the non-A part
is +-e_a. The bounded exhaustive check over L = 2, h = 2..5 and L = 3,
h = 3..5 confirms the minimum and the equality cases (229,272 adjacent
pairs).

Lemma B is a chi-square statement under q_A. It does not by itself
compare exact KL values, because the change of denominator from q_A to
q_S or q_S' can change the constant. The exact small-case search below is
the direct evidence.

### 4.3 The Fano scale (conjectural)

A finite family F with uniform prior and maximal error delta gives
n >= (1-delta)(log|F| - log2)/KL_avg. Two scales matter for a family whose
members have lengths in [L,B]:

* cross-length pairs at length distance k have KL at least (and for
  one-C-like pairs at most a constant times) k^2 L/(h^2 h'^2); the one-C
  pair is the hardest adjacent case by Lemma B at the chi-square level;
* same-length distinct pairs are much farther apart: the smallest exact
  values found are 0.054 at L=2, h=7 and 0.19 at L=3, h=6, of order c/h.
  **Conjecture:** KL(q_S||q_T) >= c/h for distinct primitive S, T of the
  same length h.

If the conjecture holds, a family using at most B lengths has at least a
1/B fraction of same-length pairs, so KL_avg >= c/(hB) >= c/B^2 and
log|F|/KL_avg <= (B ln4) B^2/c = O(B^3), below B^4/L because L < B.
Families with one truth per length have at most B members and average
cross-length KL Omega(L/B^2), giving O(B^2 log B/L), also below B^4/L.
Hence under the conjecture no Fano family beats the one-C pair scale.

If only the weaker KL >= c/h^2 were available, the same computation gives
KL_avg >= c/B^3 and log|F|/KL_avg = O(B^4), so the Fano route would
neither prove (a) nor exclude a logarithmic improvement (b). That is the
exact gap. The conjecture is not proved here; the finite values above are
evidence only.

### 4.4 A frequency pre-filter for the length (route, not a completed bound)

The read letter law is K pi with pi = c/h, independent of h and of the
start distribution, because each read coordinate is a uniform genome
position passed through K. M = K^{-1} has entries 59/56 and -1/56, so
from n reads pi is estimable in l_inf to O(sqrt(t/(nL))) with probability
>= 1 - 2^-t. At n = C B^4 t/L this is at most 1/(100 B^2) for C large.

**Pre-filter lemma.** Suppose |pi_hat - pi|_inf <= 1/(100 B^2) and
h' in [L,B] admits a nonnegative integer composition c' with
|c'/h' - pi_hat|_inf <= 1/(100 B^2). Then c' h = c h'. Hence h' is a
multiple of d = h/gcd(c), and there are at most B/d <= B/2 surviving
lengths.

**Proof.** |c'/h' - c/h|_inf <= 1/(50 B^2), so |c'_a h - c_a h'| <= 1/50
for every a. The left side is an integer, hence zero. []

Thus with O(B^4 t/L) samples the candidate lengths collapse from [L,B]
to the O(B/d) multiples of d, and d >= 2 for primitive words. All surviving
lengths have exactly proportional compositions, so the degree-one term of
Lemma B vanishes identically on every surviving pair. Their leading
chi-square is degree two. Bounded exact checks at L=2 (h=6..8 against
2h) give KL about 26 to 70 times L/h^4, i.e. these pairs are far from
hard, but no all-parameter lower bound is proved. If every surviving pair
has KL >= c L/B^4, a tournament over the survivors costs at most
O(B^4 t log B/L); a 1-D parametric estimate of the multiplier m (h = m d)
would remove the logarithm. Neither is carried out here.

## 5. Regime ledger

All statements at epsilon = 1/20, t = log2(1/delta) >= 3. "Recorded" means
on main; "here" means this note.

| Regime | Lower bound | Upper bound | Sharpest proved statement |
| --- | --- | --- | --- |
| B = L | Theta(L(t+log L)) (archived, cited) | same | Boundary is not B^4 t/L; not re-proved here |
| B = L+O(1) | c B^4 t/L (recorded); Corollary A does not apply since B < 1000L | O_L(B^4 t) (dense split) | For fixed L: Theta_L(B^4 t/L); uniform gap exponential in L |
| L<B<=2L | c B^4 t/L (recorded) | O_L(B^4 t) (dense split) | For fixed L: Theta_L; uniform only up to exp(O(L)) |
| B>=2L | c B^4 t/L (recorded); (2/(1.1 v5))(t-2)ln2 B^4/L for B>=1000L (here) | O(B^4 t V^L) (dense split), V=3307/3136 | Lower constant up to about 1240x larger (410x at t=3); upper still exp(O(L)) times B^4 t/L |
| B = Theta(4^L) | Omega(B^4 t/log B) | O(B^{4+log_4 V} t), log_4 V=0.0383 | Gap B^{0.038} log B |

For every fixed L the two recorded sides give N* = Theta_L(B^4 t/L) when
B > L: the recorded lower bound is c B^4 t/L with an absolute c (Theorem A
gives c' = (t-2)ln2 * 2/(1.1 v5 t) for B >= 1000 L), and the dense-split
estimator is O_L(B^4 t). The only deficit is uniformity in L: every known
upper bound carries a factor V^L = e^{0.053 L} or 4^L.

Subclass upper bounds recorded on main, for context: bounded-defect truths
Q get O_Q(h^4 t/L), the match of the benchmark order on that subclass
[bounded-defect note]; marker truths in 3h < 4L get O(L^3 t)
[gap-elimination note]. Neither covers the full class.

## 6. Verdict on (a) versus (b)

* No construction of type (b) was found in any of the four regimes. In
  every exhaustive or targeted search the closest pair is the adjacent
  one-C pair, and Lemma B shows it is optimal to leading chi-square order
  among adjacent-length pairs.
* Option (a) is proved only in the weak form: for each fixed L with
  L-dependent constants, and with an L-free lower-bound constant. A
  uniform-in-L estimator at O(B^4 t/L) is not proved.
* The honest summary is therefore: **(b) is not established and appears
  false; (a) holds pointwise in L and is open uniformly.** The decisive
  missing step for (a) is an estimator that resolves the class down to
  scale L/B^4 without paying V^L or 4^L. The frequency pre-filter (4.4)
  reduces the candidate lengths to multiples of d at the target cost, and
  the at-most-two-candidates structure (same-length pairs are far,
  adjacent lengths are the only close ones) suggests the rest should be
  possible, but no such estimator is given here.

## 7. Evidence

Run `python3 docs/research/verify_506_nstar_scale.py`. It checks, with
exact `fractions.Fraction` probabilities:

* the identity (3.1) against the exact read laws for L = 2, 3 and
  h = L, L+1, 2L (6 instances);
* Delta != 0 and Delta^T G Delta >= v5 for all singleton-fibre adjacent
  pairs at L = 2, h = 2..5 and L = 3, h = 3..5 (229,272 pairs, with the
  minimum v5 attained by one-C-like pairs);
* exhaustive closest-pair search over all singleton-fibre cross-length
  pairs at L = 2, h = 2..4 and L = 3, h = 3: the closest pair is one-C in
  every case (4 cases);
* the ratio of the exact one-C KL to L v5/(2h^4) at h = 200L, 1000L for
  L = 2, 3, 10 (6 cases; observed range 0.876..0.996, consistent with
  Theorem A's bracket at the larger h);
* the constant comparison of Corollary A with the recorded bound.

These are finite checks of identities and small cases, not proofs of the
all-L statements and not an end-to-end noisy simulation.

## 8. Failed approaches and limitations

* **Dense table.** O_L(G^4 t) samples with 4^L and V^L factors; correct
  order in B for fixed L, not uniform.
* **Black-box tournament over all 4^B candidates.** Pays log(4^B) = O(B)
  comparisons at the hardest scale; (B+t)B^4/L.
* **Estimating the window distribution p and then testing the residual
  ball.** The metric ball of radius cL/B^4 has at most two points (one per
  adjacent length) if adjacent-length pairs are separated, but estimating
  p to that scale through the inverse channel costs V^L per coordinate.
  The 4^L support is the other obstruction.
* **Fano families.** Same-length pairs are far apart, so any family with
  many members at one length has a large average KL; families spread over
  lengths have average cross-length KL Omega(L/B^2). No family with
  log|F|/KL_avg > B^4/L was found.
* **Degree-one cancellation.** Impossible for adjacent lengths of
  primitive words (Lemma B), so the one-C leading constant cannot be
  beaten by cancelling the linear term.
* The exact-KL small-h behaviour is not asymptotic; Theorem A needs
  h >= 1000L. The same-length separation conjecture is unproved. No Lean
  results and no manuscript changes are made.

## 9. Session ledger

* **Question:** is N*(B,L,1/20,delta) = Theta(B^4 t/L) uniformly, or
  larger on some subfamily?
* **Result:** no (b) witness; (a) proved with L-dependent constants for
  every fixed L and with the sharper L-free lower-bound constant 2/v5;
  uniform (a) open.
* **Epistemic class:** analytical partial result with finite exact
  verification; conjectures explicitly marked.
* **Assumptions:** the benchmark of joint-input-linear-goal-506.md,
  epsilon = 1/20, primitive singleton-fibre truths, B >= h >= L >= 2.
* **Evidence:** Sec. 7 verifier; recorded lower bound and dense-split upper
  bound on main.
* **Failed approaches:** dense table, all-candidate tournament, direct
  p-estimation, Fano families, degree-one cancellation.
* **Recommended next packet:** (i) prove or refute the same-length
  separation KL(q_S||q_T) >= c/h for distinct primitive S,T of one
  length; (ii) for the proportional-composition survivors of 4.4, prove
  KL >= c L/B^4 and estimate the multiplier m (h = m d) at the parametric
  rate, which would give the uniform upper bound O(B^4 t/L).
