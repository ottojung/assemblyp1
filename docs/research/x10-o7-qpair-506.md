# X10 O7 qpair: the m0 note repaired after the Theorem Q refutation, and the pair form of Theorem Q

Status: **research note; independently audited with repairs
R-O7PQ-1--R-O7PQ-5 (2026-12-19), see
[x10-o7-qpair-506-review.md](x10-o7-qpair-506-review.md).** Session 50,
2026-12-19, branch `research/506-s50-o7qpair-20261219`, based on
`origin/optimal-noisy` (`4bd013b6`). Exactly `epsilon = 1/20`; no Lean.
Part 1 repairs
[x10-o7-m0-506.md](x10-o7-m0-506.md) (R-O7M0-8). Part 2 attacks Theorem Q's
pair form: it does **not** decide it; it proves the pair structure and the
maximal-witness reduction, and computes exactly a mean-shift barrier that
rules out the refutation route on the whole known `(6.1)`-positive range
except finitely many pinned values. O7 stays **OPEN**; E27 keeps its label;
milestone 2 is not complete.

Controlling scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads
of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).

Read first on `origin/optimal-noisy`, only in repaired form: the scope lock;
the O7 and E27 entries of [m2-gap-map-506.md](m2-gap-map-506.md);
[x10-o7-tq-506.md](x10-o7-tq-506.md) with
[x10-o7-tq-506-review.md](x10-o7-tq-506-review.md) (R-O7TQ-4--8);
[x10-o7-m0-506.md](x10-o7-m0-506.md) with
[x10-o7-m0-506-review.md](x10-o7-m0-506-review.md) (R-O7M0-1--7);
[x10-o7-quant-506.md](x10-o7-quant-506.md) with
[x10-o7-quant-506-review.md](x10-o7-quant-506-review.md) (R-O7Q-1--7);
[x10-o7-w-506.md](x10-o7-w-506.md) with
[x10-o7-w-506-review.md](x10-o7-w-506-review.md) and
[x10-o7-wfix-506-review.md](x10-o7-wfix-506-review.md) (R-O7W-1--7,
R-O7WF-1--3); [x10-o7-sparse-506.md](x10-o7-sparse-506.md) with
[x10-o7-sparse-506-review.md](x10-o7-sparse-506-review.md)
(R-O7SP-1--10); and [lemmaw-llt-506.md](lemmaw-llt-506.md),
[lemmaw-saddle-506.md](lemmaw-saddle-506.md),
[lemmaw-multi-506.md](lemmaw-multi-506.md),
[lemmaw-near-506.md](lemmaw-near-506.md) with their reviews.

Companion finite verifier:
[`verify_506_x10_o7_qpair.py`](verify_506_x10_o7_qpair.py) (standard library
only; integers and `Fraction`s only; no randomness; no floating point in any
decision; no substring tests; no code shared with any other 506 verifier;
`OK (74 exact checks)` in about 27 s at 13.5 MB peak).

Labels: **proved here**, **imported audited** (named note with independent
PASS audit, at that scope), **imported standard** (textbook fact in explicit
form), **verified finite** (exact bounded computation; listed instances
only), **computed exact**, **computed float (evidence only)**,
**conjectured**, **open**, **refuted**.

## 0. Result

### Part 1: the m0 note repair

**Repair applied (R-O7M0-8, in [x10-o7-m0-506.md](x10-o7-m0-506.md) §5).**
Corollary M0-7 is **withdrawn**: it derived `(M0)` and `not (6.1)` on
`[40000,46000]` from Theorem Q, whose general form is refuted and whose pair
form is open ([x10-o7-tq-506.md](x10-o7-tq-506.md),
R-O7TQ-1--R-O7TQ-8; the marginal step `mu_S(J) <= 1/8` is false). The only
claim that stands is **Theorem M0-6's exact computation** `(M1)` for
`w = A^L`, `L in [40000,46000]`. `(M0)` and `(6.1)` on that interval are
**open**. The note's status line, §0, Corollary M0-7, its former proof,
Section 4 and the ledger are repaired; the theorem-P and import sentences are
narrowed accordingly.

### Part 2: Theorem Q's pair form

The pair form is the statement `(M1) => (M0)` at the two-run pair, i.e.
`E[Psi_Z(|Z-Z'|)] < 3/8` implies no `(6.1)`-box. It is **not decided here**.
What is new:

1. **Pair structure (proved here).** `m = 2h`; `T(S) subset T(g)` with
   exactly one extra window `C A^{L-2} C`; and, with `w_j = A^j C A^{L-1-j}`,
   ```
   p_g(A^L) - p_S(A^L) = +1/m,
   p_g(w_j) - p_S(w_j) = 0        (1 <= j <= L-2),
   p_g(w_0) - p_S(w_0) = -1/m,    p_g(w_{L-1}) - p_S(w_{L-1}) = -1/m,
   p_S(C A^{L-2} C) = 0,          p_g(C A^{L-2} C) = 1/m.
   ```
   The exact start-distance profiles at `A^L` are `(6, L)/(L+6)` for `S` and
   `(13, 2L-2, 1)/(2L+12)` for `g` (as anti7 Lemma 2.1 says, `d <= 2`).

2. **Maximal-witness reduction (proved here, narrowed by R-O7PQ-1--3).** If
   a box witness exists (the upper box side is inert whenever
   `eta_L < min_w p_g(w)`, e.g. on `[40000,46000]` by R-O7M0-6), then
   `Pr_S[A >= ell*] <= 1/8` for `ell*_w = u_g(w, 7/8)`: every coordinate's
   `g`-tail at `ell*_w` is `>= 7/8` (the maximum is attained at an atom value),
   and raising a threshold can only lower the `S`-tail. The further claim
   that the *joint* `Pr_g[A >= ell*] >= 7/8` is **not** established
   (R-O7PQ-1): a coordinatewise down-set need not contain its
   coordinatewise supremum, and the exact two-coordinate counterexample is
   in the audit verifier. Consequently
   ```
   (MW)   Pr_S[A >= ell*] <= 1/8  =>  min_w Pr_S[A(w) >= ell*_w] <= 1/8
   ```
   would prove the pair form. A box witness together with `(M1)` refutes the
   pair form, and then (MW) fails; a failure of (MW) alone does **not**
   refute it (R-O7PQ-2). (MW) is the exclusion of strong negative dependence
   under `S` at the `g`-quantile thresholds; the `K = 20` toy of the tq note
   shows such negative dependence at the box's own thresholds, but it does
   **not** violate (MW) at `ell*` (R-O7PQ-3).

3. **Mean-shift barrier (computed exact; verified finite).** At `n = n_L`,
   for every coupling,
   ```
   E[Psi_Z(|Z-Z'|)] >= max(0, 1 - 16 (v+V')/D^2) max(0, 1 - 16 v/D^2),
   v = n Var_g(Z),  V' = n Var_S(Z),  D = n |E_g Z - E_S Z|,
   ```
   and the right side is `>= 3/8` for every `L in [4,600]` except the fourteen
   pinned values `398, 420, 421, 443, 465, 487, 509, 510, 531, 532, 553, 554,
   575, 576`. Hence `(M1)` **fails** at the other 583 values. Thirteen of the
   exceptions lie in the audited `(6.1)`-positive range `[4,464] u [466,600]`
   (`465` is the audited failure). At those thirteen, the Gaussian comparison
   puts `E[Psi]` above `0.38` (**computed float, evidence only**), so a
   refutation there is unlikely but not excluded.

4. **Refutation attempt at `L = 4`, corrected (failed approach).** A
   bounded-coupling argument (Berry-Esseen for `sup_t |F_g-F_S|`, quantile
   coupling, unit-coordinate window bound) was tried at `L = 4`, `n = n_L`.
   It fails: the mean shift is about `596` standard deviations (`D` and the
   variance are pinned in the verifier), so the CDF gap is essentially `1`
   and the coupling distance is enormous. An intermediate version of the
   argument compared only the variances and produced a spurious `< 3/8`
   bound; item 3's exact lower bound `0.9998...` contradicts it. Recorded so
   the variance-only comparison is not retried.

**Open.** The pair form in general, i.e. (MW); and `E[Psi]` at the fourteen
exception values.

## 1. Setting

The two-run pair is `S_L = A^{L+5}C` (length `h = L+6`) and
`g_L = A^{L+12} C A^{L-2} C` (length `m = 2L+12`), with
`K_L = floor(L/25)`, `eta_L = (59/56)^L 59^{-(K_L+1)}`, `B_L = 2L+12`,
`n_L = ceil(4 C0 B_L^4 (B_L+3))` (`C0 = 1`), and
`P_d(k) = [z^k] (19+z)^{L-d}(1+59z)^d/(20^{L-d}60^d)`. For a read `Y` and a
length-`L` window `w`:

```
k(Y,w) = #{i : Y_i != w_i},
T_w(Y) = (59/56)^L (-1/59)^{k(Y,w)},
F_w(Y) = T_w(Y) 1[k(Y,w) > K_L],
A(w) = (1/n) sum_i F_w(Y_i),
phi_x(w) = E_x[F_w],
Z_w = sum_j (-1)^j 59^{-j} N_j,   N_j = #{i : k(Y_i,w) = K_L+1+j},
A(w) = (eta_L/n) (-1)^{K_L+1} Z_w,
Psi_Z(delta) = sup_t Pr_g[Z in [t,t+delta]],
(M0) u_g(7/8) < v_S(1/8),
(M1) E[Psi_Z(|Z-Z'|)] < 3/8.
```

`p_x(w) = D_w(x)/|x|` is the window probability, `T(g) = supp(p_g)`,
`(6.1)` is the box criterion of [x10-o7-sparse-506.md](x10-o7-sparse-506.md)
§0, and Lemma 3 there (imported audited, R-O7SP-9/R-O7SP-10) gives
`(6.1)` iff `u_g(7/8) >= v_S(1/8)` at a pair with inert upper box side.
Theorem Q and `(M0)`--`(M3)` are from
[x10-o7-quant-506.md](x10-o7-quant-506.md) §2--§3, in the repaired reading:
the general implication is refuted, the pair form is open.

## 2. Pair structure (proved here)

**Lemma 2.1.** `m = 2h`.

*Proof.* `2L+12 = 2(L+6)`. []

**Lemma 2.2 (window sets).** `T(S) = {A^L} u {w_j : 0 <= j <= L-1}` with
`w_j = A^j C A^{L-1-j}`, and `T(g) = T(S) u {C A^{L-2} C}`; the counts are
`D_{A^L}(S) = 6`, `D_{w_j}(S) = 1`, `D_{A^L}(g) = 13`, `D_{w_j}(g) = 2` for
`1 <= j <= L-2`, `D_{w_0}(g) = D_{w_{L-1}}(g) = 1`,
`D_{C A^{L-2} C}(g) = 1`.

*Proof.* A length-`L` window of `S = A^{L+5}C` meets the unique `C` or not:
the six windows starting at the positions just after it miss it, the other
`L` cover it. For `g` with `C` at positions `L+12` and `2L+11 = m-1`: the
window starting at `i` covers the first `C` iff `i in [13, L+12]` and the
second iff `i in [L+12, 2L+11]`; the intersection is `{L+12}` (the window
`C A^{L-2} C`), so `2L-2` starts cover exactly one `C` and `13` cover none.
Counting per relative position gives the stated multiplicities. []

**Lemma 2.3 (window probabilities).** With the notation of Lemma 2.2,

```
p_S(A^L) = 6/h,  p_g(A^L) = 13/m = (13/2)/h,
p_S(w_j) = 1/h,  p_g(w_j) = 2/m = 1/h        (1 <= j <= L-2),
p_S(w_0) = p_S(w_{L-1}) = 1/h,  p_g(w_0) = p_g(w_{L-1}) = 1/m,
p_S(C A^{L-2} C) = 0,  p_g(C A^{L-2} C) = 1/m.
```

Hence the differences in the Result. []

## 3. Maximal-witness reduction (proved here; Lemma 3.1 narrowed R-O7PQ-1)

**Lemma 3.1 (raising thresholds; narrowed R-O7PQ-1).** Fix `(L,n)`. Let
`I = prod_w J_w` with `J_w = [ell_w, inf)` satisfy `Pr_g[A in I] >= 7/8`, and
put `ell*_w = u_g(w,7/8) = max{ell : Pr_g[A(w) >= ell] >= 7/8}`. Then
`ell*_w >= ell_w` for every `w`, each coordinate marginal satisfies
`Pr_g[A(w) >= ell*_w] >= 7/8`, and `Pr_S[A >= ell*] <= Pr_S[A >= ell]`.

*The joint conclusion `Pr_g[A >= ell*] >= 7/8` is **not** established
(R-O7PQ-1): it is false for general laws, and the proof below does not give
it.* *Proof.* Each marginal satisfies
`Pr_g[A(w) >= ell_w] >= Pr_g[A in I] >= 7/8`, so `ell_w` belongs to the set
whose maximum is `ell*_w`. That set is a down-set closed under limits from
below (the tail is nonincreasing and left-continuous), so the maximum itself
has tail `>= 7/8`. The `S` bound follows from `ell* >= ell` coordinatewise.
The joint claim would need the down-set to contain its coordinatewise
supremum, which it need not: for the two-coordinate law
`(0,0): 3/4, (1,-1): 1/8, (-1,1): 1/8` the marginals give `ell* = (0,0)`,
`Pr[A >= (-1,-1)] = 1` but `Pr[A >= (0,0)] = 3/4` (audit verifier [B]). []

**Lemma 3.2 (box to maximal witness).** Suppose `eta_L < min_w p_g(w)` (so
the upper box side is inert: `|A(w)| <= eta_L`). If a `(6.1)`-box exists,
then `Pr_S[A >= ell*] <= 1/8` for `ell* = u_g(7/8)`.

*Proof.* The box is `prod_w [p_g(w)-tau_w, p_g(w)+tau_w]` with
`tau_w >= 0`; since `A(w) <= eta_L < p_g(w)`, its intersection with the
support is `prod_w [p_g(w)-tau_w, inf)`. Apply Lemma 3.1 with
`ell_w = p_g(w)-tau_w`; only its two established conclusions are used. []

**Lemma 3.3 (coordinate conclusion).** If for some coordinate `w`,
`Pr_S[A(w) >= ell_w] <= 1/8` while `Pr_g[A(w) >= ell_w] >= 7/8`, then for
every coupling `E[Psi_Z(|Z-Z'|)] >= 3/8`.

*Proof.* The smoothing inequality (Lemma 3.2 of
[x10-o7-w-506.md](x10-o7-w-506.md), imported audited, R-O7W-5) gives
`sup_t |F_g(t)-F_S(t)| <= E[Psi]`, and with `mu_x` the marginals,
`3/4 <= |mu_g-mu_S| <= 2 sup_t |F_g-F_S|`. []

**Theorem 3.4 (the pair-specific gap is closed by (MW); narrowed
R-O7PQ-2/R-O7PQ-3).** At a pair with inert upper box side, the pair form
follows from

```
(MW)  Pr_S[A >= ell*] <= 1/8  =>  min_w Pr_S[A(w) >= ell*_w] <= 1/8 ,
```

Conversely, a box witness together with `(M1)` refutes the pair form, and
then (MW) fails; a failure of (MW) alone does not refute it (R-O7PQ-2).
The `K = 20` toy of [x10-o7-tq-506.md](x10-o7-tq-506.md) §3.2 exhibits
negative dependence at the box's own lower side (all `S`-marginals `7/8`
while `Pr_S[I] = 0`), but at the `g`-quantile thresholds `ell*` it does
**not** violate (MW) (the joint `S`-tail is `7/8`), so whether (MW) is a
formal consequence of the box conditions is not decided by it (R-O7PQ-3).

*Proof.* For the first sentence combine Lemmas 3.2 and 3.3. For the second,
a box with `(M1)` gives `Pr_S[A >= ell*] <= 1/8` (Lemma 3.2) while every
coordinate has `Pr_S[A(w) >= ell*_w] > 1/8` (else Lemma 3.3 contradicts
`(M1)`), so (MW) fails. The toy computation is in the audit verifier. []

## 4. The mean-shift barrier (proved, then computed exact)

**Lemma 4.1 (mean shift).** For any coupling of `Z` (under `g`) and `Z'`
(under `S`), with `v = Var Z`, `V' = Var Z'` and `D = |E Z - E Z'|`,

```
E[Psi_Z(|Z-Z'|)] >= max(0, 1-16(v+V')/D^2) max(0, 1-16 v/D^2).
```

*Proof.* `|Z-Z'| >= D - |Z-EZ| - |Z'-EZ'|`. Hence
`P(|Z-Z'| < D/2) <= P(|Z-EZ| > D/4) + P(|Z'-EZ'| > D/4) <= 16v/D^2 + 16V'/D^2`
(Chebyshev). Also `Psi_Z(D/2) >= Pr_g[|Z-EZ| <= D/4] >= 1 - 16v/D^2`, the
window `[EZ-D/4, EZ+D/4]` having length `D/2`. Since `Psi_Z` is
nondecreasing, `E[Psi_Z(|Z-Z'|)] >= P(|Z-Z'| >= D/2) Psi_Z(D/2)`, and each
factor is bounded below by the corresponding max. []

**Lemma 4.2 (exact PGF identities, proved here).** For one read at
`w = A^L`, with `z` as in §1 and `p(k)` the read law of `k`,

```
E[z]   = (-59)^{K+1} [ p_x(w)(56/59)^L - sum_{k<=K} (-1/59)^k p(k) ],
E[z^2] = 59^{2K+2} [ sum_d p_x(d) A^{L-d} B^d - sum_{k<=K} 59^{-2k} p(k) ],
A = 19/20 + 1/(20*59^2),   B = 1/59.
```

*Proof.* `E[(-1/59)^k] = p_x(w)(56/59)^L` (a match site contributes
`19/20 - (1/20)(1/59) = 56/59`, a mismatched site contributes
`1/60 - (59/60)(1/59) = 0`); `E[59^{-2k}] = sum_d p_x(d) A^{L-d} B^d` by the
same product expansion; and `z = (-59)^{K+1} (-1/59)^k` on `k > K`, `0`
otherwise, so both moments follow by subtracting the `k <= K` part. []

**Theorem 4.3 (the barrier; computed exact, verified finite).** At `n = n_L`,
the right side of Lemma 4.1 is `>= 3/8` for every `L in [4,600]` except

```
E = {398, 420, 421, 443, 465, 487, 509, 510, 531, 532, 553, 554, 575, 576}.
```

*Proof.* Lemma 4.1 with the exact means and variances of Lemma 4.2, evaluated
at every `L` in the range by the verifier (exact integers and `Fraction`s).
The verifier pins the exact values at `L = 4` and the exact exception tuple,
and checks that at every non-exception the bound is `>= 3/8`. []

**Corollary 4.4.** At `n = n_L` and every `L in [4,600] \ E`, `(M1)` is
false: `E[Psi_Z(|Z-Z'|)] >= 3/8` for every coupling. In particular the pair
form cannot be refuted by a box witness at those `L`, and thirteen of the
exceptions lie in the positive range `[4,464] u [466,600]`.

*Proof.* `(M1)` requires `< 3/8`. The positive range is the audited Theorem D1
of [x10-o7-anti2-506.md](x10-o7-anti2-506.md) with
[x10-o7-anti3-506.md](x10-o7-anti3-506.md) and
[x10-o7-anti6-506.md](x10-o7-anti6-506.md) (imported audited). []

## 5. The refutation attempt at `L = 4` (recorded failed approach)

The attempt combined (a) Berry-Esseen with constant `1` (imported standard,
as in [x10-o3-reg-506.md](x10-o3-reg-506.md) §1), (b) the quantile coupling
`|Z-Z'| <= Delta` a.s. with `F_S(t+Delta)-F_S(t) >= sup_t |F_g-F_S|` for all
`t`, and (c) the unit-coordinate window bound of
[x10-o7-m0-506.md](x10-o7-m0-506.md) Lemma M0-1 for `Psi_Z(Delta)`. It
fails at step (a): the Gaussian comparison must include the mean shift
`D`, not only `|sigma_g - sigma_S|`; the exact pin is
`D^2/(n Var_g) = 7243443584398155547561164800 / 20411101865638313412719`
(so `D/sigma_g > 547`, i.e. the two laws are separated by more than `547`
standard deviations and no coupling can make the CDF gap small).
Step (c) is also
invalid outside Lemma M0-1's conditioning: the `floor(delta)+1` count is the
unit-span count for `N_0` after conditioning on `(N_j)_{j>=1}`, not a count
for the full `Z`, whose lattice span is `59^{-(L-K_L-1)}` (R-O7PQ-4; the
earlier text said `59^{-(K+1)}`, which contradicts R-O7W-5 of
[x10-o7-w-506.md](x10-o7-w-506.md)). The
intermediate variance-only version printed a bound `0.044...`, which
Theorem 4.3's `0.9998...` at `L = 4` refutes; do not retry the
variance-only comparison.

## 6. What remains

- **The pair form.** Open. By Theorem 3.4 the statement `(MW)` suffices for
  it (R-O7PQ-2: it is not proved equivalent), or any other argument
  excluding a box witness when `(M1)` holds. No pair counterexample is known
  and no proof is known.
- **The fourteen exceptions** of Theorem 4.3. At `465`, `(6.1)` is refuted
  (audited). At the other thirteen, `(6.1)` holds and `(M1)` is undecided;
  the Gaussian comparison estimates `E[Psi]` between about `0.40` and `1`
  (**computed float, evidence only**), so a refutation there would need an
  exact anti-concentration input, not a mean-shift bound.
- **Where a refutation could still come from.** Any `(L,n)` with both a box
  and `(M1)`. `(M1)` is proved on `[40000,46000]` at `n_L` (m0 Theorem M0-6,
  repaired scope) and `(6.1)` is open there; on the positive range `(M1)` is
  false outside `E` by Corollary 4.4.
- **O7.** Unchanged: **OPEN**; E27 keeps its label.

The exact missing statement, restated: for every `L >= 2` and `n >= 1` at
the two-run pair with inert upper box side,
`Pr_S[A >= u_g(7/8)] <= 1/8` implies
`min_w Pr_S[A(w) >= u_g(w,7/8)] <= 1/8`.

## 7. Finite verifier

`python3 docs/research/verify_506_x10_o7_qpair.py` prints
`OK (74 exact checks)` in about 27 s at 13.5 MB. Blocks:

- [A] the setting pins (`n_L = 14720000`, lengths `h = L+6`, `m = 2L+12`,
  `K_L = 0`) and the exact start profiles at `A^L`, by the closed form and by
  a direct circular-window count;
- [B] `P_d` against an independent convolution expansion, the pinned
  per-read laws of `k` (every value), and `q <= 1/2` with exact pins;
- [C] the pinned means and variances, and the PGF mean identity against the
  atom sum;
- [D] the pinned mean shift `D` and `D^2/(n Var_g) > 300000`;
- [E] the barrier at `L = 4` with every intermediate pinned and the final
  bound `>= 3/8`;
- [F] the scan `L = 4..600`: the exact exception tuple, the pinned blocks
  `[420,421]` and `[509,510]`, `L = 465`, `L = 600`, and that every
  exception but `465` lies in the positive range;
- [G] real mutations: dropping `V'`, the `16 -> 8` constant, an extra factor,
  and dropping the clamp at `L = 465` (which crosses `3/8` there);
- [H] the mean-shift lemma on a toy law, including why the clamp is needed.

The independent audit verifier
[`verify_506_x10_o7_qpair_audit.py`](verify_506_x10_o7_qpair_audit.py) is
separate (no shared code): it recomputes the pair structure for `L = 2..40`,
the maximal-witness counterexample and the `K = 20` toy, the per-read moments
by a full read-law coefficient recurrence (cross-checked against Lemma 4.2),
the whole scan `L = 4..600`, the mean shift and the `L = 4` barrier, and spot
certificates of Theorem M0-6 at `L = 40000, 46000` (more with `--long`);
`OK (973960 exact checks)` in about 35 s at 15 MB.

## 8. Audit repairs (R-O7PQ-1--R-O7PQ-5, 2026-12-19)

Applied by the independent audit
[x10-o7-qpair-506-review.md](x10-o7-qpair-506-review.md) (audit verifier
`verify_506_x10_o7_qpair_audit.py`, no shared code).

- **R-O7PQ-1 (2026-12-19).** Lemma 3.1's joint conclusion
  `Pr_g[A >= ell*] >= 7/8` is not established and is removed from the
  statement; only `ell*_w >= ell_w`, the per-coordinate marginal tails and
  `Pr_S[A >= ell*] <= Pr_S[A >= ell]` remain. The proof's "closed down-set"
  step gives the marginal conclusion only; the exact two-coordinate
  counterexample is `(0,0): 3/4, (1,-1): 1/8, (-1,1): 1/8`, where
  `ell* = (0,0)`, `Pr[A >= (-1,-1)] = 1` but `Pr[A >= (0,0)] = 3/4`.
- **R-O7PQ-2 (2026-12-19).** Theorem 3.4's "exactly" and its sentence "if
  (MW) fails at some `(L,n)` where `(M1)` holds, the pair form is refuted"
  are narrowed: (MW) is sufficient for the pair form; a box witness with
  `(M1)` refutes it and then (MW) fails, but (MW) failure alone does not.
  §6's "exactly the statement (MW)" is narrowed the same way.
- **R-O7PQ-3 (2026-12-19).** The `K = 20` toy does not violate (MW) at
  `ell*`: with `X = {1..10: 7/80, -77/2: 1/8}` one has `ell* = 1` at every
  coordinate and joint `S`-tail `7/8` at `ell*`. What the toy shows is the
  negative dependence at the box's own lower side `-10` (all `S`-marginals
  `7/8`, box mass `0`). Corrected in §0, Theorem 3.4 and its proof.
- **R-O7PQ-4 (2026-12-19).** §5's "the full `Z` has lattice span
  `59^{-(K+1)}`" is false; the span is `59^{-(L-K_L-1)}` (as in R-O7W-5 of
  [x10-o7-w-506.md](x10-o7-w-506.md)). The reason for the invalidity of the
  unit-coordinate lattice step is unchanged: the `floor(delta)+1` count is
  the conditional count for `N_0`, not a count for the full `Z`.
- **R-O7PQ-5 (2026-12-19).** Documentation repair of
  [verify_506_x10_o7_qpair.py](verify_506_x10_o7_qpair.py): its docstring
  said "the ten pinned EXCEPTIONS"; `EXCEPTIONS` has fourteen. No check
  changes (the count stays `74`).

## Ledger

**Question.** (1) Repair [x10-o7-m0-506.md](x10-o7-m0-506.md) after the
Theorem Q refutation. (2) Decide Theorem Q's pair form at the two-run pair:
prove `(M1) => (M0)` from pair-specific structure, or refute it with a pair
witness with `E[Psi] < 3/8` at a computed `L`.

**Result.** (1) Done: R-O7M0-8 withdraws Corollary M0-7; only Theorem M0-6's
exact computation `(M1)` on `[40000,46000]` stands, and `(M0)`/`(6.1)` there
are open. (2) Not decided. Proved: the pair structure (Lemma 2.1--2.3), the
maximal-witness reduction (Theorem 3.4, narrowed R-O7PQ-1--3), and the
mean-shift barrier
(Theorem 4.3): at `n = n_L`, `(M1)` fails for every `L in [4,600]` except the
fourteen pinned values, thirteen of which lie in the audited positive range.
No refutation of the pair form is available on the known range.

**Epistemic class.** Proved here: Lemmas 2.1--2.3, 3.1 (narrowed
R-O7PQ-1), 3.2, 3.3, 4.2, and the conditional Theorem 3.4 (narrowed
R-O7PQ-2) / Lemma 4.1. Imported audited: Lemma 3 and the
smoothing inequality (Theorem Q context), the positive range `[4,464] u
[466,600]` and the failure at `465`, and the inert-upper-side criterion.
Imported standard: Chebyshev's inequality and Berry-Esseen with constant
`1` (the latter only in the recorded failed attempt). Computed exact
(verified finite): Theorem 4.3's scan, the `L = 4` pins, and the exception
tuple. Computed float (evidence only): the Gaussian `E[Psi]` estimates at the
exceptions. Withdrawn: Corollary M0-7 of the m0 note (not established).
Open: the pair form `(MW)`, `E[Psi]` at the fourteen exceptions, `(H-cov)`,
Lemma W in general, O7 in general.

**Assumptions.** The #506 benchmark and scope lock; exactly
`epsilon = 1/20`; the two-run pair; `n = n_L` for the finite computation; the
audited imports at their scopes.

**Evidence.** Sections 2--4; [verify_506_x10_o7_qpair.py](verify_506_x10_o7_qpair.py),
`OK (74 exact checks)`; independent audit verifier
[verify_506_x10_o7_qpair_audit.py](verify_506_x10_o7_qpair_audit.py),
`OK (973960 exact checks)` in about 35 s at 15 MB, no shared code.

**Failed approaches.** The variance-only Gaussian comparison with the
unit-coordinate lattice count at `L = 4` (Section 5). The general Theorem Q
proof (refuted, R-O7TQ-1--R-O7TQ-8) is not reused. The product-law,
Hellinger/TV, and single-coordinate Bernstein routes to `(6.1)` were closed
in earlier packets and are not retried.

**Recommended next packet.** Attack (MW) directly: the exact thresholds
`u_g(w,7/8)` are computable per coordinate, and (MW) is a statement about the
negative dependence of `(A(w))_w` under `S` at those thresholds; the pair's
window family is closed under the shifts `w_j -> w_{j+1}` and the read-level
relation `k(Y,w_j) = k(Y,A^L) + 1[Y_j=A] - 1[Y_j=C]` is the structure to
exploit. Alternatively, compute exact anti-concentration at one of the
thirteen exceptions to try to refute the pair form there.

**Branch and commit.** `research/506-s50-o7qpair-20261219`, based on
`origin/optimal-noisy` (`4bd013b6`); commits recorded in the final packet
ledger. Repairs R-O7PQ-1--R-O7PQ-5 applied on
`research/506-s50-o7pairaudit-20261219` (2026-12-19).
