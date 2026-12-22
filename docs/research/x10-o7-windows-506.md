# X10 O7 windows: exact per-read reduction and exact moments of the `L-2` middle-window minimum - no refutation of the min-over-`L` comparison (the Bernstein step is withdrawn, R-O7WD-1)

Status: **research note; independently audited on 2026-12-22 with repairs
R-O7WD-1--R-O7WD-7, see
[x10-o7-windows-506-review.md](x10-o7-windows-506-review.md). O7 stays OPEN
and E27 keeps its label; no milestone completion is claimed.** Session 50,
2026-12-22, branch `research/506-s50-o7windows-20261222` (its base commit
`9a0912b0` is an ancestor of the later merged `origin/optimal-noisy` tip).
Exactly `epsilon = 1/20`; no Lean. It answers question (b) of the
recommended next packet of
[x10-o7-berry-506.md](x10-o7-berry-506.md) §Ledger / the audit of
[x10-o7-orthant-506.md](x10-o7-orthant-506.md) §6: the **min-over-`L`
comparison** for the `L-2` exchangeable middle windows, which is the term that
makes the union bound fail.

It proves the exact per-read reduction of the middle-window minimum, computes
its first two moments exactly (certified rational intervals) at `L = 465` and
`L = 20000` for both truths, and computes the Bernstein exponent of the
average of the per-read minima: `8.2062...e13` at `465` and `5.5192...e11`
at `20000`. **The audit withdraws the step from that average to the minimum
of the window averages** (R-O7WD-1): the average of the minima is below the
minimum of the averages, so the Bernstein bound is an upper bound on
`Pr_S[(1/n) sum_i m(Y_i) >= t]` and gives only
`Pr_S[M >= t] >= Pr_S[(1/n) sum_i m(Y_i) >= t]`, not the reverse. Hence the
min-over-`L` comparison and the full `(L+2)`-coordinate orthant lower bound
at `ell*` are **not** refuted at either length; both stay **OPEN**. It does
not decide `(M0)` or `(6.1)` at `L = 20000`, does not prove Lemma W and does
not close O7; no uniform-in-`L` statement is proved.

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
[x10-o7-berry-506.md](x10-o7-berry-506.md) with
[x10-o7-berry-506-review.md](x10-o7-berry-506-review.md) (R-O7BE2-1--4);
[x10-o7-orthant-506.md](x10-o7-orthant-506.md) with its review
(R-O7OR-1--6); [x10-o7-m0pair-506.md](x10-o7-m0pair-506.md) with its review
(R-O7MP-1--7); [x10-o7-agg2-506.md](x10-o7-agg2-506.md) with its review
(R-O7AG-1--4); [x10-o7-quant-506.md](x10-o7-quant-506.md) with its review
(R-O7Q-1--7); [x10-o7-m0-506.md](x10-o7-m0-506.md) with its review
(R-O7M0-1--7, Corollary M0-7 withdrawn); and the earlier O7 notes
(`mw`, `be`, `qpair`, `anti4`--`anti7`, `sparse`) with their reviews.

Companion finite verifier:
[verify_506_x10_o7_windows.py](verify_506_x10_o7_windows.py) (standard
library only; integers and `Fraction`s only; no randomness; no floating
point in any decision; own code, no code shared with any other 506 verifier;
`OK (101 exact checks)` in about 75 s with peak RSS about 205 MB (R-O7WD-7);
blocks `A=23 B=14 C=12 D=11 E=17 F=14 G=10`; `--quick` skips `L = 20000` and
prints `OK (68 exact checks)`).

Labels: **proved here**, **imported audited** (named note with independent
PASS audit, at that scope), **imported standard** (textbook inequality in
explicit form), **verified finite** (exact bounded computation; listed
instances only), **computed exact** (exact rational or integer value),
**open**, **refuted**.

## 0. Result

Setting as in [x10-o7-orthant-506.md](x10-o7-orthant-506.md) §0--§1
(imported audited, R-O7OR-1--6): the two-run pair `S_L = A^{L+5}C`
(`h = L+6`) and `g_L = A^{L+12} C A^{L-2} C` (`m = 2L+12 = 2h`), the channel
`K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`), `K_L = floor(L/25)`,
`eta_L = (59/56)^L 59^{-(K_L+1)}`, `B_L = 2L+12`,
`n_L = ceil(4 B_L^4 (B_L+3))`, `k(Y,w) = #{i : Y_i != w_i}`,
`f(k) = (59/56)^L (-1/59)^k 1[k > K_L]`, `F_w(Y) = f(k(Y,w))`,
`A(w) = (1/n) sum_i F_w(Y_i)`, `phi_x(w) = E_x[F_w]`, and for the
`L+2 = 20002` windows `T(g) = {A^L} u {w_j : 0 <= j <= L-1} u {B}` with
`w_j = A^j C A^{L-1-j}`, `B = C A^{L-2} C`,

```
(6.1)  exists a box I = prod_w [p_g(w)-tau_w, p_g(w)+tau_w]
       with Pr_g[A in I] >= 7/8  and  Pr_S[A in I] <= 1/8 ;
ell*_w = u_g(w,7/8) = max{ell : Pr_g[A(w) >= ell] >= 7/8} .
```

**Lemma E1 (exchangeability of the middle windows; proved here, proof repaired R-O7WD-2).** *For every
`L >= 3` and every `1 <= j, j' <= L-2`, the laws of `(A(w))_{w in T(g)}` under
both truths are invariant under `w_j -> w_{j'}`, hence `phi_x(w_j)` and
`u_g(w_j,7/8)` do not depend on `j`.* Write `ell*_mid = u_g(w_1,7/8)`.

*Proof (R-O7WD-2: the earlier proof rotated the truth, which does not act on
the read coordinates; exact counterexample `q_g(AAAC) != q_g(CAAA)` at
`L = 4`).* Every length-`L` window of `g_L` is `A^{L-2}` in its middle, so the
window multiset `{A^L x 13} u {w_j x 2 : 1 <= j <= L-2} u {w_0, w_{L-1}} u
{B}` is invariant under every permutation of the middle positions `1..L-2`
(and under the endpoint swap). The read law `q_g = (1/m) sum_s
K^{tensor L}(.|window_s)` is therefore invariant under those permutations of
the read positions; for `S_L` the multiset `{A^L x 6} u {w_j x 1}` is
invariant under every permutation. If `pi` is such a permutation, then
`F_{w_j}(pi Y) = F_{w_{pi^{-1}(j)}}(Y)`, so the joint law of `(F_{w_j})_j`
is invariant under `pi`, and the middle permutations act transitively on
`1..L-2`; the marginal laws, hence `phi_x` and every quantile `u_g(.,7/8)`,
agree. []

The object of this packet is
`M = min_{1 <= j <= L-2} A(w_j)` and the two statements the orthant route
needs:

```
(MinL)  Pr_S[ M >= ell*_mid ] >= 1/8        (the middle-window min comparison) ;
(Orth)  Pr_S[ A >= ell* ]     >= 1/8        (the full (L+2)-coordinate
                                            lower orthant at band thresholds) .
```

`(MinL)` is the middle factor of `(Orth)`; `(Orth)` is the exact remaining
joint lower-orthant statement recorded in the orthant note (it would show
that the vector `ell*` itself cannot be the lower side of a box; it does not
by itself decide the box statement, since a box with smaller lower sides is
not excluded by a joint bound at `ell*`). Neither is decided by this note.
The original version claimed both refuted at two lengths; that claim is
withdrawn (R-O7WD-1) and both stay **OPEN**. What is proved:

**Theorem W1 (per-read minimum reduction; proved here).** *For every read
`Y` put `D(Y) = {1[Y_j = A] - 1[Y_j = C] : 1 <= j <= L-2}`, the set of shifts
attainable at the middle windows. Then `k(Y,w_j) = k(Y,A^L) + delta_j(Y)` with
`delta_j(Y) = 1[Y_j = A] - 1[Y_j = C]`, and*

```
m(Y) := min_{1<=j<=L-2} F_{w_j}(Y) = min_{d in D(Y)} f(k(Y,A^L) + d) ,
       D(Y) = {+1 if some interior Y_j = A, -1 if some interior Y_j = C,
               0 if some interior Y_j in {G,T}} ,
M = min_j A(w_j) >= (1/n) sum_i m(Y_i) .
```

*Proof.* `w_j` is `C` at position `j` and `A` elsewhere, so
`k(Y,w_j) = k(Y,A^L) + 1[Y_j = A] - 1[Y_j = C]`; apply `F` and minimise. The
last inequality is `min_j (1/n) sum_i F_{w_j}(Y_i) >= (1/n) sum_i min_j
F_{w_j}(Y_i)`. []

**Theorem W2 (exact min moments; computed exact with certified intervals).**
*At `n = n_L` (the moments do not depend on `n`), with the exact read law of
the pair:*

| truth | `E[m]/eta_L` | `E[m^2]/eta_L^2` |
|---|---|---|
| `S`, `L = 465` | `-1.486835e-1` | `1.486402e-1` |
| `g`, `L = 465` | `-1.486833e-1` | `1.486399e-1` |
| `S`, `L = 20000` | `-7.296378e-12` | `7.293915e-12` |
| `g`, `L = 20000` | `-7.296387e-12` | `7.293923e-12` |

*Each is a rational interval with a rigorous truncation bound (`<= 10^-20`
in `eta_L` units); at `L = 465`, `sd(m)/eta_L ~ 0.3557`, at `L = 20000`,
`sd(m)/eta_L ~ 2.70e-6`.*

The engine is described in §2; it reproduces the audited single-window
`L = 20000` table (`phi_S(w_1)/eta_L in [-1.879520e-12, -1.879510e-12]`,
`sd_S(F_{w_1})/eta_L in [1.385802e-6, 1.385803e-6]`, orthant §3, R-O7OR-1--6)
independently, and is validated against exhaustive read enumeration at
`L = 4..7` for both truths.

**Theorem W3 (Bernstein certificate for the average of the per-read minima;
the step to `M` is WITHDRAWN by R-O7WD-1).** *At `L in {465, 20000}`,
`n = n_L`, let `t = phi_g(w_1) - (6/5) sd_g(F_{w_1})/isqrt(n_L)`. Then
`t <= ell*_mid` (Theorem QT of [x10-o7-be-506.md](x10-o7-be-506.md),
imported audited R-O7BE-1--4; its hypothesis `Phi(6/5) - eps_g >= 7/8` is
checked exactly with rational `Phi` bounds), and*

```
Pr_S[ (1/n) sum_i m(Y_i) >= t ] <= exp(-E_L) ,
E_465 >= 8.2062e13 ,      E_20000 >= 5.5192e11 .
```

*Proof.* For the averages of the iid `m(Y_i)` with `mu = E_S[m]`,
`v = Var_S(m)`, `b = 2 eta_L` (`|m| <= eta_L`) Bernstein's inequality
(imported standard) gives
`Pr[avg >= t] <= exp(-n(t-mu)^2/(2v + 2b(t-mu)/3))`; the verifier checks the
exact integer inequality `n (t_lo-mu_hi)^2 > 10^6 (2 v_hi + 2 b (t_lo-mu_hi)/3)`
with `t_lo <= t`, `mu_hi >= mu`, `v_hi >= v`. []

**R-O7WD-1 (2026-12-22).** The displayed chain of Theorem W3 as originally
written, `Pr_S[M >= t] <= Pr_S[(1/n) sum_i m(Y_i) >= t]`, is false: Theorem
W1 gives `(1/n) sum_i m(Y_i) <= M` pointwise, so
`{(1/n) sum_i m(Y_i) >= t} subset {M >= t}` and the inequality runs the other
way. Exact instance at `L = 4`, two reads `AACA` and `AAGC`: the average of
the minima is `-0.0001436...` and the minimum of the averages is
`0.0083309...`; at `t = 0.0041` the second event holds and the first does not.
Hence the Bernstein bound does not bound `Pr_S[M >= ell*_mid]` from above.

**Corollary W4 (WITHDRAWN by R-O7WD-1; not established).** The claimed
conclusion was `Pr_S[A >= ell*] <= Pr_S[M >= ell*_mid] <= exp(-E_L) < 1/8`,
hence `(MinL)` and `(Orth)` false at both lengths. The first containment is
correct (given Lemma E1); the second inequality is the withdrawn step of
Theorem W3. `(MinL)` and `(Orth)` stay **OPEN**.

**What is not proved.** `(M0)` and `(6.1)` at `L = 20000` stay **OPEN**. The
`ell*` orthant route is **not** removed: the only upper bound proved is on
the average of the per-read minima, and it does not bound the minimum of the
window averages (R-O7WD-1). No uniform-in-`L` version of Theorem W3 or of
`(MinL)`/`(Orth)` is proved: the exact moments are computed at two lengths
only, and a uniform version would need uniform bounds on `E_S[m]` and
`Var_S(m)`, which this note does not supply. No general lower bound is
claimed, Lemma W stays **OPEN**, and O7 stays **OPEN**.

## 1. Setting and imports

The pair, the read law, the window family with its multiplicities
(`13, 2, ..., 2, 1, 1, 1`), the box normal form, the inert upper side and the
quantile conventions are as in [x10-o7-orthant-506.md](x10-o7-orthant-506.md)
§0--§1 and [x10-o7-sparse-506.md](x10-o7-sparse-506.md) §2, in repaired form
(R-O7OR-1--6, R-O7SP-1--10). Imported audited inputs, at their stated
scopes:

- the shift identities `delta_j in {-1,0,1}`, `delta` at `A^L` equal `0` and
  `delta` at `B` in `{-2,...,2}`, and the three-value mean structure, from
  [x10-o7-mw-506.md](x10-o7-mw-506.md) (R-O7MW-1--6);
- the box normal form and quantile equivalence, and the inert upper side
  `eta_L < min_w p_g(w)` for `L >= 25`
  ([x10-o7-sparse-506.md](x10-o7-sparse-506.md) Lemma 3, R-O7SP-9/10;
  [x10-o7-m0pair-506.md](x10-o7-m0pair-506.md) Lemma 1, R-O7MP-7);
- Theorem QT (`u_x(w,7/8) >= phi_x(w) - z sd_x(w)/sqrt n` for every rational
  `z` with `Phi(z) - rho_x/(sigma_x^3 sqrt n) >= 7/8`) of
  [x10-o7-be-506.md](x10-o7-be-506.md), R-O7BE-1--4, and the reverse
  Berry-Esseen inequality (an upper bound on `u_g`) of the orthant note,
  R-O7OR-3;
- the single-coordinate obstruction at `L = 20000`
  ([x10-o7-m0pair-506.md](x10-o7-m0pair-506.md) Theorem D, R-O7MP-1--7), the
  union-bound vacuity (orthant Theorem 3, R-O7OR-2) and the refutation of
  `(H-cov)` for `L >= 20000`
  ([x10-o7-quant-506.md](x10-o7-quant-506.md) Theorem HC, R-O7Q-1--7).

Imported standard: Bernstein's inequality for bounded iid variables in the
form displayed in Theorem W3; the multiplicative Chernoff bound; the
alternating-series (Leibniz) bounds; `pi in (333/106, 355/113)`.

## 2. The exact engine

The one-read law of the pair is a mixture over the `h` (resp. `m`) starts of
`K^{tensor L}`. The three letter classes `A`, `C`, `O = {G,T}` are enough:
for a clean letter `t`, `P(Y = A)`, `P(Y = C)`, `P(Y = O)` are
`(19/20,1/60,1/30)` for `t = A`, `(1/60,19/20,1/30)` for `t = C` and
`(1/60,1/60,29/30)` for `t = O`.

For a mask `R subset {A,C,O}` let `N_R` be the event "no interior position
carries a letter of `R`". For a window `w` the generating polynomial of
`k(Y,w)` under `N_R` is a product over positions of linear factors
`(a z + b)/60`, where `(a,b) = (60(1-P(w_i|x_i)), 60 P(w_i|x_i))`; for `w = A^L`
this gives `a z + b = 3 z + 57` at an `A` position, `59 z + 1` at `C` or `O`.
The start window is a length-`L` window of the circular truth, so the product
depends only on the counts of the three types: the verifier aggregates the
`h` starts into at most five type-count tuples (exactly `4` for `S` and `5`
for `g` at both lengths, checked).

The coefficient sequence of `prod_t (A_t z + B_t)^{p_t}` is generated by
`R P' = P W` with `R = prod_t (A_t z + B_t)` and
`W = sum_t p_t A_t prod_{t' != t}(A_{t'} z + B_{t'})`, one exact integer
recurrence step per coefficient with the division by `R_0 (k+1)` asserted
exact. `1[D exact]` is expanded by inclusion-exclusion into the `N_R`:
`1[\text{letter present}] = 1 - N_{letter}`, `1[\text{letter absent}]
= N_{letter}`. Then `E[m 1[D]] = sum_k m(k,D) P(k,D)` with
`P(k,D) = sum_R coef(D,R) [z^k] Q_R / 60^L`, and `E[m^2 1[D]]` the same with
`m(k,D)^2`. All sums are accumulated as integers over a common
`59`-power denominator; one exact rational division is done at the end of
each truth.

The truncation `k <= Kcut` (`200` at `465`, `2000` at `20000`) is certified
by the Chernoff bound `Pr[k >= t] <= exp(-mu (y-1)^2/(y+1))`,
`y = t/mu`, `mu = E[k]` computed exactly, which at the pinned cutoffs is
below `10^-20` (and above `10^-20` at `t = 60`, so the cutoff is
load-bearing).

## 3. The exact constants (the exponent is for the average of the minima)

At `L = 20000`: `K_L = 800`, `n_L = 410245525631200707804160`,
`eta_L in [6.71786e-966, 6.71787e-966]`, `phi_g(w_1)/eta_L
= -1.879515e-12`, `sd_g(F_{w_1})/eta_L = 1.385802e-6`,
`t/eta_L = phi_g/eta_L - (6/5) sd_g/(eta_L isqrt(n_L))`,
`mu_S/eta_L = E_S[m]/eta_L = -7.296378e-12` and
`sd_S(m)/eta_L ~ 2.70e-6`. Hence `t - mu_S >= 5.4168e-12 eta_L`, about
`1.3e6` standard deviations of the average `(1/n) sum_i m(Y_i)`, and the
Bernstein exponent for that average is at least `5.5192e11`.

At `L = 465`: `t - mu_S >= 1.1076e-1 eta_L` and `sd_S(m)/eta_L ~ 0.3557`,
so the gap is about `1.7e7` standard deviations of the average, and the
exponent is at least `8.2062e13` (`n_L = 2.98e15`).

The two lengths show the two regimes: at `465` the per-read mean is
macroscopic (`-0.149`) and the exponent comes from the sample size; at
`20000` the per-read mean is tiny (`-7.3e-12`) but still several times
`|ell*|`, and the exponent is enormous. **All these exponents are for the
average of the per-read minima**; they say nothing about the minimum of the
window averages (R-O7WD-1).

**Consequence for the union bound (narrowed, R-O7WD-1).** The orthant
note's Theorem 3 shows the union bound over the `L-2` middle windows is
vacuous because each term is at least `118/10000`. The present note does
**not** improve on that: the probability that *all* middle windows stay
above `ell*_mid` is not bounded here, and the Bernstein bound on the average
of the minima does not bound it. The joint middle-window mass remains
**OPEN**.

## 4. Recorded failed approaches (not retried as stated)

- *The union bound over the `L-2` middle windows.* Vacuous (orthant
  Theorem 3, R-O7OR-2); no refinement is given here (R-O7WD-1: the joint
  term was claimed to be `~0`; that claim is withdrawn).
- *The pointwise-domination statistic of orthant Theorem 1.* `z > 10^4` at
  `L = 20000` (R-O7OR-1); not retried.
- *The second-moment `(H-cov)` route.* Refuted for `L >= 20000`
  ([x10-o7-quant-506.md](x10-o7-quant-506.md) Theorem HC, R-O7Q-1--7).
- *The single-coordinate witness route.* Obstructed at `L = 20000`
  ([x10-o7-m0pair-506.md](x10-o7-m0pair-506.md) Theorem D).
- *The two-coordinate Berry-Esseen orthant at the binding pair.* It brackets
  `Pr_S[A(B) >= ell*_B, A(A^L) >= ell*_{A^L}]` from below, which cannot
  certify `(MinL)`. The earlier final clause ("the middle block is not
  [above `1/8`]") is withdrawn (R-O7WD-6): the middle block's joint mass is
  not computed in this note.
- *Theorem Q `(M1) => (M0)`.* Refuted in general, open at the pair; not
  retried.

## 5. What this implies for O7 and E27

O7 is the shared `(P-sound)` certificate self-check. This note attacks the
joint lower-orthant input at the two-run pair at two lengths, one of which
(`20000`) is where the single-coordinate certificate is obstructed. It does
not decide the joint lower-orthant mass: the claimed refutation of the
`ell*` orthant is withdrawn (R-O7WD-1), and `Pr_S[A >= ell*] >= 1/8` and
`Pr_S[M >= ell*_mid] >= 1/8` both stay **OPEN**. It does not construct a box,
does not decide `(M0)`/`(6.1)`, does not prove a uniform-in-`B` statement and
does not prove Lemma W. **O7 stays OPEN; E27 keeps its label.** The pair
window for `(M0)` stays `L >= 2001` outside the pins (R-O7MP-1).

## 6. Finite verifier

`python3 docs/research/verify_506_x10_o7_windows.py` prints
`OK (101 exact checks)` in about 75 s with peak RSS about 205 MB (76 s and
203 MB measured on billy-dev, R-O7WD-7; exact
integers and `Fraction`s only; no floating point in any decision; every block
count asserted; every block failure fatal; `--quick` prints
`OK (68 exact checks)` for `L = 465` only). Blocks:

- [A] setting pins: lengths, `n_L`, the `eta_L` 6-digit bracket at `20000`
  (and that `19999` is outside it), the inert upper side, the start
  aggregates (`4` for `S`, `5` for `g`, covering `h` resp. `m` starts);
- [B] exhaustive read enumeration at `L = 4..7` for `S` and at `L = 4..6`
  for `g`: `E[m]` and `E[m^2]` from the engine equal the brute-force values;
- [C] the coefficient recurrence against direct expansion (including the
  `R_0 = 0` branch);
- [D] single-window moments at `w_1`, pinned against the audited orthant
  table at `L = 20000` independently;
- [E] the certified min-moment intervals of Theorem W2, with exact pins;
- [F] Theorem W3: the QT and reverse-BE side conditions with rational `Phi`
  bounds, the gap, and the exponent pins `>= 8e13` / `>= 5e11`;
- [G] eight semantic mutations, each killed by a named check: dropping `O`
  from the delta set, flipping the sign of `f`, the `eta` exponent `K`, a
  single middle window instead of the minimum (gap not positive), a
  truncation at `k = 60` (Chernoff not certified), `f` without the parity
  sign, a one-position delta set, and the middle window read as `A` at the
  `C` position. Two further weakenings are recorded, not hidden: the
  Bernstein check survives without the factor `2` in the variance term (by
  design it is a sufficient bound), and with `b = eta` instead of `2 eta`.

## 7. Audit repairs (R-O7WD-1--R-O7WD-7, 2026-12-22)

Applied by the independent audit
[x10-o7-windows-506-review.md](x10-o7-windows-506-review.md) (audit verifier
[verify_506_x10_o7_windows_audit.py](verify_506_x10_o7_windows_audit.py),
`OK (301 exact checks)`, no shared code). The exact moments, the exponent
constants and Theorem W1 were independently reproduced.

- **R-O7WD-1.** Theorem W3's chain used
  `Pr_S[M >= t] <= Pr_S[avg m >= t]`, which is false: `avg m <= M` pointwise,
  so `{avg m >= t} subset {M >= t}`. The Bernstein bound is an upper bound on
  the average of the per-read minima only. Corollary W4 and every "refuted"
  sentence for `(MinL)`/`(Orth)` are withdrawn; both stay OPEN.
- **R-O7WD-2.** Lemma E1's proof rotated the truth, which leaves the read law
  unchanged but does not map `w_j` to `w_{j+1}` on the read side; exact
  counterexample at `L = 4`, `q_g(AAAC) != q_g(CAAA)`. Replaced by the proof
  from the invariance of the truth's window multiset under permutations of
  the middle positions (every window of `g_L` is `A^{L-2}` in the middle).
  The conclusion is verified finite for `L = 3..15` as well.
- **R-O7WD-3.** The `[B]` docstring claims the per-read min identity is
  tested; the block's brute force uses the delta-set reduction on both
  sides, so it tests the moment engine only. The audit verifier tests the
  identity directly against `min_j F_{w_j}(Y)` (it holds).
- **R-O7WD-4.** `[D]` truncates the single-window series at `Kcut` without a
  certified Chernoff tail, so the `sd_g(w_1)` entering `t` is a computed
  value, not a rigorous bracket. The audit recomputes it exactly:
  `phi_g(w_1)/eta_L = -1.87951680172e-12`, `sd_g(F_{w_1})/eta_L =
  1.38580295039e-6` at `20000` and `-0.03792274788`, `0.193223492997` at
  `465`; the QT hypothesis holds with margin about `0.0099`.
- **R-O7WD-5.** In `verify_506_x10_o7_windows.py`, `inv_sqrt_2pi_bracket`
  took its lower bound from the `pi_lo` side; the correct lower bound is
  `sqrt_bracket(113/710)[0]` (the returned value was accidentally valid).
  Repaired; the check count is unchanged.
- **R-O7WD-6.** The two-coordinate bullet of §4 is narrowed: the middle
  block's joint mass is not computed.
- **R-O7WD-7.** The verifier runs in 76 s at 203 MB peak RSS here, not
  72 s under 200 MB; the memory figure is raised.

## Ledger

**Question.** At exactly `epsilon = 1/20` under the #506 scope lock, decide
the min-over-`L` comparison for the `L-2` exchangeable middle windows
`Pr_S[min_j A(w_j) >= ell*_mid] >= 1/8` (recommendation (b) of the orthant
packet), or the full `(L+2)`-coordinate orthant lower bound
`Pr_S[A >= ell*] >= 1/8` at band thresholds; or give the exact obstruction.

**Result.** No decision; the claimed refutation is withdrawn (R-O7WD-1).
Proved here: Theorem W1 (exact per-read minimum reduction), Theorem W2
(exact min moments `E_S[m]/eta_L = -1.486835e-1` / `-7.296378e-12`,
`E_S[m^2]/eta_L^2 = 1.486402e-1` / `7.293915e-12`, and the `g` rows), and
the Bernstein exponent of the average of the minima (`>= 8.2062e13` at
`465`, `>= 5.5192e11` at `20000`). The step from that average to
`M = min_j A(w_j)` is false as written: `(1/n) sum_i m(Y_i) <= M`, so the
Bernstein bound gives a lower bound on `Pr_S[M >= t]`, not an upper bound.
Corollary W4 is withdrawn; `(MinL)` `Pr_S[M >= ell*_mid] >= 1/8` and
`(Orth)` `Pr_S[A >= ell*] >= 1/8` stay **OPEN** at both lengths. Open as
well: `(M0)`/`(6.1)` at `L = 20000`, a uniform-in-`L` version, the box
construction at other thresholds, Lemma W in general, O7 in general. No
obstruction that closes O7 was found; no general lower bound is claimed.

**Epistemic class.** Proved here: Lemma E1 (proof repaired R-O7WD-2),
Theorems W1--W2, and the Bernstein bound on the average of the minima
(from the exact arithmetic of the verifier and the audited imports).
Withdrawn: Theorem W3's step to `M`, Corollary W4 (R-O7WD-1). Imported
audited: mw's shift identities (R-O7MW-1--6), sparse Lemma 3 (R-O7SP-9/10),
m0pair Lemma 1 and Theorem D (R-O7MP-1--7), be Theorem QT (R-O7BE-1--4),
orthant Theorems 1--3 and the reverse BE inequality (R-O7OR-1--6), quant
Theorem HC (R-O7Q-1--7). Imported standard: Bernstein, Chernoff, Leibniz
series, `pi` bracket. Computed exact: every moment, coefficient sum and
exponent of §0/§3 (certified rational intervals; the single-window values of
§3 are recomputed exactly by the audit, R-O7WD-4). Verified finite: the
exhaustive `L = 4..7` checks and the middle-window mean equality for
`L = 3..15` (R-O7WD-2). Open: as in Result.

**Assumptions.** The #506 benchmark and scope lock; exactly
`epsilon = 1/20`; the two-run pair at `B = B_L`; `n = n_L`; `C_0 = 1` for
every finite computation; the audited imports at their stated scopes;
`L = 465` and `L = 20000` are two tested lengths, not a uniform range.

**Evidence.** Sections 2--3; [verify_506_x10_o7_windows.py](verify_506_x10_o7_windows.py),
`OK (101 exact checks)`, block counts `A=23 B=14 C=12 D=11 E=17 F=14 G=10`,
peak RSS about 205 MB (R-O7WD-7), no shared code; the independent audit
verifier [verify_506_x10_o7_windows_audit.py](verify_506_x10_o7_windows_audit.py),
`OK (301 exact checks)`.

**Failed approaches.** Section 4.

**Recommended next packet.** The `ell*` orthant is not refuted (R-O7WD-1), so
the remaining joint-lower-orthant route is the open statement itself
`Pr_S[A >= ell*] >= 1/8`, or a different threshold vector (for example the
`v_S(1/8)` threshold, whose joint `g`-mass is the open subtlety), or the box
statement `(6.1)` directly by constructing an explicit box at a length where
none is known (`L = 20000` is the first open pin). The exact engine here
computes `E_x[m]` and `Var_x(m)` exactly; it is the natural starting point for
a uniform-in-`L` treatment, but the average of the minima does not control
`M = min_j A(w_j)`, so a joint treatment over the coordinates (or a different
statistic) is needed. The two-coordinate `(A^L, B)` bound and a middle-window
bound should be combined only after a joint comparison over all window types
is available.

**Branch and commit.** `research/506-s50-o7windows-20261222`, based on
`origin/optimal-noisy` (`9a0912b0`); commits recorded in the branch history.
Not merged into `optimal-noisy` or `main` by this packet.
