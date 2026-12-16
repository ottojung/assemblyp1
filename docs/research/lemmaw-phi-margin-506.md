# The `phi`-margin at the Bernstein scale: exact two-run margins, a
# universal exponential bound, and failure of single-coordinate
# threading at `B ~ L` (#506, milestone 2, leaf O7)

Status: **research note; independently audited 2026-12-16, PASS with
repairs R-P1--R-P13 in
[lemmaw-phi-margin-506-review.md](lemmaw-phi-margin-506-review.md).**
Session 50, 2026-12-16, branch
`research/506-s50-o7phi-20261216`, based on `origin/optimal-noisy` at
`3a4db6e0`. It attacks the open `phi`-margin question left by
[lemmaw-chern-506.md](lemmaw-chern-506.md) Section 6 item 1 and the O7
entry of [m2-gap-map-506.md](m2-gap-map-506.md), building on the audited
chern note (PASS with repairs R-CH-1--R-CH-9 in
[lemmaw-chern-506-review.md](lemmaw-chern-506-review.md)) and on Theorem
MU / Theorem 2.5 of [lemmaw-mu-506.md](lemmaw-mu-506.md) (audited PASS
with repairs R-MU-1--R-MU-9). It does **not** prove Lemma W in general,
does not close O7 (O7 stays **OPEN**, E27 keeps its label), proves no
general lower bound, and claims no milestone completion. Exactly
`epsilon = 1/20`; no Lean.

Controlling scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; the estimator gets neither `h` nor
`B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`).

Companion finite verifier:
[`verify_506_lemmaw_phi_margin.py`](verify_506_lemmaw_phi_margin.py)
(standard library only; integers and `Fraction`s only; no randomness; no
floating point in any decision; 789 exact checks).

Labels: **proved here**, **imported audited** (named note with
independent PASS audit, at that scope), **verified finite** (exact
bounded computation; listed instances only), **evidence**, conjectures
labelled **open**.

## 0. Result

Fix `L >= 2`, `eps = 1/20`, `K_L = floor(L/25)`,
`eta_L = (59/56)^L 59^{-(K_L+1)}` (the far-per-read envelope of
[lemmaw-chern-506.md](lemmaw-chern-506.md)), class DF0 with `u = 3`,
`B_L = 2L+12` and `n_L = ceil(4 C0 B_L^4 (B_L+3))` as in
[lemmaw-near-506.md](lemmaw-near-506.md) Section 1.2, and the Bernstein
quantiles of the audited chern note (repair R-CH-1: centred range
`(60/59) eta_L`),

```
s_H(n)   = 3 eta_L sqrt(ln 64 / n)          (tail <= 1/32 per coordinate)
s_B(n,T) = 3 eta_L sqrt(ln(64|T|) / n)      (tail <= 1/(32|T|) under
                                            49n >= 24 + 4 bitlen(|T|)).
```

For a truth `x` and width-`L` window `w` write
`phi_x(w) = E_x[T_w(Y) 1[k(Y,w) > L/25]]` (the unnormalised far mean of
the chern note) and `Delta(w) = phi_g(w) - phi_S(w)`. By Theorem 2.5 of
[lemmaw-mu-506.md](lemmaw-mu-506.md) (audited),

```
phi_x(w) = sum_v p_x(v) Phi_d,   d = d_H(v,w),
Phi_d    = (59/56)^L sum_{k>K_L} P_d(k) (-1/59)^k,
a_d      = Phi_d / eta_L = 59^{K_L+1} sum_{k>K_L} P_d(k) (-1/59)^k,
```

where `P_d` is the law of `Bin(L-d,1/20) + Bin(d,59/60)`. The
single-coordinate threaded-gap separation criterion of the chern note
(Section 6 item 1, sufficient form; Lemma 4.1(iv) there) is: with
`ell_w = phi_g(w) - s_B(n,|T|)` (computable from the candidate `g`
alone, hence admissible in DF0), completeness at the tested coordinates
is certified by the union bound and rejection under `S` at a tested
`w in T(g) subset supp(p_g)` is certified provided

```
Delta(w) >= s_H(n) + s_B(n,|T|).          (THREAD)
```

**Theorem T1 (two-run exact margins; proved here, verified finite
`L = 2..24`).** *For `S_L = A^{L+5}C`, `g_L = A^{L+12} C A^{L-2} C` and
`u_L = 1/(2L+12)`, the width-`L` spectrum difference is supported on
four words with coefficients*

```
p_{g_L}(A^L) - p_{S_L}(A^L)             = +u_L,
p_{g_L}(C A^{L-2} C) - p_{S_L}(...)     = +u_L,
p_{g_L}(C A^{L-1}) - p_{S_L}(...)       = -u_L,
p_{g_L}(A^{L-1} C) - p_{S_L}(...)       = -u_L,
```

*and zero elsewhere. Hence, with `V = Phi_0 + Phi_2 - 2 Phi_1` and
`W = Phi_1 + Phi_3 - 2 Phi_2`, for every tested `w in supp(p_{g_L})`*

```
Delta(w) in { u_L V, -u_L V, u_L W }     (W only at 0<a<L-1 single-C windows),
max_{tested} Delta = u_L max(V,-V,W),  min_{tested} Delta = u_L min(V,-V,W).
```

*For `L <= 24` (`K_L = 0`): `Phi_0 = 1 - beta`, `Phi_d = -beta 57^{-d}`
(`d >= 1`) with `beta = (1121/1120)^L`, `V = V0 := 1 - beta (56/57)^2`,
`W = -V1 := -beta (1/57)(56/57)^2`, `max_{all w} Delta = u_L max(V0,V1)`,
`min_{all w} Delta = -u_L max(V0,V1)` (closed forms; exact values in
Section 5). The family is in class for `L >= 10` (imported (J6); repair
R-P1); smaller `L` are margin arithmetic only.*

**Theorem T2 (universal exponential bound; proved here).** *For every
`L >= 5000` and every `0 <= d <= L`, `|a_d| <= 100 e^{-L/4000}`.
Consequently, for every pair of circular words `(S,g)`, every `w`,*

```
|phi_g(w) - phi_S(w)| <= 200 eta_L e^{-L/4000}.     (UB)
```

**Theorem T3 (two-run threading fails at Bernstein scale in the
Section 1.2 regime; proved here modulo audited chern/near imports).**
*Fix `C0 > 0`. For every `L` in the obstruction regime of
[lemmaw-near-506.md](lemmaw-near-506.md) Section 1.2 (in particular
`L >= 10` and (T-D), which hold for
`L >= L_D(C0) := 163872 * 5040 * 1250^7 * max(C0,1)`; the header
`G m'^4 * 3 <= n_L L` holds for
`L >= max(L_D(C0), 27387/sqrt(C0))` and is **not** implied by
`L >= L_D(C0)` for `0 < C0 < 2.42*10^{-54}` (repair R-P13)), every
tested coordinate of the two-run pair satisfies*

```
Delta(w) < s_H(n_L) <= s_H(n_L) + s_B(n_L,|T|),
```

*so (THREAD) fails at every tested `w`, and a fortiori every sufficient
single-coordinate Bernstein form requiring `Delta(w) >= s_H(n_L)` fails:
no DF0 check at `n_L` separates `S_L` from `g_L` by the (THREAD) form of
the single-coordinate Bernstein criterion. By (UB)
the same holds for every in-class pair at `B_L`: the (THREAD) sufficient
form of the threaded-gap route at Bernstein scale fails at `B ~ L` (in
the precise single-coordinate sense above; an `ell_w` optimised between
the two one-sided Bernstein tails, which can need less than `s_H`
(repair R-P6), multi-coordinate amplification and anti-concentration
remain open, chern Section 6 items 1--2, unchanged).*

**Finite margins (verified finite).** At `L = 2..24` the exact two-run
tested maxima `Delta/eta_L` decrease from `0.109812` (`L=2`) to
`0.003902` (`L=24`) (Section 5 table) and exceed `(s_H+s_B)/eta_L` at
`n_L(C0)` for `C0 in {1, 10^6, 8*10^13}`; the order-2-equal pair
`AACACC`/`AACCAC` at `L = 4,5` has tested maxima `0.252402 eta_L` and
`0.104212 eta_L`, likewise exceeding the threshold at those `n_L`.
These finite instances are **outside** the Section 1.2 regime ((T-D)
fails at small `L`), so no Lemma W conclusion is drawn from them; they
show the margin criterion is met arithmetically at small `L` and fails
in the regime where the chern analysis applies.

**Blind prime-`h` pairs (open at their own `B`).** Theorem Blind pairs
(imported audited, [lemmaw-select-506.md](lemmaw-select-506.md)) have
`h > 2^{L-2} > B_L` for `L >= 8`, so they are not instances at `B ~ L`
and (UB) already covers every pair there. At their own `B = h` the
far-average regime is vacuous (`n e^{-L/1250} >> 1` already at the
imported `N*` lower bound, Section 5), and (UB) does not decide
(THREAD) there (`200 e^{-L/4000}` exceeds the threshold lower bound by
a factor growing like `h^{5/2}`); no lower bound on `Delta` for the
existential Blind pairs is proved here. This sub-question stays
**open**; it cannot rescue the DF0 route at `B ~ L`, where T3 applies.

Lemma W in general and O7 remain **OPEN**; E27 keeps its label; no other
leaf is upgraded.

## 1. Setting, definitions, imports

Benchmark, read law, `C_506`, `N*`, `U`, Definition P/V and Lemma W are
as in [b-gt-l-width9-506.md](b-gt-l-width9-506.md) Sections 0--1 and
[composition3-promise-506.md](composition3-promise-506.md) Sections
1--3 (imported at their audited scopes). Class DF0 is class DF of
[lemmaw-near-506.md](lemmaw-near-506.md) Section 1.1 (candidate-only
`T(g) subset supp(p_g)`, read-independent thresholds, header
`L <= |g| <= U`); the witness candidates have `m' = |g| <= 2L+12`
(repair R-CH-7 of the chern audit).

Imported audited inputs, at their stated scopes:

- (JC) Theorems CHERN-1--CHERN-3 and Lemma 4.1 of
  [lemmaw-chern-506.md](lemmaw-chern-506.md) as repaired by
  R-CH-1--R-CH-9 (audited PASS): the Bernstein far-average bound with
  centred range `(60/59) eta_L`, the quantiles `s_H, s_B` above, the
  `Z_w` decomposition, the in-window trichotomy, and the threading
  criterion (iv) / Section 6 item 1.
- (JMU) Theorem 2.5 (far-mean decomposition), Lemma 2.1
  (`T_w(Y) = (59/56)^L (-1/59)^k`), Lemma 2.3 (mismatch law) and
  Theorem MU (`|phi_x(w)| <= e^{-gamma L}`) of
  [lemmaw-mu-506.md](lemmaw-mu-506.md) (audited PASS with repairs).
  The `Phi_d` notation above is Theorem 2.5 regrouped by Hamming
  distance `d(v,w)`, on which `P_d` depends only. The sharper pointwise
  bound `|F| <= eta_L` (Lemma 2.1 of (JC), same proof as MU) gives
  `|a_d| <= 1` directly (repair R-P2: the `e^{-gamma L}` form together
  with `eta_L >= e^{-gamma L}/59` gives only `|a_d| <= 59`).
- (JNEAR) Section 1.2 of [lemmaw-near-506.md](lemmaw-near-506.md)
  (audited PASS with repairs R-NEAR-1--R-NEAR-5): `B_L = 2L+12`,
  `n_L = ceil(4 C0 B_L^4 (B_L+3)) >= C0 N*(B_L,L,1/8)`,
  `n_L <= 5121 max(C0,1) L^5` for `L >= 10`, conditions (T-N), (T-D)
  with sufficient threshold `L >= 163872 * 5040 * 1250^7 * max(C0,1)`
  for (T-D), and the header condition.
- (J5) Lemma Upoly of [psound-wide-506.md](psound-wide-506.md)
  Section 4.1 (audited): `N*(B,L,2^{-u}) <= 4 B^4 (B+u)`.
- (J3) `N*(B,L,2^{-u}) >= c_B B^4 u / L` for `B > L`, `u >= 3`, with
  `c_B > 1/60000` ([bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md)
  Section 7; audited context as in [lemmaw-near-506.md](lemmaw-near-506.md)
  (J3)). Used only for the Blind own-`B` near-event arithmetic.
- (J6) Two-run family membership (audited): for `L >= 10`, `S_L` and
  `g_L` are primitive, in `C_506(L)`, `g_L` not a rotation of `S_L`.
- (JBLIND) Theorem Blind of [lemmaw-select-506.md](lemmaw-select-506.md)
  (audited PASS with repairs R1--R4): for `L >= 32` prime
  `2^{L-2} < h < 2^{L-1}` and in-class same-length pairs in distinct
  rotation classes with identical order-`<=4` profiles exist.
- (JO2) The order-2 equality of `AACACC`/`AACCAC` at `L = 4,5` and
  class membership (imported audited via [lemmaw-mu-506.md](lemmaw-mu-506.md)
  (J14) and its verifier block [D] fibre census).

Everything else is proved here or is finite (verifier). Bernstein's
inequality in the explicit form of (JC) is an imported standard tool,
as in the chern note.

## 2. The `Phi_d` table

**Lemma 2.1 (closed forms; proved here).** *For `0 <= d <= L`, with
`K_L = floor(L/25)`:*

```
Phi_d = (59/56)^L sum_{k>K_L} P_d(k) (-1/59)^k,
sum_{k>=0} P_d(k) z^k = prod_i ((1-r_i) + r_i z),
r_i = 1/20 (L-d positions), 59/60 (d positions).
```

*For `L <= 24` (`K_L = 0`), with `beta_L = (1121/1120)^L`:*

```
Phi_0 = 1 - beta_L,   Phi_d = -beta_L 57^{-d} (d >= 1).
```

*Moreover (all `L`)*

```
sum_{d=0}^L (-1)^d C(L,d) Phi_d
  = (59/60)^L sum_{k>K_L} C(L,k) 59^{-k}.        (ID)
```

*Proof.* The first display is Theorem 2.5 of (JMU) regrouped by
`d = d_H(v,w)` (Lemma 2.3 there). For `K_L = 0`: the full alternating
sum at `z = -1/59` equals `(56/59)^L` if `d = 0` and `0` if `d >= 1`
(Lemma 2.4 of (JMU)), so for `d >= 1` the tail `k > 0` equals
`-P_d(0) = -(19/20)^{L-d} (1/60)^d`, and
`Phi_d = -(59/56)^L (19/20)^{L-d} (1/60)^d = -beta_L 57^{-d}` since
`(59/56)(19/20) = 1121/1120` and `(1/60)/(19/20) = 1/57`; for `d = 0`,
`Phi_0 = (59/56)^L ((56/59)^L - (19/20)^L) = 1 - beta_L`. For (ID):
`sum_d C(L,d)(-1)^d [z^k] = [z^k] ((19+z)/20 - (1+59z)/60)^L`
`= [z^k] ((14/15)(1-z))^L = (14/15)^L (-1)^k C(L,k)`; summing against
`(59/56)^L (-1/59)^k 1[k>K_L]` gives
`((59/56)(14/15))^L sum_{k>K_L} C(L,k) 59^{-k} = (59/60)^L sum ...`. []
(Verified finite: direct enumeration over all reads at `L = 4,5,6`,
(ID) and the `K_L=0` forms at `L = 2..24`; verifier block [A].)

## 3. Two-run exact margins (Theorem T1)

**Lemma 3.1 (spectrum difference; proved here).** *For `L >= 2` the
width-`L` counts are: `S_L = A^{L+5} C` (`h = L+6`) has `D(A^L) = 6`
and `D(A^a C A^{L-1-a}) = 1` for `0 <= a <= L-1`, nothing else;
`g_L = A^{L+12} C A^{L-2} C` (`h = 2L+12`) has `D(A^L) = 13`,
`D(C A^{L-2} C) = 1`, `D(C A^{L-1}) = 1`, `D(A^{L-1} C) = 1`,
`D(A^a C A^{L-1-a}) = 2` for `1 <= a <= L-2`, nothing else. Hence the
normalised difference `p_{g_L} - p_{S_L}` is `+u_L` on `A^L` and on
`C A^{L-2} C`, `-u_L` on `C A^{L-1}` and on `A^{L-1} C`, and `0`
elsewhere, with `u_L = 1/(2L+12)`.*

*Proof.* Count cyclic length-`L` windows directly. In `S_L` the
`A`-run has length `L+5`: `A^L` occurs at the `6` starts inside the
run not reaching `C`; each single-`C` pattern occurs once (the `C`
is at each offset exactly once). In `g_L`: the first `A`-run
(length `L+12`) contributes `13` starts with window `A^L`; the second
run (length `L-2 < L`) contributes none. Windows containing the
first `C` but not the second give `C` at offsets `1..L-1` (offset
`0` window is `C A^{L-2} C`, containing both `C`s, since the two
`C`s are cyclically `L-1` apart); windows containing the second
`C` but not the first give offsets `0..L-2`. Summing: offset `0`
(`C A^{L-1}`) once, offset `L-1` (`A^{L-1} C`) once, middle offsets
twice, the double-`C` window once; total
`13 + 1 + 1 + 1 + 2(L-2) = 2L+12`. Normalising:
`13/(2L+12) - 6/(L+6) = 1/(2L+12)`,
`2/(2L+12) - 1/(L+6) = 0`,
`1/(2L+12) - 1/(L+6) = -1/(2L+12)`. For `L = 2,3` the same count
holds by inspection (patterns listed coincide; middle range
`1 <= a <= L-2` empty or a singleton). []
(Verified finite by brute spectrum counts, `L = 2..24`; block [B].)

**Lemma 3.2 (tested margins; proved here).** *For
`w in supp(p_{g_L})`, `Delta(w) = u_L [Phi_{d(w,A^L)} +
Phi_{d(w,CA^{L-2}C)} - Phi_{d(w,CA^{L-1})} - Phi_{d(w,A^{L-1}C)}]`.
The four patterns differ only in positions `0` and `L-1`. Evaluating
the distance quadruples:*

- *`w = A^L` and `w = C A^{L-2} C`: distances `(0,2,1,1)` and
  `(2,0,1,1)`, giving `Delta = u_L V`;*
- *`w = C A^{L-1}` and `w = A^{L-1} C`: distances `(1,1,0,2)` and
  `(1,1,2,0)`, giving `Delta = -u_L V`;*
- *`w = A^a C A^{L-1-a}`, `0 < a < L-1` (requires `L >= 3`):
  distances `(1,3,2,2)`, giving `Delta = u_L W`.*

*Hence Theorem T1's tested formulas. For arbitrary `w` (all `4^L`
windows), writing `D = d(w,A^L)`, `alpha = 1[w_0=A] - 1[w_0=C]`,
`gamma = 1[w_{L-1}=A] - 1[w_{L-1}=C]`, the four distances are
`D, D+alpha+gamma, D+alpha, D+gamma`, so*

```
Delta(w) = u_L [Phi_D + Phi_{D+alpha+gamma} - Phi_{D+alpha} - Phi_{D+gamma}].
```

*For `L <= 24` maximising over the attainable triples `(D,alpha,gamma)`
(`D >= [alpha<1] + [gamma<1]`, `D <= L`; `D` exactly that minimum if
`L = 2`) gives `max Delta = u_L max(V0,V1)`,
`min Delta = -u_L max(V0,V1)` with `V0, V1` as in Section 0: the
candidate values are second differences of the geometric `Phi_d`
(`d >= 1`), namely `V0` at `(D,alpha,gamma) = (0,1,1)` and
`(2,-1,-1)`, `-V1` at `(1,1,1)`, `+V1` at `(2,1,-1)` and `(2,-1,1)`,
`-V0` at `(1,-1,1)` and `(1,1,-1)`, and all remaining triples give
values `<= max(V0,V1)` in absolute value with the stated signs by
direct geometric algebra (`Phi_d = -beta 57^{-d}` for `d >= 1`, every
second difference with all indices `>= 1` equals
`-beta 57^{-D'} (1-57^{-alpha})(1-57^{-gamma})`-type products of
absolute value `<= beta 57^{-1} (56/57)^2 = V1` or
`<= beta 57^{-2} (56/57)^2 < V1`, and triples touching `Phi_0` are
exactly those listed).*

*Proof.* Lemma 3.1 gives the four-term expression. The distance
quadruples are read off position by position (middle positions of
the four patterns are all `A`). The all-`w` parametrisation: at
position `0` the contribution difference between `C A^{L-1}` resp.
`C A^{L-2} C` and `A^L` is `alpha`; similarly `gamma` at `L-1`;
all other positions contribute equally. The `L <= 24` maximisation
is finite algebra over the listed triples. []
(Verified finite: brute over `supp(p_{g_L})` at `L = 2..24` and at
`L in {25,26,30,40,50,60}` (general `Phi_d`); `(D,alpha,gamma)`
enumeration at `L = 2..24`; word-type brute force over
`{A,C,other}^L` at `L = 2..9` (Delta depends on `w` only through its
type pattern, since the four patterns use only `A,C`); blocks
[B]--[C].)

*Remark (minimum).* In particular the exact minimum over tested
windows is `u_L min(V,-V,W)` and over all windows (`L <= 24`) is
`-u_L max(V0,V1)`, attained at the triples listed. For `L >= 21`
(`beta_L > 57^3/(56^2*58)`, i.e. `V1 > V0`) the all-window maximum
`u_L V1` is attained off `supp(p_{g_L})` (e.g. `w_0 = A`,
`w_{L-1} = C`, one further non-`A` in the middle), while the tested
maximum remains `u_L V0` (`V0 > 0` for `L <= 24 < 39.7`-equivalent
`beta_L (56/57)^2 < 1`; the crossover inequality is exact-rational
at `L = 20,21` in block [B] via the `V0`/`V1` comparison).

## 4. Universal exponential bound (Theorem T2)

**Lemma 4.1 (Poisson-binomial ratio; proved here).** *Let
`S_d = Bin(L-d,1/20) + Bin(d,59/60)` with pmf `P_d`, and
`Q_i(k) = Pr[S_d - X_i = k]`. Then `(L-k) P_d(k) = sum_i (1-r_i) Q_i(k)`
and `(k+1) P_d(k+1) = sum_i r_i Q_i(k)`, whence*

```
P_d(k+1)/P_d(k) <= ((L-k)/19 + 59 d)/(k+1)   (whenever P_d(k) > 0).
```

*Proof.* `(L-k)P_d(k) = sum_i Pr[X_i = 0, S_d = k]
= sum_i (1-r_i) Q_i(k)` and `(k+1)P_d(k+1) = sum_i Pr[X_i=1, S_d=k+1]
= sum_i r_i Q_i(k)` by counting (each outcome with `S_d = k`
contributes `L-k` zero coordinates, each with `S_d = k+1`
contributes `k+1` one-coordinates). For match positions
(`r_i = 1/20`) `r_i = (1-r_i)/19`; for mismatch positions
(`r_i = 59/60`) `r_i = 59(1-r_i)`. Hence
`(k+1)P_d(k+1) <= (1/19)(L-k)P_d(k) + 59 * sum_{i mism} (1-r_i)Q_i(k)`
and `sum_{i mism} (1-r_i)Q_i(k) = E[#{i mism : X_i=0} 1{S_d=k}]
<= d P_d(k)`. []*

**Lemma 4.2 (Chernoff left tail; proved here).** *For all `d` and
`L >= 2`, `P_d(K_L+1) <= exp(-L/3000 + 1/5)`.*

*Proof.* `P_d(K_L+1) <= Pr[S_d <= K_L+1]`
`<= e^{(K_L+1)/5} E[e^{-S_d/5}]` (Markov on `e^{-S_d/5}`).
`E[e^{-S_d/5}] = prod_i (1 - r_i + r_i e^{-1/5})`
`<= (19/20 + (1/20) e^{-1/5})^L <= (119/120)^L`, since each factor
decreases in `r_i` and `r_i >= 1/20`, using `e^{-1/5} <= 5/6`
(i.e. `e >= (6/5)^5 = 7776/3125`, implied by `e >= 65/24`:
`65*3125 = 203125 >= 186624 = 24*7776`). Also
`ln(120/119) >= 1/120` (equivalent to `(120/119)^{120} >= e`, exact
integer check in block [E] against `e <= 1631/600`). With
`K_L + 1 <= L/25 + 1` the exponent is
`<= (L/25+1)/5 - L/120 = -L/3000 + 1/5`. []*

**Lemma 4.3 (Theorem T2; proved here).** *For `L >= 5000`,
`max_d |a_d| <= 100 e^{-L/4000}`.*

*Proof.* Write `t_k = P_d(k) 59^{-k}`, so
`|a_d| <= 59^{K_L+1} sum_{k>K_L} t_k`.

*Case `d <= L/28`.* By Lemma 4.1, for `k >= K_L+1`,
`t_{k+1}/t_k <= ((L-k)/19 + 59d)/(59(k+1))`
`<= (L-k)/(1121(k+1)) + d/(k+1) <= 25/1121 + 25/28 <= 23/25`
(using `(L-k)/(k+1) <= L/(K_L+1) <= 25` since `K_L+1 > L/25`, and
`d/(k+1) <= (L/28)/(L/25) = 25/28`; `25/1121 + 25/28 = 28725/31388
<= 23/25` since `28725*25 = 718125 <= 721924 = 23*31388`). Hence
`sum_{k>K_L} t_k <= t_{K_L+1}/(1-23/25) = (25/2) t_{K_L+1}` and
`|a_d| <= (25/2) P_d(K_L+1) <= (25/2) e^{1/5} e^{-L/3000}
<= 100 e^{-L/4000}` by Lemma 4.2 and `e^{1/5} <= 8` (i.e.
`e <= 8^5`, from `e <= 1631/600`).

*Case `d > L/28`.* Dropping the tail restriction and the signs,
`sum_{k>K_L} t_k <= E[59^{-S_d}]`
`= (19/20 + 1/(20*59))^{L-d} (1/60 + 1/60)^d`
`= (1122/1180)^{L-d} (1/30)^d`. With the elementary bounds
`ln 59 <= 409/100`, `ln(1180/1122) >= 63/1250`, `ln 30 >= 17/5`
(exact integer forms in block [E]: `(2718/1000)^{409} >= 59^{100}`
using `e >= E20 >= 2718/1000`; `(1631/600)^{17} <= 30^5` using
`e <= 1631/600`; `(590/561)^{1250} >= (1631/600)^{63}`),

```
ln |a_d| <= (L/25+1)(409/100) - (L-d)(63/1250) - d(17/5),
```

decreasing in `d` (coefficient `63/1250 - 17/5 < 0`), hence at most
its value at `d = L/28`:
`L * (409/2500 - (27/28)(63/1250) - (17/5)/28) + 409/100`
`= -9L/1400 + 409/100 <= ln 100 - L/4000` for `L >= 5000`
(equivalent to `409/100 - ln 100 <= 173L/28000`, whose left side is
`< 409/100 < 30 <= 173*5000/28000`). []*

*Corollary.* `|Delta(w)| <= eta_L * (sum_v |p_g(v)-p_S(v)|) *
max_d |a_d| <= 200 eta_L e^{-L/4000}` for `L >= 5000`, every pair
`(S,g)` and every `w`, since `sum_v |p_g(v)-p_S(v)| <= 2`. []

Numerical lemmas behind the constants (`e <= 1631/600` from
`sum_{j<=4} 1/j! = 65/24` plus geometric tail
`sum_{j>=5} 1/j! <= (1/120)(6/5) = 1/100`; `ln 2 <= 7/10` from
`(65/24)^7 >= 2^{10}`; `ln 2 >= 69/100` from `(1631/600)^{69} <=
2^{100}`; `ln 64 in [33/8, 42/10]`; `ln 10 <= 231/100` from
`(2718/1000)^{231} >= 10^{100}`) are exact integer checks in
verifier block [E].

## 5. Threshold comparison (Theorem T3, finite instances, Blind)

**Proof of Theorem T3.** In the Section 1.2 regime (JNEAR),
`|T(g_L)| <= L+2` and `n_L <= 5121 M L^5` (`M = max(C0,1)`), so by
(JC) `s_H(n_L) >= 3 eta_L sqrt((33/8)/(5121 M L^5))`. By the
Corollary to Lemma 4.3 (which needs `L >= 5000`), every tested
`Delta(w) <= 200 eta_L e^{-L/4000}`. The inequality
`200 e^{-L/4000} < 3 sqrt((33/8)/(5121 M L^5))` is implied (both
sides positive; square) by `e^{L/2000} > C_* M L^5` with
`C_* = 182080000/33 = 40000 * 5121 * 8/297 <= 10^7` (repair R-P3: the
displayed `40000 * 5121 * 8/33` is `9 C_* > 10^7`). It suffices that
`L/2000 >= (1617/100) + ln M + 5 ln L` (using `ln C_* <= 7 ln 10
<= 1617/100`). For `L >= L0(C0) := 10^6 (1 + ln M)`:
`L/2000 >= 500 (1 + ln M)`, while at `L = L0`
`ln L0 <= ln 10^6 + ln(1 + ln M) <= 1386/100 + ln M` (using
`ln(1+x) <= x`; `L/2000 - 5 ln L` is increasing for `L >= 10000`
(repair R-P4), so the bound at `L0` covers every `L >= L0`), so the
right side is at most
`1617/100 + ln M + 5(1386/100 + ln M) = 8547/100 + 6 ln M
<= 500 + 500 ln M`. Finally `L_D(C0) >= L0(C0)` for every `C0 > 0`:
`L_D >= (10^5)(5*10^3)(10^3)^7 M >= 10^6 M >= 10^6 (1 + ln M) = L0`
(using `163872 >= 10^5`, `5040 >= 5*10^3`, `1250^7 >= 10^21`, and
`ln M <= M - 1`). Hence every `L` in the regime satisfies the
displayed inequality, and (THREAD) fails at every tested `w`. With
the DF0 choice `ell_w = phi_g(w) - s_B(n_L,|T|)` (admissible: a
function of `(g,w,n_L,u,L)`), completeness at a single tested
coordinate is certified by (JC) (union bound as in Lemma 4.1, `29/32`
at `w`; joint completeness over `|T|` coordinates is `27/32` in
general, repair R-P7), but the rejection side needs
`Delta(w) >= s_H + s_B`, which fails. The symmetric choice is not
certified at the `s_H` level either: completeness at one coordinate
needs `ell_w <= phi_g(w) - s_H` and rejection of `S` needs
`ell_w >= phi_S(w) + s_H`, so `Delta(w) >= 2 s_H` suffices and
`(THREAD)` is the choice `ell_w = phi_g - s_B`, weaker since
`s_B >= s_H`; `Delta < s_H` rules out both (repair R-P6). An `ell_w`
optimised between the two one-sided tails needs only
`x(t) >= ln 16` on each side, `x(t) = n t^2/(2 eta_L^2 + (40/59) eta_L t)`,
i.e. `t ~ 0.385 s_H` and `Delta >~ 0.77 s_H` at large `n`; that
weaker form is not decided by `(UB)` as stated (T3 puts the
universal bound below `s_H` at the claimed `L`, but no explicit
comparison against the optimised threshold is made here). []*

*Scope of the failure (precise).* This rules out the
single-coordinate threaded-gap sufficient forms requiring
`Delta >= s_H` (in particular `(THREAD)`) certified by the
Bernstein bounds (JC) at `n_L` in the Section 1.2 regime, for the
two-run pair and (by universality) for every in-class pair at
`B_L`. It does **not** prove that every DF0 check fails there:
Lemma 4.1(iv) of (JC) only forces a threaded interval
`phi_S - s_B < ell_w < phi_g + s_H` (which is nonempty whenever
`Delta > -(s_H+s_B)`, compatible with (UB)), and multi-coordinate
amplification or exact-quantile (anti-concentration) arguments are
outside (JC) (its Section 6 items 2--3, unchanged). The sufficient
form the chern note states in item 1 fails: no tested coordinate has
`Delta >= s_H + s_B` in the regime, for any pair.

**Finite instances (verified finite; block [F]).** Exact two-run
tested maxima `Delta_max/eta_L` (all-window maxima in parentheses;
`*` = all-window maximum exceeds tested maximum):

| L | tested | all-w | (s_H+s_B)/eta_L upper at C0=1 (n_L) |
|---|--------|-------|--------------------------------------|
| 2 | 0.109812 | 0.109812 | 0.00613 |
| 4 | 0.075007 | 0.075007 | 0.00357 |
| 6 | 0.053200 | 0.053200 | 0.00235 |
| 8 | 0.038674 | 0.038674 | 0.00161 |
| 10 | 0.028586 | 0.028586 | 0.00116 |
| 12 | 0.021367 | 0.021367 | 0.00087 |
| 14 | 0.016086 | 0.016086 | 0.00069 |
| 16 | 0.012159 | 0.012159 | 0.00055 |
| 18 | 0.009200 | 0.009200 | 0.00044 |
| 20 | 0.006951 | 0.006951 | 0.00036 |
| 21 | 0.006033 | 0.006301* | 0.00033 |
| 22 | 0.005228 | 0.005772* | 0.00030 |
| 23 | 0.004522 | 0.005294* | 0.00028 |
| 24 | 0.003902 | 0.004862* | 0.00025 |

(Values rounded for display; exact `Fraction`s in the verifier.
The threshold column is the rational upper bound `s_up` of block
[F] at `T = L+2`; the margin exceeds it by a factor `>= 15` at
`L = 24`, `C0 = 1`, and by larger factors at `C0 = 10^6, 8*10^13`,
where `n_L` is larger. Tested minima are `-u_L max(V0,V1)` for
`L <= 24` by Lemma 3.2.) These instances satisfy (THREAD)
arithmetically at `n_L(C0)` but violate the regime hypotheses
((T-D) needs `L >= ~10^30 max(C0,1)`), so they imply no DF0
separation: at `L <= 24`, `Pr[union_w Z_w^c]` is not `<= 1/8` and
(JC) Lemma 4.1 does not apply.

**Order-2-equal pair (verified finite; block [D]).** For
`S = AACACC`, `g = AACCAC` (in class by (JO2)):
`phi_g(AACC) = -95882661697/127455068160000`,
`phi_S(AACC) = -2303110453187/382365204480000` at `L = 4`
(recomputed exactly; agrees with [lemmaw-mu-506.md](lemmaw-mu-506.md)
block [D]). Tested maxima: `0.252402 eta_L` at `w = AACC` (`L=4`,
also the all-window maximum); `0.104212 eta_L` at `w = AACCA`
(`L=5`; all-window maximum `0.257612 eta_L` at `w = CAGCA`, minima
negated). Both exceed `(s_H+s_B)(n_L(C0))/eta_L` upper bounds on
the `C0` grid (block [F]). Again (T-D) and the `L >= 100` regime
hypotheses of (JC) fail at `L = 4,5`, and the pair is a single
finite instance (no family at general `L` is known; order-2-equal
in-class pairs at `L >= 6` are beyond the audited instances), so
no subclass passes Lemma W by this computation. If an
order-2-equal family existed at arbitrarily large `L` in the
Section 1.2 regime, (UB) would still force its tested margins
below `s_H(n_L)` there: the obstruction is universal, not
family-specific.

**Blind pairs.** By (JBLIND), `h` prime with
`2^{L-2} < h < 2^{L-1}`, `L >= 32`; `h >= 2^{L-2}+1 > 2L+12 = B_L`
for `L >= 8` (induction: `2^{L-2} > 2L+12` at `L = 8` and doubling
beats `+2`; verifier block [G] checks `L = 8..40`). So Blind pairs
never occur at `B ~ L`. At their own `B = h`: `n >= C0 N*(h,L,1/8)
>= C0 h^4/(20000 L)` by (J3) at `u = 3`, hence
`n e^{-L/1250} >= h^4 e^{-L/1250}/(20000 L) >> 1` (exponent
`>= (4 ln 2 - 1/1250)L - 8 ln 2 - ln(20000 L) > 0` for `L >= 32`:
`4 ln 2 >= 276/100`, `ln L <= 2 sqrt(L) <= (2/sqrt(32))L`;
block [G] checks the `L = 32` instance exactly). The near event
therefore occurs with overwhelming probability and the
far-average reduction (JC) is vacuous at this `n`; moreover (UB)
gives only `Delta <= 200 eta_L e^{-L/4000}` while at every
`n >= C0 h^4/(20000 L)` (J3 at `u = 3`) the threshold is at most
`(s_H+s_B)/eta_L <= 3 (sqrt(42/10) + sqrt(42/10 + (7/10) L))
sqrt(20000 L/(C0 h^4))` by (JC) (using `|T| <= m' <= h` and
`ln h < (L-1) ln 2`), and `200 e^{-L/4000}` exceeds this
upper bound by a factor `~ h^2 e^{-L/4000} -> infinity` (block [G],
`L = 32` instance; repair R-P8: the former lower bound from the (J5)
upper bound on `n` went in the wrong direction and could not show
non-decision): (UB) does not decide (THREAD) at `B = h`. No lower
bound on `Delta` for the existential Blind pairs is proved here
(Section 8, failed approaches). Status: **open** at own `B`,
inapplicable at `B ~ L`.

## 6. What would pass Lemma W at Bernstein scale (precise subclass)

For completeness, the exact sufficient package for single-coordinate
DF0 separation at Bernstein scale (from (JC), with
`ell_w = phi_g(w) - s_B(n,|T|)` as above) is: (i) DF0 check at
`u = 3` (or the dyadic analogue) with header passing; (ii) the
Section 1.2 regime at `(n_L, B_L)`: `L >= 10`, (T-D)
`Pr[union_w Z_w^c] <= 1/8`, header `G m'^4 * 3 <= n_L L`, the
`49n >= 24 + 4 bitlen(|T|)` condition, and the `L >= 100`
upper-side estimate `U_w >= eta_L` of (JC) Section 3; (iii) a
tested `w in T(g)` with `Delta(w) >= s_H(n_L) + s_B(n_L,|T|)`.
Under (i)--(iii) the check with thresholds
`tau_w = p_g(w) - phi_g(w) + s_B` at every tested `w` rejects `S` at
the coordinate of (iii) with probability `>= 29/32` and is complete
at a single tested coordinate (`>= 29/32`) by (JC) Lemma 4.1 and
Theorems CHERN-1--2; its joint completeness over all tested `w` is
`>= 27/32` in general (repair R-P7: `1 - |T| n_L e^{-L/1250} - 1/32`
with `|T| n_L e^{-L/1250} <= 1/8`, which is `>= 7/8` only for
`|T| <= m'/2`). Theorem T3 shows (iii) holds for **no**
in-class pair at `B_L` in regime (ii), for arbitrarily large `L`
at every fixed `C0`. Hence **no subclass passes Lemma W via the
(THREAD) sufficient form of this route at `B ~ L`**; the finite
instances of Section 5 meet (iii) arithmetically but fail (ii). This
is the plain negative answer for the two-run, Blind-at-`B~L`, and
(hypothetical large-`L`) order-2 families alike.

## 7. Finite verifier

`python3 docs/research/verify_506_lemmaw_phi_margin.py` (exact
integer/`Fraction` arithmetic; no randomness; no floating point in
any decision; prints `OK (789 exact checks)`):

- [A] `Phi_d` vs direct enumeration over all reads (two-run words,
  `L = 4,5,6`); identity (ID) and `K_L=0` closed forms (`L = 2..24`).
- [B] Two-run `L = 2..24`: 4-type spectrum-difference formula by
  brute counts; tested max/min formulas by brute over
  `supp(p_{g_L})`; all-window closed forms by
  `(D,alpha,gamma)` enumeration; word-type brute force `L = 2..9`.
- [C] Tested formulas at `L in {25,26,30,40,50,60}` (general `Phi_d`).
- [D] Order-2 pair: recorded far means at `L = 4`; tested/all-window
  extrema by brute force over all `4^L` windows (`L = 4,5`).
- [E] Universal-bound constants: `(6/5)^5 <= 65/24`; `65^7 >=
  1024*24^7`; `E20` bounds `2718/1000 <= E20 <= 1631/600`;
  `(2718/1000)^{409} >= 59^{100}`; `(1631/600)^{17} <= 30^5`;
  `(590/561)^{1250} >= (1631/600)^{63}`;
  `(2718/1000)^{231} >= 10^{100}`; `(1631/600)^{69} <= 2^{100}`;
  `600*120^{120} >= 1631*119^{120}`; `56^{25} >= 16*59^{24}`;
  coefficient `409/2500 - (27/28)(63/1250) - (17/5)/28 = -9/1400`;
  ratio `25/1121 + 25/28 <= 23/25`; the `L0(C0)` chain
  `f(10^6) >= 1617/100 + ln M` with `f(L) = L/2000 - 5 ln L`
  increasing for `L >= 10^6`, and `L_D(C0) >= L0(C0)` on the grid
  `C0 in {1, 10^6, 8*10^13}` (with rational `ln` upper bounds).
- [F] Rational bounds `s_lo <= (s_H+s_B)/eta_L <= s_up` at
  `n_L(C0)` (square-root bounds by integer `isqrt` at scale
  `10^7`; `ln 64 in [33/8, 42/10]`, `ln|T| <= bitlen(|T|) ln 2`):
  two-run margins `L = 2..24` and order-2 margins meet `s_up` on
  the grid (finite instances; regime hypotheses not asserted).
- [G] Blind arithmetic: `2^{L-2} > 2L+12` (`L = 8..40`); at
  `L = 32`, `h = 2^{30}+1`, `C0 = 1`: `200(1 - 32/4000) >=`
  the threshold upper bound at `B = h` from `n >= h^4/(20000 L)`
  (J3) (non-decision), and `h^4 (1 - 32/1250)/(20000*32) > 1`
  (near event at own `B`).

The all-parameter statements are Lemmas 2.1, 3.1, 3.2, 4.1--4.3
and Theorems T1--T3 above.

## 8. Ledger

**Question.** At exactly `epsilon = 1/20`, near `B ~ L`: is the
exact margin `phi_g(w) - phi_S(w)` large enough at tested windows
for the in-class pair families (two-run, Blind prime-`h`,
order-2-equal) to make the threaded-gap test separate at the
Bernstein scale (repaired envelope `(60/59) eta_L`, quantiles
`s_H, s_B`)? Compute the margin exactly, prove a closed form or
lower bound, or exhibit a family falling below the envelope with
the threshold and shortfall stated; say which subclass then passes
Lemma W at Bernstein scale, or that the route fails.

**Result.** Decided negatively for the two-run family (and
universally at `B ~ L`) in the regime where the chern analysis
applies: exact two-run margins (Theorem T1, closed forms for
`L <= 24`, general-`L` tested formula), a universal bound
`|Delta| <= 200 eta_L e^{-L/4000}` for `L >= 5000` (Theorem T2),
hence `Delta < s_H(n_L) <= s_H + s_B` at every tested coordinate
for all `L` in the Section 1.2 regime at every fixed `C0`
(Theorem T3): (THREAD) fails by the full threshold (margin is
below `s_H` alone, hence below `s_H + s_B`; the shortfall factor
`200 e^{-L/4000} / (s_H/eta_L) -> 0` exponentially). Finite
`L <= 24` margins meet the threshold at `n_L(C0)` but are outside
the regime ((T-D) fails); order-2 finite margins likewise. Blind
pairs are inapplicable at `B ~ L` and undecided (regime vacuous)
at own `B`. No subclass passes Lemma W via the (THREAD)
sufficient form of single-coordinate Bernstein threading at
`B ~ L`; a threshold optimised between the two one-sided tails is
not decided by the stated bound (repair R-P6). Lemma W in general
and O7 remain **OPEN**; E27 keeps its label; no other leaf is
upgraded.

**Epistemic class.** Proved here modulo audited imports:
Lemma 2.1 (`K_L=0` forms and (ID)), Lemma 3.1, Lemma 3.2,
Theorem T1 (general-`L` part), Lemma 4.1, Lemma 4.2, Lemma 4.3
(Theorem T2), Theorem T3 (using (JC), (JNEAR)). Verified finite:
verifier blocks [A]--[G] (789 exact checks): direct `Phi`
cross-checks, two-run margins `L = 2..24` (+ spot `25..60`),
order-2 extrema `L = 4,5`, all log/constant inequalities, finite
threshold comparisons, Blind arithmetic instances. Imported
audited: (JC) chern Theorems/Lemma 4.1 as repaired R-CH-1--9;
(JMU) mu Theorem 2.5/Lemmas; (JNEAR) Section 1.2 setup; (J5)
Upoly; (J3) `N*` lower bound; (J6) two-run membership; (JBLIND)
Theorem Blind; (JO2) order-2 instance. Open: Blind margin at own
`B = h`; multi-coordinate/anti-concentration sharpenings (chern
Section 6 items 2--3). Evidence only (not load-bearing): the
heuristic rate `Delta/eta_L ~ u_L Pr[Bin(L-2,1/20)=K_L+1]` from
the first tail term (Section 4 case `d <= L/28` is within a
constant factor `25/2` of it; no crossover point is claimed).
Not Lean. No general word-RAM or benchmark lower bound is claimed;
the failure is exactly of the single-coordinate Bernstein
threading criterion (THREAD) in the Section 1.2 regime.

**Assumptions.** Scope lock of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
exactly `epsilon = 1/20`; DF0 as defined (read-independent
thresholds, candidate-only subsets, `u = 3`, `n = n_L` at
`B_L = 2L+12`); Bernstein quantiles `s_H, s_B` of (JC) with the
R-CH-1 constant; `C0 > 0` fixed arbitrary.

**Evidence.** Sections 2--5 proofs;
`verify_506_lemmaw_phi_margin.py` blocks [A]--[G] (789 exact
checks, about 25 s).

**Failed approaches.**
- *Direct all-window brute force by `4^L` Fraction enumeration.*
  Infeasible beyond `L ~ 10` (memory/time); replaced by the
  `(D,alpha,gamma)` parametrisation (Lemma 3.2) plus word-type
  brute force to `L = 9`.
- *Tilting-only universal bound.* Bounding
  `|a_d| <= 59^{K_L+1} E[59^{-S_d}] Pr_tilt[S_d > K_L]` fails for
  `d/L ~ 0.018`: the exponent is `+0.0265` there (the tilted tail
  `Pr_tilt` is no longer small enough), although the true `|a_d|`
  is exponentially small. The two-regime proof of Lemma 4.3
  (ratio bound for `d <= L/28`, mgf bound for `d > L/28`) replaces
  it.
- *Moment/Fourier lower bound for Blind pairs.* Equal
  order-`<=4` profiles make the shell sums `gamma_d` of
  `Delta(w0)` satisfy `sum_d gamma_d C(d,m) = 0` for `m <= 4`, but
  interpolating `a_d` by a degree-4 polynomial leaves a remainder
  `sum_{d>=5} |gamma_d| |a_d - q(d)|` that current bounds
  (`|gamma_d| <= min(B_d/h, 2)`, `|q(d)|` growing like `d^4`)
  cannot make smaller than the main term `(1/h)(a_0 - a_1)`;
  Gershgorin on the Gram matrix over `supp(p_g)` fails likewise.
  No Blind lower bound is claimed.
- *`TV`-only bound.* `|Delta| <= 2 TV(p_g,p_S) eta_L` (from
  `|a_d| <= 1`) gives only `Delta/eta_L = O(1/h)` resp. `O(1/L)`
  for the families, far above `s_H/eta_L ~ L^{-5/2}` at `B ~ L`:
  the exponential bound of Lemma 4.3 is essential.

**Recommended next packet.** (i) Multi-coordinate threading:
decide whether many tested coordinates with individually
sub-threshold margins `0 < Delta(w) << s_H` can jointly reject
`S` at `n_L` (needs anti-concentration of the far average
`A(w)`, chern Section 6 item 2; variance lower bounds for `F` on
in-class families). (ii) Cross-length `{lcm > Lambda}` residual
with `h_min` recovery, unchanged. (iii) Out-of-class candidate
gate (`Phi_L` decision in `O(mL)`), unchanged. (iv) Blind pairs
at own `B = h`: separation there is a near-event (not
far-average) phenomenon since `n e^{-L/1250} >> 1`; a correct
criterion at exponential `n` is separate from (THREAD).

**Branch and commit.** `research/506-s50-o7phi-20261216`, based on
`origin/optimal-noisy` at `3a4db6e0`; this note,
`verify_506_lemmaw_phi_margin.py`, and the O7 gap-map entry are
committed on it (signed; see branch history). Not merged into
`optimal-noisy` or `main` by this packet.

## 9. Audit repairs (2026-12-16)

Applied by the independent audit
[lemmaw-phi-margin-506-review.md](lemmaw-phi-margin-506-review.md)
(PASS with repairs R-P1--R-P13); the audit's independent verifier is
[`verify_506_lemmaw_phi_margin_audit.py`](verify_506_lemmaw_phi_margin_audit.py)
(no shared code with `verify_506_lemmaw_phi_margin.py`).

- **R-P1 (§0 T1).** (J6) asserts two-run membership for `L >= 10`; it
  does not assert non-membership below, so "only" is removed. The
  cross-reference for the exact values now points to Section 5.
- **R-P2 (§1, (JMU)).** `|a_d| <= 1` does not follow from
  `|phi_x(w)| <= e^{-gamma L}` and `eta_L >= e^{-gamma L}/59`; that
  gives only `|a_d| <= 59`. It follows from the sharper pointwise
  `|F| <= eta_L` of (JC) Lemma 2.1 (the same estimate as in the MU
  proof), and the parenthetical now says so.
- **R-P3 (§5, T3 proof).** The displayed
  `C_* = 40000 * 5121 * 8/33` equals `9 * 182080000/33 > 10^7`, so
  `ln C_* <= 7 ln 10` would not follow. Correct:
  `C_* = 182080000/33 = 40000 * 5121 * 8/297 <= 10^7`.
- **R-P4 (§5, T3 proof).** `ln L <= ln 10^6 + ln(1 + ln M)` holds at
  `L = L0`, not for every `L >= L0`. The chain is now stated at `L0`,
  with `L/2000 - 5 ln L` increasing for `L >= 10000`.
- **R-P5 (§0 T3).** Failure of `(THREAD)` does not rule out every
  single-coordinate Bernstein certificate; the sentence is narrowed
  to sufficient forms requiring `Delta >= s_H`.
- **R-P6 (§5, T3 proof).** The roles of `s_H` and `s_B` were
  interchanged. Completeness at one coordinate needs
  `ell_w <= phi_g(w) - s_H`, rejection of `S` needs
  `ell_w >= phi_S(w) + s_H`, so `Delta >= 2 s_H` suffices, and
  `(THREAD)` is the choice `ell_w = phi_g - s_B` (weaker since
  `s_B >= s_H`); `Delta < s_H` rules out both. An `ell_w` optimised
  between the two one-sided tails needs `x(t) >= ln 16` on each side
  with `x(t) = n t^2/(2 eta_L^2 + (40/59) eta_L t)`, i.e.
  `t ~ 0.385 s_H` and `Delta >~ 0.77 s_H` at large `n`; that form is
  not excluded by `Delta < s_H`, and the text now says so.
- **R-P7 (§5/§6, completeness).** Joint completeness over `|T|`
  tested coordinates is
  `1 - |T| n_L e^{-L/1250} - 1/32 >= 27/32`, not `7/8`, unless
  `|T| <= m'/2` (at a single coordinate it is `29/32`).
- **R-P8 (§5, Blind).** The non-decision comparison cited (J5), an
  *upper* bound on `n`, which gives a *lower* bound on the threshold;
  non-decision needs the reverse. Replaced by the threshold upper
  bound from the (J3) lower bound `n >= C0 h^4/(20000 L)`, with
  ratio `~ h^2 e^{-L/4000}` (not `h^{5/2}`).
- **R-P9 (§8 Result).** The route-failure sentence is narrowed to
  the (THREAD) sufficient form.
- **R-P10 (packet verifier).** Block [D]'s
  `rec = {4: dt, 5: dt}; check(rec[L] == dt)` was a tautology;
  replaced by a check at the note's named window (`AACC` at `L = 4`,
  `AACCA` at `L = 5`). The minimum check is now `dn == -da` for both
  `L` (the `L = 5` case only checked `dn < 0`). Block [G]'s Blind
  check now tests the threshold upper bound (R-P8). Block [E]'s
  `L0` check is now at the correct endpoint `f(10^6)`; the old check
  was evaluated at `L0v >= L0`, where `f` is larger, so it did not
  establish the claim. Count unchanged at 789.
- **R-P11 (status line).** "unaudited" is replaced by the audit
  reference.
- **R-P12 (§7 [E], [G]).** The verifier-block descriptions are
  updated to the repaired checks.
- **R-P13 (§0 T3).** The header condition `G m'^4 * 3 <= n_L L` is not
  implied by `L >= L_D(C0)` for very small `C0`: at `m' = B_L` it needs
  `C0 L (2L+15) >= 7.5*10^8`, which holds at `L = L_D(C0)` only for
  `C0 >= 2.42*10^{-54}`; in general it holds for
  `L >= max(L_D(C0), 27387/sqrt(C0))`. The parenthetical is narrowed.
  T3 itself only uses `L >= 5000`, `n_L <= 5121 max(C0,1) L^5` and the
  quantiles, so it is unaffected.

