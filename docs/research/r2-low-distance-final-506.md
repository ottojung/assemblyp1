# R2 low-distance band, close (LOW-D) and the fast algorithm (#506 milestone 2, L >= 400, R2, dmin below the audited tiers)

Status: **research note, partial result**, session 49, 2026-12-11,
branch `research/506-s49-r2low3-20261211`, based on `origin/optimal-noisy`
at `4bd54f36` (newest tip at start; the four Task-1 repairs are the first
commit on this branch, rebased onto that tip). No Lean formalization, no
manuscript change, no milestone completion. Milestone 2 and full `X8'`
remain open. Exactly `epsilon = 1/20` throughout; no other noise rate is
considered. Independent audit (`r2-low-distance-final-audit-506.md`,
`7b4b333`/`9052b99`): no mathematical error in the proved statements.
The sharp tail and tier B at `L >= 410`, `(LOW-D-FL)` with `c_D = 3/16`,
the partial `(LOW-D)`/`(LOW-D-C1)` results and merge safety PASS; the
repairs and `(LOW-ML'-ALG)` PASS with minor repairs (the Holder direction
here is the correct one, `BC_fine <= BC_coarse`; the heuristic
`#C >= L/30` must read `#C >= L/100`; the verifier's `m = 1` lag disjunct
is too weak). `(LOW-D)`, `(LOW-D-C1)` residuals and `(LOW-ML'-ALG)` stay
open.

Short answers, in packet order:

* **(1) Repairs applied.** The four display-level repairs of
  [r2-low-distance-next-audit-506.md](r2-low-distance-next-audit-506.md)
  Sec. 9 are applied to
  [r2-low-distance-next-506.md](r2-low-distance-next-506.md) and its
  verifier on this branch, with no new claim in that note: the two
  pruning budget constants use the sharper
  `log2 Kguard = L/25 + log2 L + log2 3` (Sec. 2); the tier-threshold
  remark is replaced by the computed thresholds (duplicate line closes
  at `L = 573`, gap endpoint at `L = 410`, exact `m q2 = 2^{-10.174}` at
  `L = 400` and above `2^{-10}` at `L = 403, 404`; also `q2` is a single
  binomial, not a two-binomial convolution) (Sec. 3.2); the Holder
  display is corrected with the direction proved (Sec. 2.3 below); the
  verifier checks `f10^20 <= 2^29` (not `2^{29/5}`), the displayed
  uniqueness constants `87`/`231`, and the sharp pre-seed endpoints, and
  the `1997`-fold repeated-`u` loop is replaced by one symbolic check
  (171 exact checks remain). One correction to the audit itself: the
  Holder inequality as displayed in audit Sec. 4
  (`BC_s(fine) >= BC_s(coarse)`) is itself reversed; the correct
  direction is `BC_s(fine) <= BC_s(coarse)`, equivalently
  `C(coarse) <= C(fine)` (the audit's conclusion). Counterexample:
  `P=(1,0)`, `Q=(0,1)`, `s=1/2`: fine Bhattacharyya coefficient `0`,
  constant coarse graining `1`. Per-group Holder gives
  `sum_{i in g} p_i^{1-s} q_i^s <= (sum_g p_i)^{1-s}(sum_g q_i)^s`,
  hence `BC_s(fine) <= BC_s(coarse)`. This is checked in the verifier
  (block F) and displayed correctly in the repaired next note.
* **(2) `(LOW-D-FL)` is proved** for the Lemma 5.5 block alternatives,
  with `c_D = 3/16`, by a lag-pair statistic (Sec. 4). The proof is
  uniform in `m` and `L >= 400` (in fact `L >= 6` for the lag argument
  with the stated conventions). **`(LOW-D)` in general and
  `(LOW-D-C1)` are not proved and not refuted**: both are proved here
  under the explicit residual hypothesis that the first distinguishing
  pattern has at most three positions (letter, lag-pair, triple-offset
  frequencies; Sec. 5), and the residual marginal-equality case is named
  exactly. No counterexample pair was found; the attempted small-`L`
  exhaustive search is recorded as a failed approach (Sec. 8), not as
  evidence. A prefactor-sharp `q2` tail is proved (Sec. 3): for
  `L >= 410`, `m q2 <= 2^{-9}` at tier-B parameters, which lowers the
  tier-B range of `B_gamma3` from `L >= 1000` to `L >= 410` (gap
  endpoint first holds at `410`) with all other constants unchanged.
* **(3) `(LOW-ML'-ALG)` is neither proved nor refuted.** No `O(nL)`
  promise-certified (Definition P/V, `C0` absolute, `B`-free cap, tie
  convention stated in Sec. 6.1) procedure achieving the `(LOW-ML')`
  guarantee on the remaining `R2_open` band is constructed here, for
  `F_L` or for the `(C1)` word. The exact obstructions for the attempted
  constructions are stated in Sec. 6 (failed constructions are not
  impossibility proofs, and no lower bound is claimed). The fastest
  superlinear promise-certified methods proved (conditional, as
  labelled) are enumeration ML at `O(4^{Bcap} n Bcap L)` on the capped
  class (conditional on `(LOW-D)`; for the `F_L` home class the
  unconditional statistical prerequisite still fails on the Lemma 5.4
  mismatch rivals, Sec. 6.3) and `(C1)` ML at the `LenCert` length at
  `O(4^h n h L)` (conditional on `(LOW-D-C1)`). Unconditionally, the
  `F_L` bounded-defect decoder P3 (`Q=4`) is an `O(nL)` decoder with no
  certificate (source fact), and no competitive decoder at any runtime
  is known for the low-separation `(C1)` family beyond length.

Sources read on `origin/optimal-noisy`:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope
lock: exactly `epsilon=1/20`, primitive circular singleton own-length
`L`-spectrum fibre truths of unknown length `h>=L>=2`, branching allowed,
`n` iid uniform-start oriented reads of common length `L`, estimator gets
neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in
`B>=L`, `0<delta<=1/8`, worst-case word-RAM `O(nL)` including
preprocessing and output);
[r2-low-distance-next-506.md](r2-low-distance-next-506.md) with
[r2-low-distance-next-audit-506.md](r2-low-distance-next-audit-506.md)
(`B_gamma2`, `B_gamma3`, `(LOW-ML')`, `(LOW-D)`, `(LOW-D-FL)`,
`(LOW-D-C1)`, Lemmas 5.4-5.5);
[r2-low-distance-506.md](r2-low-distance-506.md) with
[r2-low-distance-audit-506.md](r2-low-distance-audit-506.md);
[r2-gamma-band-506.md](r2-gamma-band-506.md) with
[r2-gamma-band-audit-506.md](r2-gamma-band-audit-506.md) (`B_gamma`,
`Clust_gamma`);
[middle-band3-clustering-chernoff-506.md](middle-band3-clustering-chernoff-506.md)
with audit (`Clust`, Lemma 5.2 Chernoff-from-mgf);
[middle-band4-c1-length-506.md](middle-band4-c1-length-506.md) with audit
(`LenCert`, `(C1)`);
[r2-residual-band-506.md](r2-residual-band-506.md) with audit (`F_L`,
`theta`-gap lemma);
[composition3-promise-506.md](composition3-promise-506.md) with audit
(Definition P/V, `X5(2)`, `X5(3)`, `X2'(c)`);
[composition-506.md](composition-506.md) (`X5`);
[r2-length-composite-506.md](r2-length-composite-506.md) with audit
(`B*`, `VERIFY_u`).
Where a note and its audit disagree, the audit's corrected statement is
used, except for the Holder display noted above, where the audit's own
parenthetical and example give the direction proved here.

Companion finite verifier:
[`verify_506_r2_low_distance_final.py`](verify_506_r2_low_distance_final.py)
(standard library only; 1206 exact integer/`Fraction` checks; final Monte
Carlo block labelled corroboration only).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Four audit repairs applied to `B_gamma2`/`B_gamma3` statements and verifier, no new claims there | **DONE** (Sec. 2) |
| 2 | Prefactor-sharp `q2` tail; tier B lowered to `L >= 410` | **PROVED here** (Theorem 3.2, Theorem 3.4) |
| 3 | `(LOW-D-FL)` for Lemma 5.5 block alternatives | **PROVED here** (Theorem 4.3, `c_D = 3/16`) |
| 4 | `(LOW-D)` general (`L >= 400`, all `S,T`) | **OPEN**; proved when first difference is at pattern size `<=3` and lengths equal (Theorem 5.2); residual case named (Sec. 5) |
| 5 | `(LOW-D-C1)` for the `(C1)` word | **OPEN** in residual case; proved modulo residual (Corollary 5.3) |
| 6 | `(LOW-ML'-ALG)`: `O(nL)` promise-certified procedure on remaining `R2_open` | **OPEN** (neither proved nor refuted); obstructions for attempted constructions in Sec. 6; fastest superlinear conditional methods with exact runtimes in Sec. 6.4 |

## 1. Setting and imports

Benchmark and scope lock as in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md):
`eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`lambda = 14/15`; `C_506 = C_506(L)` primitive circular words,
`h = |S| >= L >= 2`, singleton own-length `L`-spectrum fibre; `q_S` the
read law; `n` iid uniform-start oriented reads; the estimator gets
neither `h` nor `B`; integer exponent `u >= 3` in Definition P.

```
R2(L)          = {S in C_506 : ceil(6L/5) <= |S| < K},  K = ceil(L sqrt(V^L)), V = 3307/3136
dmin(S)        = min_{x != y} Hamming(W_x, W_y)
Kguard(L)      = L * 2^{ceil(L/25)} + L     (<= 3L * 2^{L/25} for L >= 25)
C(P,Q)         = sup_{0<s<1} (-log sum_y P(y)^{1-s} Q(y)^s)   (Chernoff information)
BC_s(P,Q)      = sum_y P(y)^{1-s} Q(y)^s
```

Definition P/V, `X5(2)` (`N*(B,L,2^-u) >= c_B B^4 u/L` for `B>L`,
`c_B = 1/52500`), `X5(3)`, `X2'(c)` are those of
[composition3-promise-506.md](composition3-promise-506.md) Sec. 3.2
(audited). The statements under attack, verbatim in substance from
[r2-low-distance-next-506.md](r2-low-distance-next-506.md) Secs. 5.1, 5.3,
5.4:

```
(LOW-D)        Exists absolute c_D > 0 such that for all L >= 400,
               all S,T in C_506 with T not a rotation of S, h = |T|:
               C(q_S,q_T) >= c_D / h^2.

(LOW-D-FL)     Exists absolute c_D > 0 such that for all L >= 400,
               all block alternatives T of Lemma 5.5 (h = |T|),
               T not a rotation of F_L:  C(q_{F_L}, q_T) >= c_D / h^2.

(LOW-D-C1)     C(q_S,q_T) >= c_D/h^2 for all (C1) truths S of
               length h (6L/5 <= h <= L^2, L >= 2^40) and all
               T in C_506 of length h not a rotation of S.
```

`F_L`, `X = A^{L-1}C`, `X' = GTA^{L-3}C`, `S_L = XX'` (length `2L`),
Lemma 5.5 block form (`m` blocks `CGT A^{a_i} C A^{b_i}`, `a_i,b_i>=1`,
`sum(a_i+b_i)=2Lm-4m`, letter counts `(2Lm-4m,2m,m,m)`), and Lemma 5.4
(the `1/(1000 L^2 h^2)` mismatch bound) are as in the next note Sec. 5.3
(audited). `(C1)`, `LenCert` (length only, `65536 B^4 t/L` reads,
`O(nL)` work, `L>=2^40`, `h<=L^2`), and the Lemma 6.1 low-separation
family (`dmin<=L/5`) are as in
[middle-band4-c1-length-506.md](middle-band4-c1-length-506.md) (audited).

Per-position laws: two reads of the same window mismatch with
probability `p_s=29/300` per position; the capture distance at clean
distance `d` is `Bin(d,p_d)+Bin(L-d,p_s)`, `p_d=871/900` (audited
Fact 3.3). In particular `q2` (same window) is the **single** binomial
`Bin(L,29/300)`; `q1` is the two-binomial law.

Log and Stirling inputs used below (verifier block A/B, exact):
`e in [27/10,28/10]` (series with geometric tail), `ln2 in [2/3,7/10]`
(`atanh(1/3)` series), `pi in (3,22/7)` (Machin series brackets),
`log2(1+1/L) <= 3/(2L)` (`ln(1+x)<=x`, `ln2>=2/3`), and Robbins' Stirling
bounds `sqrt(2pi n)(n/e)^n e^{1/(12n+1)} < n! < sqrt(2pi n)(n/e)^n
e^{1/(12n)}` (standard analytic input, quoted; only the upper bound for
`L!` and lower bounds for `k'!,(L-k')!` are used, giving the factor
`e^{1/(12L)} <= 2` since `e <= 28/10 <= 2^{12L}` for `L>=1`).

Budget monotonicity: a budget of the form
`F(L)=cL-a log2 L-const` with `c>3a/(2L0)` is increasing for `L>=L0`
(same argument as the next note Sec. 1: `log2(1+1/L)<=3/(2L)`).

## 2. Task 1: the four audit repairs, as applied

This section records exactly what was changed on this branch in
[r2-low-distance-next-506.md](r2-low-distance-next-506.md) and
[verify_506_r2_low_distance_next.py](verify_506_r2_low_distance_next.py).
No constant, home class or conclusion of `B_gamma2`/`B_gamma3` is changed
there; Sec. 3 below is a separate new result.

### 2.1 Repair 1: the two pruning constants (next note Sec. 2.1)

With the sharper `log2 Kguard = L/25 + log2 L + log2 3`
(`Kguard <= 3L 2^{L/25}` for `L>=25`), the two displays now read

```
log2(2h^2 q1/(27L)) <= -(183/2000)L + log2 L + (273/40 + 1 - log2 3) <= -11,
log2(m h p_ma/(27L)) <= -(29/125)L + 2 log2 L + (6 + 8/5 - log2 3) <= -11,
```

for `L>=400`, matching the audit's constants `6.24` and `6.015`
(`273/40+1-log2 3 = 6.24...`, `6+8/5-log2 3 = 6.015...`; the `6.34`
printed earlier is loose but still valid); the endpoints
at `L=400` still hold with the old displayed constants
(`-20.8 <= -11`, `-68.2 <= -11`), so no conclusion moves. The verifier
now checks the exact integer forms
`(2*400/3)^{40} 2^{273} <= 2^{1024}` and `(20*400^2)^5 2^8 <= 2^{409}`
(the fifth/twenty-fifth-power forms clearing the denominators and
`log2 3`), in place of the two `budget(...)` calls with the short
constants.

### 2.2 Repair 2: tier thresholds (next note Sec. 3.2 remark)

The sentence "The tier thresholds are exactly where the Chernoff budgets
above close with margin" is replaced by the computed facts (audit
Sec. 3, reproduced exactly in verifier block B of this note and in the
repaired next verifier):

* tier-B duplicate line `-(317/5000)L + 2 log2 L + 8 <= -10` first holds
  at `L = 573` (exact integer comparison
  `L^{10000} 2^{90000} <= 2^{317L}`; fails at `572`);
* tier-B gap endpoint `(6L^2)^{20} 2^{29} <= 2^{20ML}`,
  `M=209/4000`, first holds at `L = 410` (fails at `409`);
* exact duplicate tail `m q2` (`m=60L Kguard`,
  `q2=P(Bin(L,29/300)>ceil(23L/100))`) is `2^{-10.174}` at `L=400`,
  exceeds `2^{-10}` at `L=403,404`, and is below again at `L=405`.

Hence `L0=1000` (and `4000`) are safe but conservative; the branch
theorems there are unaffected. The remark also now calls `q2` a single
binomial (the two-binomial law is `q1`).

### 2.3 Repair 3: Holder direction (next note Sec. 5.3)

The display now reads `BC_s(fine) <= BC_s(coarse)` with the gloss
"Holder per group: coarse-graining increases `sum P^{1-s}Q^s`,
equivalently `C(coarse) <= C(fine)`". As noted in the header, the
audit's Sec. 4 display (`BC_s(fine) >= BC_s(coarse)`) contradicts its
own parenthetical and example; the inequality proved here (per-group
Holder, counterexample `P=(1,0),Q=(0,1)`: fine `0`, coarse `1`) is the
one the Lemma 5.4 argument uses, and the conclusion
`C(q_{F_L},q_T) >= Delta^2/(4L^2)` is unchanged. Verifier block F checks
the example direction.

### 2.4 Repair 4: verifier strength (next verifier)

* The `s=1` mgf check for `f10` is now `f10^20 <= 2^29`
  (`f10 <= 2^{29/20}`), replacing `f10^5 <= 2^29` (`2^{29/5}`).
* Tier-B/C uniqueness checks are now `(g0-2theta)L0-1 == 87` (B) and
  `== 231` (C), replacing the weaker `>2`.
* The two pruning endpoints use the sharp `log2 3` constants (Sec. 2.1).
* The loop `for u in range(3,2000): check(4u>=3(u+1))` (1997 of the old
  2169 checks) is replaced by the single symbolic endpoint check
  `4*3>=3*4` plus monotonicity (`4u-3(u+1)=u-3>=0`). The distinct count
  is now honestly reported as 171 exact checks.

The repaired next verifier runs in about 2 s and ends
`r2-low-distance-next checks passed (171 exact checks + labelled Monte Carlo)`.

## 3. Task 2a: a prefactor-sharp `q2` tail and tier B from `L=410`

This section is the "prefactor-sharp `q2` tail" requested in the packet.
It is a new result beyond the Task-1 repairs; everything else about
`B_gamma3` (architecture, constants `C0=10^13`, `c_q=1.4*10^13`, `N_q`,
guards, `m'` chain) is unchanged from the next note Sec. 3.

### 3.1 The sharp tail lemma

Fix tier-B parameters: `k_L = ceil(23L/100)`, `p = 29/300`,
`q2(L) = P(Bin(L,p) > k_L)`, `m(L) = 60L*Kguard(L)`.

**Theorem 3.2 (sharp duplicate tail; proved here).** For every
`L >= 410`, `m(L) q2(L) <= 2^{-9}`.

*Proof.* Let `k' = k_L+1` (first index of the tail), `alpha' = k'/L`.
Then `alpha' >= 23/100 + 1/L` (since `ceil(x)>=x`; equality is possible when `23L/100` is an integer) and, for `L>=410`,
`alpha' <= 23/100 + 2/L <= 23/100+2/410 < 24/100`; also
`alpha'(1-alpha') > (23/100)(76/100) = 437/2500`.

*Single term.* By Robbins' bounds (Sec. 1),
`P(X=k') <= exp(-L D(alpha'||p)) / sqrt(2 pi L alpha'(1-alpha')) *
e^{1/(12L)}`, where `D(.||p)` is the binary divergence in nats. Since
`2 pi alpha'(1-alpha') > 2*3*437/2500 > 1` (using `pi>3`, block A),
`-(1/2) log2(2 pi L alpha'(1-alpha')) <= -(1/2) log2 L`. The Stirling
factor contributes `log2 e^{1/(12L)} <= 1` (as `e<=2^{12L}`).

*Divergence.* `D` is convex, so the tangent lower bound at
`alpha0=23/100` gives
`D(alpha'||p) >= D(alpha0||p) + (alpha'-alpha0) ln(6233/2233)`.
In bits, `D(alpha0||p)/ln2 = (23/100) log2(69/29) + (77/100) log2(231/271)
>= (23/100)(5/4) - (77/100)(6/25) = 1027/10000 >= 1/10`
(the two log bounds are the exact integer checks
`69^4 >= 32*29^4` and `271^{25} <= 64*231^{25}`, block B). The slope
satisfies `ln(6233/2233) >= 1/2` (since `(6233/2233)^2 >= e`, as
`10*6233^2 >= 28*2233^2` and `e<=28/10`, block B), and
`alpha'-alpha0 > 1/L`, so the extra term is `> (1/2)/L` nats, i.e.
`>= 5/7` bits after multiplying by `L` (using `ln2<=7/10`).

*Geometric tail.* For `j>=k'`,
`P(X=j+1)/P(X=j) = ((L-j)/(j+1))(p/(1-p))` is decreasing in `j`, hence
at most `rho = ((L-k')/(k'+1))(29/271) < (77/23)(29/271) = 2233/6233`.
Thus `P(X>=k') <= P(X=k')/(1-rho)` and `1/(1-rho) <= 6233/4000 <= 2`
(one bit).

*The factor `m`.* `log2 m <= L/25 + 2 log2 L + log2 180
<= L/25 + 2 log2 L + 8` (sharp `log2 Kguard`, Sec. 2.1; `180<=256`).

Collecting (all terms in bits):

```
log2(m q2) <= -(3/50)L + (3/2) log2 L + 65/7        (3.1)
```

(the `(1/10 - 1/25)L = (3/50)L` main term; `-(1/2)log2 L` from the
prefactor against `2 log2 L` from `m`; constants
`8+1+1-5/7 = 65/7`). At `L=600`, using `log2 600 <= 10`,
(3.1) is `<= -36+15+65/7 <= -9` (exact `Fraction` check, block B). The
right side of (3.1) is decreasing for `L>=600`: its increment is
`-(3/50)+(3/2)log2(1+1/L) <= -(3/50)+(3/2)(3/(2L)) <= -(3/50)+9/2400 < 0`.
Hence (3.1) gives `m q2 <= 2^{-9}` for all `L>=600`.

*Finite range.* For `410 <= L <= 599` the bound
`m q2 <= 2^{-9}` is the exact integer inequality
`[sum_{j>k_L} C(L,j) 29^j 271^{L-j}] * m * 2^9 <= 300^L`,
checked for every `L` in that range in verifier block C (190 exact
checks). Together with the analytic range this proves the theorem. `[]`

Remark. The Chernoff bound `3^{-k}(179/150)^L` used in the next note
loses the prefactor `1/sqrt(2 pi L alpha(1-alpha))` (about `4.4` bits
at `L=400`) and the `1/(1-rho)` geometric factor is also dropped there;
together with the crude `H(L)=L/25+log2 L+2` in place of the sharp
`log2 3`, that is why the Chernoff line only closes at `L=573` while
the exact tail is already `2^{-10.174}` at `L=400`. The two exceptional
values `L=403,404` for the `2^{-10}` budget are absorbed here by the
`2^{-9}` budget (Sec. 3.2), not by any uniformity claim for `2^{-10}`.

### 3.2 Tier B from `L=410`

**Theorem 3.4 (`B_gamma3` with tier B extended; proved here).**
`B_gamma3` of the next note Sec. 3.1 with the tier table

| Tier | `L` range | leader `k_L` | `Bcap` const | `m'` guard | Sep check | gap `(gamma0,theta,s)` |
|---|---|---|---|---|---|---|
| A | `400 <= L < 410` | `ceil(L/4)` | `30000` | `6000*Bcap^3` | `25d>=8L-25` | `(8/25,13/125,1)`, gap `1/27` |
| B | `410 <= L < 4000` | `ceil(23L/100)` | `10^8` | `400000*Bcap^3` | `100d>=29L-100` | `(29/100,101/1000,5/4)`, gap `1/200` |
| C | `L >= 4000` | `ceil(23L/100)` | `10^8` | `400000*Bcap^3` | `50d>=13L-50` | `(13/50,101/1000,5/4)`, gap `1/200` |

is promise-certified under Definition P with home class

```
H' = {400<=L<410, dmin>=8L/25-1} ∪ {410<=L<4000, dmin>=29L/100-1}
     ∪ {L>=4000, dmin>=13L/50-1},
```

constants `C0 = 10^13`, `c_q = 1.4*10^13`,
`N_q(B,L,u)=ceil(C_tier B^4 (u+1)/L)`, worst-case `O(nL)`. Tier A and
tier C are verbatim the next note's Theorem 3.3; only tier B changes
(`L0: 1000 -> 410`, duplicate budget `2^{-10} -> 2^{-9}`).

*Proof.* Tiers A/C: next note Theorem 3.3. Tier B at `L0=410`:

*(DEC.)* The seven budgets of the next note Sec. 3.2 with `L0=410`
(verifier block D, endpoint plus increment
`c>3a/(2*410)`): product per-factor
`-(14319/10^5)L+2log2L+13871/1000<=-1`;
pre-seed `-(10319/10^5)L+log2L+5871/1000<=-11`;
misassignment `-(23/125)L+2log2L+33/5<=-11`;
`M2` `-(23/125)L+3log2L+58/5<=-10`; `hq1<=2^{-1}` line; plus the
`J`-union, `R_j` and majority budgets (unchanged from `L>=400`). The
duplicate budget is Theorem 3.2: `E[extra]<=m q2<=2^{-9}`, Markov.
Total per-block DEC failure
`<= 6/1000 + 1/512 < 1/48` (block D); with the purity failure `3/256`
the per-block complete failure is `<1/24`, and the `nb=u+1` majority
with `D(1/2||p)>=D(1/2||1/24)>=(1/2)ln(144/23)>=ln2` gives `<=2^{-(u+1)}`
as in the next note. Seed/pruning/majority steps are verbatim Sec. 2.1
of the next note (nearest-seed geometric pre-seed bound; this is where
the sharpened `q1` is essential).

*(Gap.)* Theorem 3.2 of the next note with `L0=410`: `eps` endpoint is
`((6*410^2)^{20} 2^{29})^{200} <= 2^{209*410}` (block D; first holds at
`410`, Sec. 2.2), monotone since
`2 log2(1+1/L) <= 3/L <= 3/410 < 209/4000 = M`.
Range endpoint `(300L^2)^5 2^6` at `410` in the form
`((300*410^2)^5*64)^{10} <= 2^{6314}` (coefficient `77/250`), TV endpoint
`((9L^2/theta*1000)^5*64)^{10} <= 2^{5494}` at `410` (coefficient
`67/250`), both monotone by the same increment bound. Uniqueness:
`(29/100-2*101/1000)*410-1 = 877/25 > 0` and
`2 theta*410+1 < (29/100)*410-1`; delta-sequence
`theta^2*410+theta>=2` (block D). Assembly as in the next note gives
gap `>=(1/101-1/1000) delta-bar >= delta-bar/200`.

*(Branch.)* Scale, `Bcap` inclusion (`C0 c_B/10^8=40/21>=1`), `m'`
chain (integer form `400000^4*202^3<=6^4*150^3*(10^8)^3`), `3tau`
margin (`400000*410 >= 900*200^2`, block D), Hoeffding `exp(-5)<=1/60`,
and work accounting are verbatim next note Sec. 3.4 (all checked at
`L>=410` in block D/E of the next verifier, whose tier-B constants are
unchanged; the `m'` and `C0` chains do not depend on `L0`). Soundness
is candidate-only (gap lemma) plus the tier `Sep` check recomputed
from the input `L`, covering every truth `|S|<=B`. `[]`

Corollary (remaining set). After Theorem 3.4 the remaining `L>=400` set is

```
R2_open' = {400<=L<410, dmin<8L/25-1}
         ⊔ {410<=L<4000, dmin<29L/100-1}
         ⊔ {L>=4000,    dmin<13L/50-1}.
```

The newly covered set beyond the next note is
`{410<=L<1000, 29L/100-1<=dmin<8L/25-1}`. `R2_open'` still contains
`F_L` for every `L>=400` and the low-separation `(C1)` family.

## 4. Task 2b: `(LOW-D-FL)` proved for the block alternatives

Let `S=F_L` (`L>=400`; the argument needs `L>=6` for the lag counts
below), `T` a block alternative of Lemma 5.5 (next note): `T` in
`C_506`, not a rotation of `F_L`, letter and lag-1 frequencies equal to
`F_L`'s, hence `h_T=2Lm`, blocks `C G T A^{a_i} C A^{b_i}`, `a_i,b_i>=1`,
`sum(a_i+b_i)=2Lm-4m`. (Lemma 5.5 also records: lag-2 matching forces
`a_i,b_i>=2`; that is not needed here.)

### 4.1 Two lemmas (mgf and mean for a lag-pair statistic)

For letters `u,v`, lag `1<=d<=L-1`, `N=L-d`, let
`f(Y)=#{i<=N: Y_i=u, Y_{i+d}=v}` and let
`freq_{u,v,d}(W)` be the cyclic lag-`d` pair frequency in `W`.

**Lemma 4.1 (mgfs; proved here).** For every circular word `W` and all
real `s`,
`log E_W exp(s(f-E_W f)) <= A s^2` with `A=(N+N^2)/8 <= N^2/4`.

*Proof.* Condition on the start `X=x`. The terms
`Z_i=1{Y_i=u,Y_{i+d}=v}` lie in `[0,1]` and `Z_i` is independent of
`Z_j` given `x` whenever `{i,i+d}` is disjoint from `{j,j+d}`.
`Z_i` shares a position only with `Z_{i-d},Z_{i+d}`; colouring by
`floor((i-1)/d) mod 2` puts disjoint terms in each colour class (same
colour indices differ by a multiple of `2d`). Hoeffding's lemma per
independent `[0,1]` variable gives, per colour class,
`log E exp(s sum (Z_i-E[Z_i|x])) <= |class| s^2/8`; multiplying over the
two classes, the conditional mgf is `<= exp(N s^2/8)` uniformly in `x`.
The conditional mean `mu(x)=sum_i K(u|W_{x+i}) K(v|W_{x+i+d})` lies in
`[N(1/60)^2, N(19/20)^2]`, an interval of length `R<N`; Hoeffding for
the bounded variable `mu(X)` gives
`log E_X exp(s(mu-E mu)) <= R^2 s^2/8 <= N^2 s^2/8`. Combining
(`E exp(s(f-Ef)) = E_X[exp(s(mu-Ef)) * cond]`, conditional factor
uniformly bounded) yields `A=(N+N^2)/8`. The same holds for `-s`. `[]`

**Lemma 4.2 (mean expansion; proved here).**
`E_W f = N[(1/60)^2 + (lambda/60)(freq_u(W)+freq_v(W)) +
lambda^2 freq_{u,v,d}(W)]`.

*Proof.* Averaging over the uniform start and `i=1..N`, each term
averages to `(1/h) sum_t K(u|W_t)K(v|W_{t+d})`; expand
`K(u|.)=1/60+lambda 1{.=u}` and collect. `[]`

By the audited Clust Lemma 5.2 (both mgfs `<=exp(A s^2)` gives
`C >= sup_s(s Delta/2 - s^2 A) = Delta^2/(16A)`, optimum
`s=Delta/(4A)`, legal for all `s` here), with `C(coarse)<=C(fine)`
(Sec. 2.3):

```
C(q_S,q_T) >= Delta^2/(16A),   Delta = |E_S f - E_T f|.
```

### 4.2 Lag separation for block alternatives

**Lemma 4.3 (proved here).** For every block alternative `T` as above
there exist `(u,v) in {(C,G),(T,C),(C,C)}` and `1<=d<=L-1` with
`freq_{u,v,d}(F_L) != freq_{u,v,d}(T)`.

*Proof.* Coordinates: block `i` occupies
`C` at `s_i`, `G` at `s_i+1`, `T` at `s_i+2`, `A^{a_i}`, `C` at
`s_i+3+a_i`, `A^{b_i}`, `s_{i+1}=s_i+4+a_i+b_i`.
`F_L` is the case `m=1`, `a_F=L-3`, `b_F=L-1`. Suppose all three
families agree in frequency for all `d<L`. Since `h_T=2Lm`,
`h_F=2L`, frequency equality is `count_T(d)=m*count_F(d)`.

Counts in `F_L` for `d<L` (direct from the coordinates; `L>=400` so
`L-2>=1` is distinct from `1`):
`(C,G)`: `1` at `d=1`, else `0` (own start-`C` to `G` lag `1`; the
other lags to a `G` are `b_F+2=L+1` and block-length `+1`, both `>=L`).
`(T,C)`: `1` at `d=L-2` (`a_F+1`), else `0` (next lag `a_F+b_F+2=2L-2`).
`(C,C)`: `0` for all `d<L` (consecutive-`C` lags are `a_F+3=L` and
`b_F+1=L`).

Counts in `T` (all contributions, lags listed increasingly):
`(C,G)`: `1` per block at `d=1`; `b_i+2` (mid-`C_i` to `G_{i+1}`) per
block; `a_i+b_i+5` (start-`C_i` to `G_{i+1}`) and larger sums.
`(T,C)`: `a_i+1` (own mid-`C`); `a_i+b_i+2` (next start-`C`); larger.
`(C,C)`: `a_i+3` (start to own mid); `b_i+1` (mid to next start);
block-lengths `a_i+b_i+4` and larger.

Now the contradiction. `(C,G)` at `1<d<L` has `count_T=0`, so no
`b_i+2` lies in `[2,L-1]`; since `b_i>=1`, `b_i+2>=3`, hence
`b_i>=L-2` for all `i` (the block-length contributions are then
`>=L+4`, consistently absent). `(T,C)`: `a_i+b_i+2>=L+1>L-1`, so in
range only the `a_i+1` contributions appear; they must number `m` at
`d=L-2` and `0` elsewhere, so `a_i=L-3` for all `i`. `(C,C)`:
`a_i+3=L` is out of range, block-lengths are `>=2L-1>L`, so in range
only `b_i+1` contributions appear; they must number `0`, so
`b_i+1>=L`, i.e. `b_i>=L-1` for all `i`. But
`sum b_i = (2Lm-4m)-m(L-3)=m(L-1)`, forcing `b_i=L-1` for all `i`.
Every block is then the `F_L` block, `T=F_L^m` is imprimitive,
contradicting `T in C_506`. `[]`

Finite corroboration (verifier block F, exact counts): for `m=1` every
`a != L-3` at `L=27,50,400` is separated by the claimed pair
(`(T,C)` at `d=a+1` if `a<=L-2`, else `(C,G)` at `d=b+2`); for sampled
`m=2` blocks at `L=27,50` some pair among the three families differs.
These are finite checks; the proof above is the universal statement.

### 4.3 `(LOW-D-FL)`

**Theorem 4.4.** `(LOW-D-FL)` holds with `c_D=3/16`: for all `L>=400`
and all block alternatives `T` of Lemma 5.5,
`C(q_{F_L},q_T) >= (3/16)/h_T^2`.

*Proof.* Take `(u,v,d)` from Lemma 4.3. Letter frequencies of `F_L`
and `T` agree (Lemma 5.5 counts scaled by `m`), so by Lemma 4.2
`Delta = N lambda^2 |freq diff|`. Quantisation:
`|c_F/(2L)-c_T/(2Lm)| = |m c_F-c_T|/(2Lm)`, a nonzero integer over
`2Lm`, hence `>=1/(2Lm)=1/h_T`. So `Delta>=N lambda^2/h_T`. Lemma 4.1
(both laws, `A<=N^2/4`) and Clust Lemma 5.2 give
`C(q_{F_L},q_T) >= Delta^2/(16A) >= (N^2 lambda^4/h_T^2)/(16*N^2/4)
= lambda^4/(4 h_T^2) >= (3/16)/h_T^2`,
since `lambda^4/4 = 9604/50625 >= 3/16`
(`9604*16=153664 >= 3*50625=151875`, block E). `[]`

This proves `(LOW-D-FL)` as stated in the next note (block alternatives
only). It does **not** by itself prove `(LOW-ML'-STAT)` for `F_L`:
rivals whose letter, lag-1, lag-2 or trinucleotide frequencies differ
from `F_L`'s are covered only by Lemma 5.4's
`C>=1/(1000 L^2 h^2)`, whose `L^2` loss the Theorem 5.2 union bound
cannot absorb (next note Sec. 5.3; quantified in Sec. 6.3 below). The
lag-pair method applied to an arbitrary rival `T` gives only
`Delta>=N lambda^2/(2L h_T)` (quantisation denominator `2L h_T`), hence
`C>=const/(L^2 h_T^2)` — the same loss. Closing that gap is part of
the open `(LOW-D)` residual (Sec. 5).

Monte Carlo corroboration (labelled, verifier block H; deterministic
seed, no proof rests on it): the run-swap alternative (`a<->b`, `m=1`)
at `L=20,30` estimates `Chat*L^2 ~= 43,44`, consistent with
`C=Theta(1/L^2)` and with Theorem 4.4 (`C*h_T^2>=3/16`, `h_T=2L` gives
`C*L^2>=3/64`, far weaker than the estimate; the estimate is upward
biased as a grid maximum of a sample mean, so it is corroboration of
scale only).

## 5. Task 2c: `(LOW-D)` and `(LOW-D-C1)` — partial theorems, residual open

The lag/pattern method of Sec. 4 works verbatim for **equal-length**
pairs, where quantisation is `1/h` (denominators share `h`). It also
works for any fixed pattern size `k` (positions `0=d_0<d_1<...<d_{k-1}<L`):
the statistic `cnt` = number of occurrences of a fixed pattern at those
offsets has, given the start, terms in `[0,1]` constant-range dependency
(the dependency graph has degree `<= k(k-1)` — term `i` shares a position
only with terms starting at `i+(d_r-d_s)` — hence is colourable, and the
conditional mgf is `<=exp(N s^2/8)` by Hoeffding per colour class,
`N=L-d_{k-1}`); the mixture range is `<=N`; so
`A<=(N+N^2)/8<=N^2/4` as in Lemma 4.1. The mean expands over subsets
`J` of the `k` positions with coefficients
`(1/60)^{k-|J|} lambda^{|J|}` times the `J`-projected pattern frequency
(Jensen/Holder direction Sec. 2.3 gives `C(fine)>=C(coarse)`).

**Theorem 5.2 (same-length, pattern size `<=3`; proved here).**
Let `S,T` have the same length `h`, `T` not a rotation of `S`.
Assume letter frequencies, all lag-pair frequencies (`d<L`), and (for
the third case) all triple-offset frequencies are examined in order:
- if some letter frequency differs,
  `C(q_S,q_T) >= (lambda^2/4)/h^2 >= (1/5)/h^2`;
- else if some lag-pair frequency differs,
  `C(q_S,q_T) >= (lambda^4/4)/h^2 >= (3/16)/h^2`;
- else if some triple-offset frequency (positions `0<d<e<L`) differs,
  `C(q_S,q_T) >= (lambda^6/4)/h^2 >= (1/7)/h^2`.

*Proof.* Letter statistic: `N=L` independent `[0,1]` terms given the
start, `Delta=L lambda delta`, `delta>=1/h`, `A<=(L+L^2)/8<=L^2/4`,
`C>=Delta^2/(16A)>=lambda^2/(4h^2)`. Lag-pair: Lemma 4.1/4.2 with
`delta>=1/h`, `C>=lambda^4/(4h^2)`. Triple: as sketched above,
`Delta>=N lambda^3 delta` after cancellation of all `|J|<=2` terms
(letter and lag-pair frequencies equal by the case assumption),
`delta>=1/h`, `C>=lambda^6/(4h^2)`. Constants by exact `Fraction`
(block E): `lambda^2/4=49/225>=1/5`, `lambda^4/4>=3/16`,
`lambda^6/4=1882384/11390625>=1/7`. `[]`

**Corollary 5.3 (`(LOW-D-C1)`, partial).** For a `(C1)` truth `S` of
length `h` (`L>=2^40`, `6L/5<=h<=L^2`) and any `T in C_506` of length
`h` not a rotation of `S`, `(LOW-D-C1)` holds with `c_D=1/7` **unless**
`S` and `T` agree in every letter frequency, every lag-pair frequency
(all pairs, all `1<=d<L`), and every triple-offset frequency. In that
residual case the bound is open here.

**Status of `(LOW-D)` general.** `(LOW-D)` as stated allows
`|S| != |T|`. The same argument gives, when letter frequencies agree
and a lag-pair frequency differs,
`Delta>=N lambda^2/lcm(h_S,h_T)` (quantisation denominator is the lcm),
hence `C>=const/lcm(h_S,h_T)^2`. This implies the `(LOW-D)` bound
`c_D/h_T^2` only when `h_S/gcd(h_S,h_T)` is bounded (e.g. equal lengths,
or `h_S | h_T` as in the `F_L` case where the lcm is `h_T` itself). For
arbitrary length pairs with large coprime ratio, and for pairs agreeing
in all `<=3`-position frequencies, I neither prove nor refute
`(LOW-D)`. No counterexample pair is exhibited: the natural candidates
(one-letter changes, block permutations, length perturbations such as
`F_L` vs run-insert) all have a distinguishing lag/letter statistic at
the quantisation scale above or (insert case) Monte-Carlo Chernoff
estimates `C*L^2` in the tens (next note block I), i.e. no evidence of
`C<<1/h^2`. An exhaustive small-`L` search over word pairs and exact
read laws was attempted and abandoned as exponential (Sec. 8); it is
not evidence either way. **`(LOW-D)` remains open**, with the proved
scope exactly Theorem 5.2 plus Theorem 4.4.

The same holds for `(LOW-D-C1)`: the residual case (all `<=3`-position
frequencies equal, `S` a `(C1)` truth) is not decided. Note `(C1)` is
empty at `L=400` (`24a=8280>400`, block G), so no finite counterexample
search at `L=400` is possible; at `L>=2^40` no enumeration is feasible.

## 6. Task 3: `(LOW-ML'-ALG)` — verdict and fastest proved methods

### 6.1 Statement (Definition P/V, `B`-free, tie convention)

Restated from the next note Sec. 5.1 with audit repairs. Fix an absolute
integer `Gamma>=1` (in the procedure below Gamma is a constant of the
statement, not of `B`). Data-derived cap, computable from `(n,L,u)`:

```
Bcap_G(n,L,u) = max{ L, max{ b>=0 integer : Gamma b^4 u <= nL } },
C_506(Bcap)   = { T in C_506 : |T| <= Bcap_G(n,L,u) },
ell_n(T)      = sum_i log q_T(Y_i).
```

Tie convention: the ML word is a maximiser of `ell_n` over
`C_506(Bcap)` with rotation classes identified; the strong statistical
form `(LOW-ML'-STAT)` asserts `S` is the **unique** maximiser up to
rotation with probability `>=1-2^-u` (ties charged to failure, so every
tie-breaking rule returns a rotation of `S`).

```
(LOW-ML'-ALG)  There is an O(nL) worst-case word-RAM algorithm computing
               an ML word over C_506(Bcap_G), or an O(nL) certificate
               verifier accepting exactly the global maximisers (and no
               other word), as a Definition-V verifier; packaged as a
               Definition-P branch with absolute C0 (independent of B,L,u),
               home class H_q, N_q <= c_q N* (c_q absolute), (P-complete)
               on H_q and (P-sound) for every truth |S|<=B at n>=C0 N*.
```

Scope of this packet: the remaining band `R2_open'` (Sec. 3.2) at
`L>=400`; start with `F_L` (home class `{F_L}` resp. its P3 subclass)
and the `(C1)` word at certified length. `C0` absolute means independent
of `B,L,u,delta` (it may depend on the fixed constants of the branch,
e.g. `10^13` in `B_gamma3`).

### 6.2 What is proved unconditionally (decoders, no certificate)

* `F_L`: the bounded-defect decoder P3 at fixed `Q=4`
  ([bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md),
  audited; summarised in [r2-residual-band-506.md](r2-residual-band-506.md)
  Sec. 3) is `h`-correct on words with `<=4` non-background (`A`)
  positions at sample scale `C_4 h^4 t/L` in `O(nL)` work for fixed `Q`.
  `F_L` has exactly 4 non-`A` positions, so P3 decodes `F_L` at a
  competitive scale in `O(nL)`. It supplies **no** Definition-V
  certificate and no (P-sound) clause is proved for it.
* `(C1)`: `LenCert` certifies the length `h` in `O(nL)` at
  `65536 B^4 t/L` reads (source fact, audited). It does not recover the
  word. No competitive word decoder for the low-separation `(C1)`
  family is known at any runtime (Sec. 5.4 of the next note).

### 6.3 Why the attempted `O(nL)` certifications fail (not impossibility)

Three constructions were attempted; each fails at an identified point.
None is a lower bound.

*(a) Nearest-distance purity certificate (the `B*`/`B_gamma` route).*
For candidate `g=F_L`, the gap lemma's `delta`-sequence collapses:
against rival `A^{L-1}C`, `sum delta_z=1` (residual note Prop. 4.2,
audited), so the purity statistic `d_g` has no proved gap
`>=delta-bar/const` with `delta-bar>=L/h`; the hypothesis
`dmin(g)>=gamma L-1` with fixed `gamma>1/5` is exactly what fails
(`dmin(F_L)=2`, and at `gamma<=1/5` the mgf mean condition
`gamma>2 theta>1/5` is vacuous — next note Sec. 6(iii)). The
`VERIFY_u` purity test therefore cannot be certified for `F_L`
candidates by that lemma. This rules out that certificate, not all
`O(nL)` certificates.

*(b) GoF over all lag statistics.* Theorem 4.4 shows block rivals are
separated by *some* lag-pair statistic, but a verifier must check the
distinguishing lag without knowing the rival: all lags `1<=d<L` and
pairs. Checking one lag statistic on `n` reads costs `Theta(nL)`;
checking all `L-1` lags naively costs `Theta(nL^2)`. Summing over all
lags with weight `1` collapses to `(#C choose 2)`-type statistics,
computable in `O(nL)` but with variance `Theta(L^3)` (noise alone puts
`~L/60` letters `C` in a read, `Theta(L^2)` pairs), so the
`Theta(1/h)` mean signal at a single lag is drowned (the heuristic
signal-to-noise figure per read is `Theta(1/(L^3 h^2))`; it is a
heuristic, not an exact computation); enumerating the pairs of a read costs
expected `Theta(L^2)` under `F_L` itself, so a budgeted `O(nL)`
pair-enumeration verifier abstains with probability `->1` as
`L->infinity` (by the Chernoff lower tail `#C>=L/100` w.h.p. under
`F_L`, where `E #C = L/60 + 14/15`, giving `Theta(L^2)` pairs per read). FFT autocorrelation computes all lags in `O(L log L)` per
read, which is not `O(nL)` (the `log L` factor is unbounded). No
`O(nL)` all-lag verifier is known; a randomized sketch would have to
be formalised as a Definition-V verifier with completeness/soundness
proved at `n>=C0 N*` uniformly in `B` — not done here.

*(c) Exact ML / universal LLR certificate.* Verifying that a candidate
`g` is the global maximiser over `C_506(Bcap_G)` is by definition a
universal check over `sum_{h<=Bcap}4^h` words; evaluating `ell_n` per
word costs `O(n h L)`. No shortcut (dynamic programming, convexity, or
finite sufficient statistic) is known for this channel, whose read law
`q_T` is a uniform mixture over all windows of `T` (no finite-state
summation over `T` is known in `O(nL)`). Failure of (a)-(c) is a
statement about these constructions only.

Statistical prerequisite also incomplete for `F_L`: even the
superlinear enumeration ML (below) is not proved competitive for the
`F_L` home class, because mismatch rivals (Lemma 5.4) have only
`C>=1/(1000 L^2 h^2)`. At `n=C B^4 u/L`, `Bcap~B`, the per-pair exponent
is `nC~B^2/(1000 L^3)` against union cost `Bcap ln4~B ln4`; it fails
whenever `B<<1000 L^3 ln4`, in particular at the `F_L` scale `B~2L`.
Theorem 4.4 removes this only for block rivals.

### 6.4 Fastest superlinear promise-certified methods proved (conditional)

| Home / scope | Method | Sample scale | Exact worst-case work | Status |
|---|---|---|---|---|
| General `R2_open'`, `L>=400` | Enumeration ML over `C_506(Bcap_G)`, trivial verifier | `C N*` competitive | `O(4^{Bcap} n Bcap L)` | (P-complete)+(P-sound) **conditional on `(LOW-D)`** (next note Thm 5.2); `(LOW-D)` open (Sec. 5) |
| `F_L` | Enumeration ML (as above) | `C N*` | `O(4^{Bcap} n Bcap L)` | **Not proved** even conditional on `(LOW-D-FL)` (block case, Thm 4.4); needs full rivals bound (open) |
| `F_L` | P3 bounded-defect decoder, `Q=4` | `C_4 h^4 t/L` competitive (source) | `O(nL)` (fixed `Q`) | Decoder only; **no certificate**, not promise-certified |
| `(C1)` word at certified `h` | Enumeration ML over length-`h` words | competitive | `O(4^h n h L)`, `h<=L^2`, `L>=2^40` | Conditional on `(LOW-D-C1)`; residual case of Cor. 5.3 open |
| All truths (pointwise) | Dense-split estimator P1 | `C[4^L+t(...)]`, exponential in `L` | `O(nL+L)` | Not competitive; no certificate (source) |

Enumeration cost derivation (next note Sec. 5.5, recomputed):
`#{T:|T|<=Bcap}<=sum_{h<=Bcap}4^h<=(4/3)4^{Bcap}`; `q_T(Y)` is a sum over
`h` windows of length-`L` products, `O(hL)` per read, `O(n h L)` per
word; total `O(4^{Bcap} n Bcap L)`. At the promise scale
`Bcap=Theta(B)` this is exponential in `B`. Packaging with the trivial
accept-all verifier satisfies Definition P's probability clauses iff
the statistical statement holds, but violates the `O(nL)` work clause;
hence it is a superlinear conditional method, not a branch.

**Verdict on `(LOW-ML'-ALG)`:** open — neither an `O(nL)` procedure nor
an impossibility proof is given. For `F_L` an `O(nL)` *decoder* exists
(P3) but no `O(nL)` certificate is known; for the `(C1)` word no
competitive decoder is known at any runtime. This is the honest answer
to the packet's third task: `O(nL)` fails for the constructions above
for the stated reasons; the fastest superlinear promise-certified
methods that can be proved are the enumeration ML rows above, with the
stated conditionality.

## 7. Finite verifier

`python3 docs/research/verify_506_r2_low_distance_final.py`
(1206 exact checks + labelled Monte Carlo, ~1.3 s) checks, with exact
integer/`Fraction` arithmetic:

1. A: `e` and `ln2` series brackets, `pi` Machin brackets (`3<pi<22/7`),
   `ln400<=8`, increment bound `log2(1+1/L)<=3/(2L)` at `410,600,4000`.
2. B: sharp-tail constants (`69^4>=32*29^4`; `271^25<=64*231^25`;
   `D0=1027/10000>=1/10`; slope `(6233/2233)^2>=28/10`;
   `6233/4000<=2`; endpoint at `600`; increment); audit thresholds
   reproduced (dup line fails `572`/holds `573`; gap fails `409`/holds `410`).
3. C: exact `m q2<=2^{-9}` for every `L=410..599` (integer sums);
   `m q2>2^{-10}` at `403,404`.
4. D: tier-B budgets and gap endpoints at `L0=410` (uniqueness
   `877/25`, range/TV integer forms, `3tau` margin, total-budget
   `6/1000+1/512<1/48`).
5. E: `(LOW-D)` constants `lambda^2/4>=1/5`, `lambda^4/4>=3/16`,
   `lambda^6/4>=1/7`; `A<=(N+N^2)/8<=N^2/4`; quantisation grids.
6. F: `F_L` lag separation for all `m=1` alternatives at
   `L=27,50,400` (claimed pair) and sampled `m=2` blocks at `L=27,50`
   (brute three families); Holder direction example
   (`BC_fine=0<=1=BC_coarse`).
7. G: `(C1)` arithmetic (`a(400)=345`, `24a>400`; `24a<L` at `2^40`).
8. H: Monte Carlo (labelled corroboration only, deterministic seed
   `20261211`): run-swap `KL`/`Chat` estimates at `L=20,30`
   (`C*L^2~43,44`). No proof rests on block H.

Finite checks are evidence for the finite instances and endpoint
inequalities; universal statements (`L>=410`, all `B,u`) are the analytic
arguments with the stated monotonicity.

## 8. What remains (honest list)

1. `(LOW-D)` general: pairs with `|S|!=|T|` and unbounded
   `h_S/gcd(h_S,h_T)`, and equal-length pairs agreeing in all
   `<=3`-position frequencies. Neither proof nor counterexample.
2. `(LOW-D-C1)` residual case (all letter/lag/triple frequencies equal).
3. `(LOW-ML'-STAT)` for `F_L` against mismatch rivals: Lemma 5.4's
   `L^{-2}` loss is not removed by Theorem 4.4 (block rivals only).
4. `(LOW-ML'-ALG)`: `O(nL)` exact ML or `O(nL)` global-optimality
   certificate on `R2_open'`; in particular a certificate for the P3
   `F_L` decoder, and any competitive `(C1)`-word decoder.
5. Tier C below `4000` and tier B at `400<=L<410` with `gamma=29/100`
   (gap endpoint fails at `409`; DEC sharp tail holds from `410` here,
   and the exact tail at `400` is `2^{-10.174}` but the other tier-B
   budgets/gap are not closed there in this note).
6. `L<400` part of `R2` (short-read branch's home class; unchanged).
7. Full `X8'` and milestone 2.

Failed approaches (recorded, not evidence): exhaustive small-`L`
search for a `(LOW-D)` counterexample pair (enumerating rotation classes
and exact `4^L` read laws simultaneously is exponential and was killed
by memory/time at `L=2,3`; no pair was checked); all-lag
goodness-of-fit in `O(nL)` by pair enumeration (expected `Theta(L^2)`
pairs per read under `F_L` itself, Sec. 6.3(b)); FFT all-lag verifier
(`O(nL log L)`, not `O(nL)`); nearest-distance purity certificate for
`F_L` (gap collapse, Sec. 6.3(a)); uniform `2^{-10}` duplicate budget
for all `L>=400` (false at `403,404`, Sec. 2.2).

## Ledger

* **Question.** (1) Apply the four audit repairs (sharp `log2 Kguard`
  constants; tier-threshold remark; Holder direction; verifier
  `f10` exponent and uniqueness checks) to the `B_gamma2`/`B_gamma3`
  statements and verifier, no new claims there. (2) Prove or refute
  `(LOW-D)` and its pieces `(LOW-D-FL)` (Lemma 5.5 block alternatives)
  and `(LOW-D-C1)` ((C1)-word), with a prefactor-sharp `q2` tail;
  counterexamples explicit and checked if any. (3) Prove or refute
  `(LOW-ML'-ALG)`: an `O(nL)` word-RAM promise-certified procedure
  (Definition P/V, `C0` absolute, `B`-free, tie convention stated)
  achieving `(LOW-ML')` on the remaining `R2_open` band, starting with
  `F_L` and `(C1)`; if `O(nL)` fails, say exactly why and give the
  fastest superlinear promise-certified method with exact running time.
* **Result.** (1) Done on this branch (next note + its verifier; Holder
  display corrected to the proved direction, Sec. 2.3). (2)
  Prefactor-sharp `q2`: `m q2<=2^{-9}` for all `L>=410` (analytic
  `L>=600` + exact `410..599`), lowering tier B to `L>=410`
  (Theorem 3.4; `R2_open'`, Sec. 3.2). `(LOW-D-FL)` **proved** with
  `c_D=3/16` (Theorem 4.4, lag-pair statistic + mgf Lemma 4.1 +
  separation Lemma 4.3). `(LOW-D)` general and `(LOW-D-C1)` **open** in
  the named residual cases; proved for equal-length pairs whose first
  distinguishing frequencies occur at pattern size `<=3` (Theorem 5.2,
  `c=1/5,3/16,1/7`); no counterexample found or claimed. (3)
  `(LOW-ML'-ALG)` **open**: no `O(nL)` promise-certified procedure
  constructed for `F_L` or `(C1)` (obstructions Sec. 6.3, not
  impossibility). Fastest superlinear promise-certified methods:
  enumeration ML `O(4^{Bcap} n Bcap L)` conditional on `(LOW-D)`
  (general `R2_open'`), `O(4^h n h L)` at certified `(C1)` length
  conditional on `(LOW-D-C1)`; for `F_L` enumeration ML is not proved
  competitive even conditional on `(LOW-D-FL)` (mismatch rivals remain).
  Unconditional `O(nL)` decoder for `F_L` exists (P3, `Q=4`, source
  fact) with no certificate. Milestone 2 remains open.
* **Epistemic class.** Proved analytic results here (Theorems 3.2, 3.4,
  4.1-4.4, 5.2, conditional on audited imports at their repaired scopes
  and on Robbins' Stirling bounds as quoted analytic input); exact
  finite computations (verifier, 1206 checks); labelled Monte Carlo
  corroboration (block H only); explicit open statements
  (`(LOW-D)` residual, `(LOW-D-C1)` residual, `(LOW-ML'-ALG)`,
  `F_L` mismatch gap). No Lean, no general lower bound, no milestone
  completion, no manuscript change.
* **Assumptions.** `#506` scope lock; exactly `eps=1/20`; Definition P/V
  (audited); `B*`/`B_gamma`/`B_gamma2`/`B_gamma3` architectures at
  audited scopes; `Clust` Lemma 5.2 (audited form); `X5(2)`
  `c_B=1/52500`, `X5(3)`, `X2'(c)`; `LenCert` at `L>=2^40`, `h<=L^2`;
  P3 at fixed `Q` (source fact, audited) for the `F_L` decoder sentence
  only; short-read branch at `L<400` for the boundary statement only.
* **Evidence.** Proofs in Secs. 3-6;
  `verify_506_r2_low_distance_final.py` (1206 exact checks + labelled
  Monte Carlo); repaired
  `verify_506_r2_low_distance_next.py` (171 exact checks); audited notes
  cited in the header.
* **Failed approaches.** Exhaustive small-`L` counterexample search for
  `(LOW-D)` (exponential, abandoned — Sec. 8); all-lag GoF verifier in
  `O(nL)` by pair enumeration (`Theta(L^2)` expected pairs/read under
  `F_L`); FFT all-lag verifier (`O(nL log L)`, not `O(nL)`);
  nearest-distance purity certificate for `F_L` (delta-sequence `=1`);
  uniform `2^{-10}` duplicate budget (false at `403,404`); pattern-count
  statistics of length `~L` for block rivals (signal `lambda^L`,
  exponentially small — replaced by lag-pair statistics in Sec. 4).
* **Recommended next packet.** (i) Independent audit of Sec. 4
  (lag-separation enumeration and mgf colouring) and Sec. 3 (Stirling
  prefactor constants at `L=600`, finite range `410..599`). (ii) The
  `(LOW-D-C1)` residual: decide whether all `<=3`-position frequencies
  determine the spectrum for `(C1)` truths, or exhibit a pair agreeing
  in all of them (then test pattern size `4` with the same method,
  constant `lambda^8/4`). (iii) `(LOW-D)` for unequal lengths via the
  lcm quantisation: either a pair with
  `h_S/gcd` unbounded and `C<<1/h_T^2` (explicit, checked) or a proof
  that singleton-fibre forces `h_S/gcd` bounded against fixed `T`.
  (iv) `F_L` mismatch rivals: a likelihood-aware statistic (e.g.
  `d_{F_L}` with partner-window corrections) removing Lemma 5.4's
  `L^{-2}` loss, or a counterexample rival. (v) `(LOW-ML'-ALG)`:
  `O(nL)` certificate for the P3 `F_L` decoder via its internal
  margins, with (P-sound) over all `|S|<=B`.
* **Branch and commit.** `research/506-s49-r2low3-20261211`, based on
  `origin/optimal-noisy` at `4bd54f36`; Task-1 repairs committed first
  (rebased, signed), this note and verifier committed on the branch
  (signed commits). Not merged; pushed to origin.
