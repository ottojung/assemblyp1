# Low-separation R2 at `L >= 400`: a `gamma`-band extension, the `61/240` boundary, and the close-window certificate problem (#506)

Status: **research note, partial result; independently audited in
`r2-low-distance-audit-506.md` (`031ea8dc`): all seven items PASS, four with
repairs. The core result (B_gamma2 on `dmin >= (8/25)L - 1`, its constants,
the `61/240` boundary, F_L, the (C1) arithmetic, O(nL) work) holds; repairs:
the Clust pruning step needs the exact `q1` tail (or nearest-seed
assignment) and the `R_j <= 2jh` budget, `(gamma - 2theta)L - 1 = 43.8` (not
`>= 44`), one `192` should be `384`, and (LOW-ML) as stated presumes `B` and
needs a tie convention**,
session 49, 2026-12-11, branch
`research/506-s49-r2low-20261211`, base `origin/optimal-noisy` at
`914a27ed`. No Lean formalization, no manuscript or slide change, no
milestone completion. This note does **not** cover all of
`R2`; the exact remaining set is in Sec. 6. Milestone 2 and full
`X8'` remain open.

This note answers the packet on the remaining middle-band truths at
`L >= 400` with `dmin < (7/20)L - 1`, including the family `F_L` and the
`(C1)`-word item. The short answers are:

* **(1) The `Clust` half reaches `gamma = 8/25` without a smaller
  threshold; the `61/240` boundary is in the gap lemma.** With the
  audited leader threshold `k_L = ceil(L/4)` the two-binomial seed
  analysis gives `q1 <= 2^{-L/8}` and `q2 <= 2^{-L/8}` for every
  separation `dmin >= gamma L - 1` with `gamma >= 8/25`. Hence the
  audited `Clust_gamma` decoder of [r2-gamma-band-506.md](r2-gamma-band-506.md)
  extends to the band `gamma >= 8/25` (Theorem 3.1). Smaller thresholds
  lower the capture tail `q1` but leave the same-window tail `q2`
  unchanged (it does not depend on `gamma`); at `gamma = 61/240` the
  audited `t0 = 3` product budget is not closed at `L = 400`, although
  the asymptotic `q1` rate `0.053...` bits still exceeds the
  `h`-exponent `0.04` bits, so for each fixed `gamma > 61/240` there is
  an `L0(gamma)` above which it closes. What fails at `61/240` for the
  *gap* proof is exact: its margin is
  `M(gamma,theta) = (6/5)gamma - (53/20)theta - 1/25`, and
  `theta > 1/10` is needed for the bad-index term. At
  `gamma = 61/240` one has `M(61/240,1/10) = 0`, so no `theta` gives a
  positive margin (Proposition 4.3). At `L = 400` the endpoint inequality
  is stronger: every `gamma <= 31/100` fails for every `theta > 1/10`
  (Proposition 4.4).
* **(2) A new promise-certified branch `B_gamma2` on
  `dmin >= (8/25)L - 1`.** For `theta = 13/125` the generalized gap lemma
  gives `E_S[d_g] - E_g[d_g] >= delta-bar/27 >= L/(27|S|)`
  (Theorem 4.1). Combined with the `Clust` extension and the `B*` guards,
  `B_gamma2` is promise-certified under Definition P on
  `H_low = {S in R2 : L >= 400, dmin(S) >= (8/25)L - 1}`, with
  `C0 = 10^10`, `c_q = 4200000000`,
  `N_q(B,L,u) = ceil(30000 B^4 (u+1)/L)` and worst-case `O(nL)`
  (Theorem 4.2). This adds the sub-band
  `8/25 <= dmin/L < 7/20` to the already audited `B_gamma` band
  `dmin >= (7/20)L - 1`.
* **(3) Below that, the nearest-distance statistic is not the separator;
  the exact-likelihood problem is isolated.** On `F_L` the partner windows
  have distance `2`, the `delta`-sequence has `sum_z delta_z = 1`, and
  every `B*`/`B_gamma`/`B_gamma2` final separation check rejects the
  correct word (Sec. 5.1). The `(C1)` family has `dmin <= L/5`, and
  `LenCert` certifies only its length (Sec. 5.2). At the `N*` scale the
  pairwise likelihood ratio *does* separate every pair: the audited
  two-point bound gives both Bayes errors `<= 2^-u` at `6 N*`
  (Cor. 2.7 of [r2-composite-check-506.md](r2-composite-check-506.md)).
  What is missing is the candidate-only/composite version. The exact open
  statement `(LOW-ML)` is stated in Sec. 5.4; it is tested here on `F_L`
  by exact enumeration at `L = 6,8` and reduced to the `(C1)-word` item at
  its certified length.

Sources read: the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
[r2-length-composite-506.md](r2-length-composite-506.md) with
[r2-length-composite-audit-506.md](r2-length-composite-audit-506.md)
(`B*`, `W_band`, the Sec. 6 repairs);
[r2-residual-band-506.md](r2-residual-band-506.md) with
[r2-residual-band-audit-506.md](r2-residual-band-audit-506.md)
(the decomposition, `F_L`, the `gamma = 7/20` gap lemma, the `61/240`
method boundary, `(C1)-word`);
[r2-gamma-band-506.md](r2-gamma-band-506.md) with
[r2-gamma-band-audit-506.md](r2-gamma-band-audit-506.md)
(`B_gamma`, `Clust_gamma`, the `Bcap = 4000` repair, the three `Clust`
budget-line repairs);
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md)
(Definition P, Definition V, `X8'`, `X5(2)`, `X5(3)`, `X2'(c)`);
[middle-band3-clustering-chernoff-506.md](middle-band3-clustering-chernoff-506.md)
with [middle-band3-audit-506.md](middle-band3-audit-506.md) (`Clust`,
`t0 = 3`, the two-binomial capture law, `nb = u+1`);
[middle-band4-c1-length-506.md](middle-band4-c1-length-506.md) with
[middle-band4-audit-506.md](middle-band4-audit-506.md)
(`LenCert`, `(C1)`, Lemma 6.1);
[r2-composite-check-506.md](r2-composite-check-506.md) with
[r2-composite-check-audit-506.md](r2-composite-check-audit-506.md)
(the two-point bound at `N*`, the oracle Bayes test at `6 N*`);
[regime-r2-promise-check-506.md](regime-r2-promise-check-506.md) with
[regime-r2-promise-check-audit-506.md](regime-r2-promise-check-audit-506.md)
(the score-test refutation, the composite Chernoff gap);
[bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md)
Sec. 7 (`X5(2)`, `c_B = 1/52500`);
[full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md) (`X5(3)`);
[short-read-branch-506.md](short-read-branch-506.md) with
[short-read-branch-audit-506.md](short-read-branch-audit-506.md)
(the finite-`L` Definition-P branch). Where a note and its audit
disagree, the audit's corrected statement is used.

Companion finite verifier:
[`verify_506_r2_low_distance.py`](verify_506_r2_low_distance.py)
(standard library only; exact integer/`Fraction` arithmetic; no Monte
Carlo).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | `Clust_gamma` at threshold `ceil(L/4)` on every `gamma >= 8/25` | **PROVED here** (Theorem 3.1), conditional on the audited `Clust` structure and `X5(2)` |
| 2 | Gap lemma at `gamma = 8/25`, `theta = 13/125`, gap `>= delta-bar/27` | **PROVED here** (Theorem 4.1) |
| 3 | Branch `B_gamma2` promise-certified on `dmin >= (8/25)L - 1` | **PROVED here** (Theorem 4.2), conditional on audited imports |
| 4 | No positive margin at `gamma = 61/240` | **PROVED here** (Proposition 4.3): `M(61/240,1/10)=0` |
| 5 | At `L = 400`, no `theta` for `gamma <= 31/100` | **PROVED here** (Proposition 4.4) |
| 6 | `F_L` is a low-separation `R2` truth; `sum delta = 1`; separation checks reject it | **PROVED here / SOURCE FACT** (Sec. 5.1), finite checks at `L = 27,30,50,400` |
| 7 | `(C1)` family has `dmin <= L/5`; `(C1)` is empty at `L = 400`; word recovery open | **SOURCE FACT** with arithmetic checked (Sec. 5.2) |
| 8 | Pairwise oracle separation at `6 N*` | **SOURCE FACT** ([r2-composite-check-506.md](r2-composite-check-506.md) Cor. 2.7, audited) |
| 9 | Candidate-only `O(nL)` composite test / ML over the class | **OPEN**; exact statement `(LOW-ML)` in Sec. 5.4 |
| 10 | Full `X8'`, all of `R2` | **NOT PROVED**; remaining set in Sec. 6 |

## 1. Setting and imports

Benchmark and scope lock as in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md):
`eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`lambda = 14/15`; `C_506 = C_506(L)` primitive circular words,
`h = |S| >= L >= 2`, singleton own-length `L`-spectrum fibre;
`p_S` the length-`L` window law, `q_S = K^{tensor L} p_S` the read law;
`n` iid uniform-start oriented reads; the estimator gets neither `h`
nor `B`; `t = log2(1/delta)`, integer exponent `u >= 3` in
Definition P.

```
R2(L)          = {S in C_506 : ceil(6L/5) <= |S| < K},
K              = ceil(L sqrt(V^L)),  V = 3307/3136,
dmin(S)        = min_{x != y} Hamming(W_x, W_y),
W_band^(gamma)= {S in R2 : L >= 400, dmin(S) >= gamma L - 1}.
```

`W_band = W_band^(2/5)` and `B_gamma` is the audited branch on
`W_band^(7/20)` ([r2-gamma-band-506.md](r2-gamma-band-506.md)
Theorem 3.2, audit PASS after repairs).

Imported audited facts, used at their stated scopes and not reproved:

* `N*(B,L,2^-u) >= c_B B^4 u/L` for `B > L`, `c_B = 1/52500`
  (`X5(2)`, [bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md) Sec. 7).
* `N*(L,L,2^-u) >= 10^{-8} L(u + ln L)` (`X5(3)`,
  [full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md)).
* Two-point bound: for every pair of distinct rotation classes
  `S,T in C_506` with `|S|,|T| <= B` and `n0 = N*(B,L,2^-u)`,
  `n0 D(q_S,q_T) >= ((u-2) ln 2)/2`; the Bayes test knowing the pair has
  both errors `<= 2^-u` at `6 n0`
  ([r2-composite-check-506.md](r2-composite-check-506.md) Theorem 2.6,
  Cor. 2.7, audited).
* The `Clust_gamma` per-read laws and the `B_gamma` guard/certificate
  architecture, with the three budget-line repairs of the
  [r2-gamma-band-audit-506.md](r2-gamma-band-audit-506.md): first-pass
  `M` uses `q1`, majority uses the second-pass no-misassignment event,
  and the `R_j <= 2jh` concentration is charged.

Source facts about `F_L` and `(C1)` are quoted in Sec. 5 and kept
separate from the proofs here.

## 2. The exact target

Inside `R2`, after the audited branches,

```
W_band^(7/20) = {L >= 400, dmin >= (7/20)L - 1}
```

is covered. The target of this packet is

```
R2_low = {S in R2 : L >= 400, dmin(S) < (7/20)L - 1}.
```

The new branch proved here covers the upper part

```
H_low = {S in R2 : L >= 400, dmin(S) >= (8/25)L - 1}.
```

The remaining set is

```
R2_open = {S in R2 : L >= 400, dmin(S) < (8/25)L - 1}.       (2.1)
```

Since `8/25 = 0.32 < 7/20 = 0.35`, `R2_low = H_low \ W_band^(7/20)
  disjoint-union R2_open` up to the boundary convention
`dmin >= gamma L - 1`. The exact set statement is in Sec. 6.

## 3. Step 1: the `Clust` half extends to `gamma >= 8/25`

### 3.1 Threshold and per-read laws

Let `S in W_band^(gamma)`, `B >= |S|`, `L >= 400`,
`n >= ceil(6144 B^4 (u+1)/L)`, and use `nb = u+1`
blocks of `n_b = floor(n/nb)` reads. Put

```
G = 64,  t0 = 3,  k_L = ceil(L/4),
U = floor((N_A L/192)^(1/4)),  N_A = floor(n_b/2),
m = min(floor(n_b/U), Kguard * 60L).
```

The leader pass, pruning and second pass are those of
`Clust_gamma` in [r2-gamma-band-506.md](r2-gamma-band-506.md) Sec. 2.1.

Fact 3.3 of [middle-band3-clustering-chernoff-506.md](middle-band3-clustering-chernoff-506.md)
(audited A.2.1) gives, for two reads of windows at clean distance `d`,

```
Hamming = Bin(d, 871/900) + Bin(L-d, 29/300).
```

Write `p_s = 29/300`, `p_d = 871/900`, and

```
q1 = max_{x != y} P(Hamming(R_x,R'_y) <= k_L),
q2 = P(Hamming(R_x,R''_x) > k_L).
```

For `x != y`, `d >= gamma L - 1 >= (61/240)L - 1`, and the mixture
mismatch mean `p_s + (d/L)(p_d-p_s)` is decreasing in `d`. The worst
case is therefore `d = (61/240)L - 1` (or the nearest integer), and it
is enough to bound at `d = (61/240)L`.

### 3.2 Capture and duplicate tails

**Lemma 3.1 (seed tails; proved here).** For every `L >= 400` and
every `gamma >= 8/25`,

```
q1 <= 2^{-L/8},        q2 <= 2^{-L/8}.
```

*Proof.* For `q1` use `r = 1/5` and Markov:
`P(S <= k_L) <= r^{-k_L} E[r^S]`. On an agreeing position the factor
is `1-p_s+p_s r = 346/375`; on a differing position it is
`1-p_d+p_d r = 254/1125`. At `k_L <= L/4+1` and `d = (8/25)L`,

```
q1 <= 5^{L/4+1} (346/375)^{(17/25)L}
                         (254/1125)^{(8/25)L}.               (3.1)
```

For `q2` use `r = 3`:

```
q2 <= 3^{-k_L} (1+2p_s)^L <= 3^{-L/4} (179/150)^L.           (3.2)
```

(the second display uses `k_L >= L/4`, so the ceiling only helps).
At `L = 400` all exponents are integers (`(17/25)400 = 272`,
`(8/25)400 = 128`, and `k_L = 100`), so the two comparisons with
`2^{-L/8}` are exact integer comparisons (for (3.1) use `k = 101`,
the `L/4+1` bound); the verifier checks them. For `L > 400`,
(3.1) divided by `2^{-L/8}` is
`5 [5^{1/4}(346/375)^{17/25}(254/1125)^{8/25}2^{1/8}]^L`,
and the bracket is `< 1` because the exact endpoint check is at
`L = 400` and the exponent per additional `L` is `.176... - .125 > 0`
in bits; the fixed factor `5` is absorbed at `L = 400`. For (3.2) the
base exponent is `.141... > .125`, so the inequality holds at every
`L` without an extra factor. `[]`

The exact endpoint check is a finite computation; the all-`L`
statement is the monotonicity argument in the last sentence. (The
verifier checks the rational base inequalities; each factor is
raised to its exact power there, so no floating point is used.)

### 3.2.1 Seed lemma, pruning and majority

The rest of the `Clust_gamma` proof is the one in
[r2-gamma-band-506.md](r2-gamma-band-506.md) Secs. 2.3-2.6 with three
constant changes, all checked here:

* **No seed for `x`.** `E J_x = m/h >= 60L`; `P(J_x < 30L) <= e^{-7.5L}`
  by Chernoff. Conditional on `J_x >= 30L`, the `j`-th read is captured
  with probability at most `min(1,2jhq1) <= 2jhq1`, and
  `h < Kguard <= 2L 2^{L/25+1}`. With `q1 <= 2^{-L/8}`,

  ```
  log2(h q1) <= -L/8 + L/25 + log2(2L) + 1
              = -0.085 L + log2 L + 2.
  ```

  The product over `j <= 30L` is at most
  `(30L)! (2h q1)^{30L}`; by Stirling its log2 is at most
  `30L(log2(60L) - 0.085L + log2 L + 2 - 1/(ln 2)) < 0`
  at `L = 400` and decreasing. In particular it is
  `<= 1/(1000 h)`. The union over `h < Kguard` stays `<= 1/1000`.
* **Extra/duplicate seeds.** `E[extra] <= m q2`, and with
  `m <= Kguard 60L`,
  `log2(m q2) <= L/25 + log2(60L) + 2 - L/8
  = -0.085 L + log2(60L) + 2 <= -10`
  for `L >= 400` (the verifier checks the endpoint `L = 400`; the
  expression decreases). Markov gives `<= 1/1000`.
* **Pruning survivors.** Once a true seed exists, a read of its window is
  assigned elsewhere only on the pairwise misassignment event of the next
  bullet, not on the weaker capture event. Its expected loss is
  `J_x p_ma <= 30L p_ma`, which is `o(1)` by the misassignment bound;
  duplicate/foreign reads can only increase the counter. Hence every true
  counter is at least `30L - o(L) >= 3L` on an event of failure
  `<= 1/1000`, so no true seed is pruned.
* **Misassignment in the second pass.** For a read of `x` and a seed of
  `y != x`, let `Z = dist(R,seed_y) - dist(R,seed_x)`. On agreeing
  positions `Z` contributes `0`; on the `d` differing positions it is
  `+1` with probability `19/20`, `-1` with probability `1/60`, and `0`
  with probability `1/30`. With `s = -1`,
  `E[e^{-Z}] <= (19/20)e^{-1} + e/60 + 1/30 <= 583/1350`
  (using `e in [27/10,28/10]`), so
  `P(Z <= 0) <= (583/1350)^d <= (583/1350)^{(8/25)L}`.
  Union over at most `mh` pairs:
  `log2(mh p_ma) <= (2/25)L + 2 log2 L + O(1) - (8/25)(1.211)L < -10`
  at `L = 400`; hence the second-pass misassignment budget is `1/1000`.
* **Majority.** A surviving cluster has at least `30L` own reads on the
  no-misassignment event. Per position the plurality is wrong with
  probability at most `exp(-(81/200)30L) = exp(-12.15L)`; union over
  `hL` positions is `<= 1/1000` for `L >= 400`.

Six `1/1000` budgets give failure at most `6/1000 < 1/48`
(the verifier checks the integer comparison). This is the `Clust_gamma`
success event at base confidence `t0 = 3`.

### 3.3 The decoder theorem

**Theorem 3.1 (`DEC-gamma` for every `gamma >= 8/25`; proved here).**
Let `gamma >= 8/25`, `S in W_band^(gamma)`, `B >= |S|`, and
`u >= 3`. The block algorithm above recovers the exact window multiset of
`S` (all multiplicities one) with error at most `2^-u`, using
`n >= ceil(6144 B^4 (u+1)/L)` reads and worst-case `O(nL)` word-RAM
work.

*Proof.* `n_b >= 6144 B^4/L - 1 >= 192 B^4/L`, so `U >= B >= h`
(audited ceiling), `m/h >= 60L`, and the seed/majority analysis of
Sec. 3.2.1 succeeds per block with probability at least `1-1/48`.
Strict majority over `nb = u+1` blocks fails with probability at most
`(2 sqrt(1/48))^{u+1} <= 2^-u` (audited aggregation repair, verifier
checks the inequality). Work is `O(m U L) = O(nL)` per block and
`O(nb n_b L) = O(nL)` total (`Bcap` checks as in
[r2-gamma-band-506.md](r2-gamma-band-506.md) Sec. 2.1). `[]`

Theorem 3.1 is stated at `gamma = 8/25`. At `gamma = 61/240` the asymptotic
capture rate still exceeds the `h`-exponent, but the finite `t0 = 3`
product budget is not closed at `L = 400` (Sec. 3.2.1); the gap step below
fails as well.

## 4. The gap lemma and the new branch `B_gamma2`

### 4.1 Generalized gap at `gamma = 8/25`

Fix `L >= 400`, a candidate `g` with simple spectrum, `J = |g| <= Kguard`,
and

```
dmin(g) >= (8/25)L - 1.
```

For a truth `S in C_506`, `S` not a rotation of `g`, keep the notation of
`B*` Sec. 5: `delta_z = dist(w_z, {W_x^g})`, `x(z)` a nearest window,
`delta-bar = (1/h) sum_z delta_z`, `e(w) = E[d_g(Y)]` for a noisy read of
the clean window `w`.

**Theorem 4.1 (gap at `8/25`; proved here).**

```
E_S[d_g] - E_g[d_g] >= delta-bar/27 >= L/(27|S|).
```

*Proof.* Follow [r2-residual-band-506.md](r2-residual-band-506.md)
Sec. 5.1 (itself the `B*` Sec. 5 proof) with

```
gamma = 8/25,   theta = 13/125 = 0.104,
M = (6/5)gamma - (53/20)theta - 1/25 = 171/2500.
```

All inequalities are exact rational comparisons, rechecked in the
verifier:

1. *Uniqueness/increment.* `2 theta = 0.208 < gamma = 0.32`, and
   `(gamma - 2 theta)L - 1 >= 44 > 0` at `L = 400`.
2. *`delta`-sequence.* Lemma 5.1(gamma)(ii) holds by item 1. If some
   `delta_z >= theta L`, then with `P = max delta`,
   `sum delta >= P(P+1)/2 >= L` because
   `(theta L)^2/2 + theta L/2 >= L` at `L = 400` and is increasing.
   Otherwise the nearest window increments and primitivity gives
   `sum delta >= L`, exactly as in the source.
3. *Range of `e(v_x)`.* The Markov-mgf repair of the `B*` audit gives
   `e(v_x) >= L/20 - J L 2^{-(6/5)(gamma L -1)}`; with
   `J <= 4L 2^{L/25+1}`,

   ```
   J L 2^{-(6/5)(gamma L -1)}
     <= 4L^2 2^{-[(6/5)gamma - 2/25]L + 11/5}.
   ```

   At `gamma = 8/25` the coefficient is `38/125`; the endpoint
   `L = 400` is at most `1/100` (exact integer-power check) and the
   ratio is decreasing.
4. *Per-window mean.* For `delta < theta L` the mgf computation gives

   ```
   e(w) >= L/20 + (14/15)delta - eps_L,
   eps_L <= 4L^2 2^{-M L + 11/5} <= 1/50,
   ```

   with the endpoint check at `L = 400`:
   `4*400^2*50*2^{11/5} <= 2^{(171/2500)400}` (integer form after
   raising to the fifth power). For `delta >= theta L`,
   `e(w) >= delta - L/20`.
5. *TV term.* `TV(freq,uniform) <= beta J`, `beta <= delta-bar/(theta L)`,
   and `max e(v_x) - min e(v_x) <= J L 2^{-(6/5)(gamma L -1)}`. Hence

   ```
   TV * range <= delta-bar * (16L^2/theta)
        * 2^{-[(6/5)gamma - 2/25]L + 16/5}
        <= delta-bar/1000,
   ```

   the endpoint at `L = 400` being far inside the bound (exponent
   `38/125`).
6. *Assembly.* Bad indices contribute at least
   `delta_z - L/10 >= (1 - 1/(10 theta))delta_z = delta_z/26`
   (`10 theta = 26/25`). Good differing indices contribute at least
   `(14/15)delta_z - eps_L`. Subtracting the TV term,

   ```
   >= (1/26 - 1/1000) delta-bar
    = (487/13000) delta-bar >= delta-bar/27
   ```

   (`487*27 = 13149 >= 13000`). Lemma 5.1(gamma)(iii) gives
   `delta-bar >= L/h`. `[]`

### 4.2 Branch and promise certification

`B_gamma2` is `B_gamma` with these changes:

```
leader threshold       k_L = ceil(L/4)                (Theorem 3.1)
Bcap constant          30000:  Bcap = max{L, max{b: 30000 b^4 u <= nL}}
m' guard               6000 Bcap^3
final separation       25 * Hamming >= 8L - 25      (integer Sep_{8/25})
gap constant           1/27
N_q(B,L,u)             ceil(30000 B^4 (u+1)/L)
C0                     10^10
c_q                    4200000000
```

All other guards, the per-block A-read clustering, the B-read nearest-majority
distances, the simulated reference reads with bounded-time biased coins,
the integer purity test `S_B - S_sim <= 0` or
`(S_B-S_sim)^2 <= 100 L m'`, the majority over `nb = u+1` blocks and the
`VERIFY_u` field checks are as in [r2-gamma-band-506.md](r2-gamma-band-506.md)
Sec. 3.1, with `Sep_{8/25}` replacing `Sep_{7/20}`.

**Theorem 4.2 (`B_gamma2` under Definition P; proved here, conditional on
the audited imports).** `B_gamma2` is promise-certified with home class

```
H_low = {S in R2 : L >= 400, dmin(S) >= (8/25)L - 1},
```

constants `C0 = 10^10`, `c_q = 4200000000`,
`N_q = ceil(30000 B^4 (u+1)/L)`, and worst-case `O(nL)` word-RAM work.

*Proof.*

*(Guards and scale.)* On `H_low`, `|S| >= 6L/5 > L` and `B > L`. By
`X5(2)`, `N* >= c_B B^4 u/L`, so
`N_q <= 2*30000*B^4(u+1)/L <= 80000 B^4 u/L
<= (80000/c_B) N* = 4200000000 N*` for `u >= 3`
(`(u+1) <= 4u/3`). Under `n >= N_q`, `30000 B^4 u <= nL` (since
`u+1 >= u`), so `B <= Bcap` by the definition. Also `h < K <= Kguard`.

*(P-complete.)* Per block `n_b >= 30000 B^4/L - 1 >= 192 B^4/L`.
Theorem 3.1 gives the exact windows with failure `<= 1/48`; the
deterministic guards pass (`h <= B <= Bcap`, `h <= Kguard`,
`m' >= 6000 Bcap^3/L` by the ceiling chain below); purity fails with
probability at most `3/256` by Bernstein exactly as in
[r2-gamma-band-506.md](r2-gamma-band-506.md) Lemma 3.1 (the range
term is even smaller at `gamma = 8/25`). Total per block
`1/48 + 3/256 < 1/24`; the `u+1`-block majority gives `2^-u`.

*(The `m'` guard at completeness.)* With `U^4 <= N_A L/192`,
`n < nb(n_b+1)`, `nb <= 4u/3` and `n_b+1 <= (101/50)N_A`,

```
Bcap^4 <= nL/(30000u) <= (202/2250000) N_A L,
m' >= n_b/U - 1 >= 6 X',   X' = N_A^{3/4}L^{-1/4},
6000 Bcap^3/L <= 6000(202/2250000)^{3/4} X' <= 6X'
```

(the last exact integer comparison is in the verifier).

*(P-sound.)* Fix any `L >= 2`, `B >= L`, `S in C_506`, `|S| <= B`,
`n >= C0 N*`. For `L < 400` the branch abstains. For `L >= 400`, if a
block returns a `Sep_{8/25}` simple word `g` not a rotation of `S`, then
`|S| <= B <= Bcap` under the promise (`C0 c_B/30000 = 400/63 >= 1`),
so `m' >= 6000 Bcap^3/L >= 6000 |S|^3/L`. Theorem 4.1 gives the gap
`>= delta-bar/27 >= L/(27|S|)`. On the good simulation event
(`<= 1/256`), a purity pass needs a `Dbar` deviation of at least
`delta-bar/54`; Hoeffding gives

```
exp(-2m'(delta-bar/54)^2/L^2)
  <= exp(-m'/(1458|S|^2))
  <= exp(-6000|S|/(1458L))
  <= exp(-6000/1458) <= 1/60,
```

and `1/60 + 1/256 < 1/20`. The majority over `u+1` blocks with
`p < 1/20` fails with probability at most `2^-u` because
`D(1/2||1/20) = (1/2)ln(100/19) >= ln 2` (verifier).

*(Work.)* The `Clust` cost is `O(mUL) = O(nL)`; distances cost
`O(m'JL) <= O(n_b L)` per block; the final `Sep_{8/25}` check costs
`O(J^2L) <= O(nL)` by the `B*` Sec. 7.3 argument with `Bcap^2 <= n`
(from `Bcap^4 <= nL/(30000u) <= n^2`). `[]`

### 4.3 The `61/240` boundary

**Proposition 4.3 (exact boundary; proved here).** For the nearest-distance
assembly of Theorem 4.1 with parameters `(gamma,theta)` the required
conditions are `theta > 1/10`, `theta < gamma/2`, and

```
M(gamma,theta) = (6/5)gamma - (53/20)theta - 1/25 > 0.
```

At `gamma = 61/240`,

```
M(61/240, 1/10) = 0,
```

so no `theta` satisfies all three. For every `gamma > 61/240` some
`theta` does.

*Proof.* `M` is decreasing in `theta`; at `theta` just above `1/10` it is
at most `M(gamma,1/10) = (6/5)gamma - 61/200`, positive exactly when
`gamma > 61/240`. The other conditions hold for `theta` close enough to
`1/10` when `gamma > 61/240`. At the boundary `theta` must be `>1/10`,
which makes `M < 0`. `[]`

This is a statement about the `B*`-type nearest-distance route, not about
the problem. `Clust` is proved here only for `gamma >= 8/25`; at
`61/240` its asymptotic rate is positive but the finite `L = 400` budget
is not closed, so the decoder half is also open there.

**Proposition 4.4 (finite `L = 400` endpoint; proved here).** At
`L = 400`, for every `gamma <= 31/100` and every `theta > 1/10` the
`eps_L` endpoint inequality of Theorem 4.1 fails.

*Proof.* The best case is `theta -> 1/10`, where
`M <= (6/5)gamma - 61/200 <= 67/1000` at `gamma = 31/100`. The endpoint
needs

```
4*400^2*50*2^{11/5} <= 2^{M*400},
```

whose left side exceeds `2^{27.1}` and whose right side is at most
`2^{26.8}` for `M <= 67/1000`. Raising to the fifth power gives the exact
integer comparison used in the verifier. `[]`

Thus the gap route cannot reach the interval immediately above `61/240`
at `L = 400`; the branch `B_gamma2` covers `gamma >= 8/25` uniformly in
`L >= 400`, and for each fixed `gamma > 61/240` the same argument gives a
branch for all sufficiently large `L` (choose `theta` with `M > 0` and
then `L` large enough for the endpoint).

## 5. Step 2: below `61/240`, `F_L`, `(C1)`, and the missing statistic

### 5.1 The family `F_L`

For `L >= 27` let

```
X = A^{L-1}C,  X' = G T A^{L-3}C,  S_L = X X'   (circular, h = 2L).
```

**Source facts** ([r2-residual-band-506.md](r2-residual-band-506.md)
Theorem 4.1, audited): `S_L in C_506`, `S_L in R2` exactly for
`L >= 27`, `dmin(S_L) <= 2` with `Hamming(W_x,W_{x+L}) = 2`, and
`S_L` is not `WinSep(2/5 - 1/L)`. For `L >= 400`, `dmin <= 2` is far
below `(8/25)L - 1`, so `F_L` is in `R2_open`.

**Proposition 5.1 (nearest-distance sequence fails; source fact,
rechecked here).** For candidate `g = S_L` and rival `T = A^{L-1}C`,
the distances `delta_z` from the `T`-windows to the window set of `g`
satisfy

```
delta_1 = 1,   delta_z = 0 (z != 1),   sum_z delta_z = 1.
```

Consequently Lemma 5.1(iii) of the `B*` note (`sum delta >= L`) is false
without `WinSep`, and the gap inequality `delta-bar/4 >= L/(4|S|)` has no
proof by this route. The verifier recomputes the pattern at
`L = 27,30,50` and the partner distance at `L = 400`.

The source also records exact nearest-distance gaps at `L = 6,8`
(`0.131107`, `0.092267`, both `< L/(4|S|) = 1/4`). These are finite
instances outside `L >= 400`; they show the numerical collapse, not a
statement about the `L >= 400` gap.

`B*` is incomplete on `F_L` with probability `1`: it abstains for
`L < 400`, and for `L >= 400` its final `WinSep` check rejects a correct
decoding of a non-`WinSep` truth. The same applies to `B_gamma` and
`B_gamma2`, whose final checks are `Sep_{7/20}` and `Sep_{8/25}`
respectively.

### 5.2 The `(C1)` family

`(C1)` is Definition 1.1 of
[middle-band4-c1-length-506.md](middle-band4-c1-length-506.md) at
`Q = 1`: for `a = ceil(sqrt(33 L b))`, `b = ceil(log2 L)`, every anchor
has at most one start within Hamming radius `24a`.

**Source facts** ([middle-band4-c1-length-506.md](middle-band4-c1-length-506.md)
Theorem 2.1 and Lemma 6.1, audited): for `L >= 2^40`, `(C1)` truths in
`ceil(6L/5) <= h <= min(L^2,K-1)` have their exact length certified by
`LenCert` at `65536 B^4 t/L` reads in `O(nL)` work. There are `(C1)`
truths with `dmin <= L/5` and non-`WinSep` windows. The word is **not**
recovered; `(C1)-word` is the open item.

The arithmetic checked in the verifier:

* at `L = 400`, `24a > L`, hence `(C1)` is empty (an anchor is within
  radius `L` of every start, so the close count is `h > 1`);
* at `L = 2^40`, `24a < L`, `h = ceil(6L/5) <= L^2`, and
  `L/5 < min(7L/20 - 1, 8L/25 - 1)`.

Thus the `(C1)` family is genuinely a low-`dmin` family, but it is only
length-covered by the audited notes, and only at enormous `L`.

### 5.3 What separates at the `N*` scale

The two-point bound of [r2-composite-check-506.md](r2-composite-check-506.md)
Theorem 2.6 says that for **every** pair of distinct rotation classes
`S,T in C_506`, `|S|,|T| <= B`, the affinity divergence at
`n0 = N*(B,L,2^-u)` satisfies
`n0 D(q_S,q_T) >= ((u-2)ln2)/2`; the Bayes test knowing the pair has both
errors `<=2^-u` at `6 n0` (Cor. 2.7). This is the precise sense in which
the pairwise likelihood ratio separates the close partners at the `N*`
scale. It is an **oracle** test: it knows `q_T`.

What is refuted is the candidate-only score statistic: at `L = 2`,
`g = 0011`, `S = 01`, the laws of `s_g = log q_g` under `q_g` and `q_S`
are exactly equal, so no threshold on `s_g` has power
([regime-r2-promise-check-506.md](regime-r2-promise-check-506.md)
Proposition 5.1, audited). The nearest-distance statistic is refuted on
`F_L` by Proposition 5.1. The GLR

```
sup_{S in C_506, |S| <= B} log(q_S/q_g)
```

is the statistically natural composite replacement, but no `O(nL)`
algorithm or second-moment proof for it is supplied here
([regime-r2-promise-check-506.md](regime-r2-promise-check-506.md) Sec. 6.3).

Finite exact check on `F_L` (this note, `L = 6,8`): the read laws
`q_{F_L}` and `q_{A^{L-1}C}` are distinct, witnessed by a read with
different exact rational mass, and their exact KL sums evaluate numerically
to `3.0041` and `2.9903` at `L = 6,8` (the verifier prints the values; the
positivity is exact from `q_S != q_T` and the displayed differing read,
while the decimal is a deterministic floating evaluation of the exact
rational sum, not a Monte Carlo estimate). At `B = 2L` the `N*` scale
`B^4/L` is `16L^3`, so `n KL` is enormous at these instances.

### 5.4 The exact open statement

**Open `(LOW-ML)`.** There are absolute constants `C` and an `O(nL)`
word-RAM branch with the following two properties.

```
(LOW-ML-STAT)  For every L >= 400, B >= L, S in C_506 with |S| <= B,
               u >= 3 and n >= C N*(B,L,2^-u), the maximum-likelihood
               word over C_506(B) is a rotation of S with probability
               at least 1 - 2^-u.

(LOW-ML-ALG)   There is an O(nL) worst-case algorithm that computes such
               an ML word, or an O(nL) certificate that a presented word is
               a global ML maximizer over C_506(B), accepted by a fixed
               VERIFY_u.
```

`(LOW-ML-STAT)` is the statistical half; `(LOW-ML-ALG)` is the
computational half. Together they give a promise-certified branch on all
of `R2` (and on every regime, since the argument is length-blind), hence
would discharge `X8'`; neither is proved here.

Why this is the exact remaining statement for the low-separation set:
`(LOW-ML-STAT)` is exactly what the oracle pairwise bound does **not**
give, because the ML maximizer ranges over the whole class `C_506(B)`,
not over a known pair; and `(LOW-ML-ALG)` is exactly what the `O(nL)`
target forbids us to assume (the GLR over all alternatives). On `F_L`
the statistic is non-degenerate at the population level (`q_{F_L}` is
distinct from every other class law and is the unique maximizer of
`E log q_g`), but its finite-sample analysis and computation are open.
On `(C1)` the length is certified and the word is the open ML object at
that length.

No impossibility is claimed: `(LOW-ML)` is an open sufficient statement,
not a proved necessary one, and the failure of `d_g` is a failure of one
statistic only.

## 6. What is covered, and exactly what is open

The R2 band at `L >= 400` is partitioned as follows.

| Set | Status after this note |
|---|---|
| `dmin >= (2/5)L - 1` (`W_band`) | `B*` promise-certified ([r2-length-composite-506.md](r2-length-composite-506.md), audited with repairs) |
| `(7/20)L - 1 <= dmin < (2/5)L - 1` | `B_gamma` promise-certified ([r2-gamma-band-506.md](r2-gamma-band-506.md), audited with repairs) |
| `(8/25)L - 1 <= dmin < (7/20)L - 1` | **newly promise-certified** by `B_gamma2` (Theorem 4.2) |
| `dmin < (8/25)L - 1` | **OPEN**; this is `R2_open` of (2.1), including all `F_L` at `L >= 400` and the low-separation `(C1)` family |

Within `R2_open`, the audited facts are:

* `F_L`: in `C_506` and `R2`, `dmin <= 2`, nearest-distance fails,
  bounded-defect reconstruction (P3) decodes it at `O_Q(nL)` for fixed
  `Q = 4` as an `h`-correct decoder, but no Definition-P verified form is
  proved;
* `(C1)` at `L >= 2^40`, `h <= L^2`: length certified by `LenCert`,
  word open; `(C1)` is empty at `L = 400`;
* the oracle pair test separates every pair at `6 N*`, the score test is
  refuted, and `(LOW-ML)` is the exact missing candidate-only statement.

No general lower bound is proved or claimed. Every negative statement in
this note is about a named statistic (`d_g`, the score `s_g`, or the
nearest-distance gap route), not about arbitrary algorithms.

## 7. Finite verifier

`python3 docs/research/verify_506_r2_low_distance.py` checks, with exact
integer/`Fraction` arithmetic and no Monte Carlo:

1. the `Clust` endpoint inequalities (3.1), (3.2) at `L = 400`, their
   the `k_L = ceil(L/4)` endpoint and the `gamma = 8/25` exponents;
2. the seed/duplicate/majority arithmetic: `h < Kguard` log bounds,
   `m q2` margin, six `1/1000` budgets, `6/1000 < 1/48`, and the
   majority Chernoff condition;
3. the gap constants at `gamma = 8/25`, `theta = 13/125`: increment and
   uniqueness margins, `P(P+1)/2`, the `eps_L` endpoint in exact
   fifth-power form, the range and TV endpoints, the bad coefficient
   `1/26`, and `(1/26-1/1000) >= 1/27`;
4. the `61/240` identity `M(61/240,1/10)=0` and the `L = 400`
   infeasibility at `gamma = 31/100`;
5. `B_gamma2` constants: `(202/2250000)` ceiling chain,
   `C0 c_B/30000 = 400/63`, `N_q/c_q` arithmetic, `c_q = 4200000000`,
   `(u+1) <= 4u/3`, and the majority inequality;
6. `F_L` at `L = 27,30,50,400`: length `2L`, distinct windows and
   `(L-1)`-mers, `R2` membership, partner distance `2`, and the
   `delta` pattern `sum delta = 1` at the smaller values;
7. exact likelihood separation for `F_L` versus `A^{L-1}C` at `L = 6,8`
   (a differing read, exact rational comparison) with deterministic
   decimal KL values;
8. `(C1)` arithmetic: `24a > L` at `L = 400` (empty), `24a < L` at
   `L = 2^40`, `ceil(6L/5) <= L^2`, and
   `L/5 < min(7L/20 - 1, 8L/25 - 1)`.

Finite checks are evidence for the finite instances and the endpoint
inequalities; the universal statements are the arguments in the text.

## Ledger

* **Question.** At `L >= 400` in `R2`, cover the truths with
  `dmin < (7/20)L - 1` by an `O(nL)` branch (or a small number of
  branches) that is (P-complete) on an exactly stated set and (P-sound) for
  every truth of length `<= B` at `n >= C0 N*`, with `C0` independent of
  `B`, `delta`, `h`; first the sub-band `61/240 < gamma < 7/20`, then
  `gamma <= 61/240` including `F_L` and the `(C1)`-word.
* **Result.** `Clust` extends to every `gamma >= 8/25` with the audited
  threshold `ceil(L/4)` (Theorem 3.1); at `61/240` the asymptotic capture
  rate still exceeds the `h`-exponent, but the `t0 = 3` product budget is
  not closed at `L = 400`. The nearest-distance gap margin is
  `M = (6/5)gamma - (53/20)theta - 1/25`, needs `theta > 1/10`, and
  vanishes at `gamma = 61/240`; at `L = 400` it is negative for every
  `theta` when `gamma <= 31/100`. A new branch `B_gamma2` is promise-certified
  on `dmin >= (8/25)L - 1` with `C0 = 10^10`, `c_q = 4200000000`,
  `N_q = ceil(30000 B^4(u+1)/L)`, `O(nL)` (Theorem 4.2). Below that,
  `F_L` refutes the `delta`-sequence and every final separation check;
  `(C1)` gives only certified length; the oracle pair test separates at
  `6N*`, but the candidate-only/composite ML statement `(LOW-ML)` is open.
* **Epistemic class.** Proved analytical results in Secs. 3-4
  conditional on the audited imports at their repaired scopes; exact finite
  computations in the companion verifier; explicit open statements
  (`(LOW-ML)`, `(C1)-word`, `(G<400)` at `L < 400`). No Lean, no general
  lower bound, no milestone completion.
* **Assumptions.** `#506` scope lock; exactly `eps = 1/20`; Definition
  P/V of composition3 (audited); `Clust` at its repaired scope
  (`t0 = 3`, `nb = u+1`, correct two-binomial capture law); `X5(2)` with
  `c_B = 1/52500`; `X5(3)`; the audited pairwise bound at `6N*`.
* **Evidence.** Proofs in Secs. 3-5; `verify_506_r2_low_distance.py`;
  the audited notes and source facts cited in Sec. 1 and Sec. 5.
* **Failed approaches.** Extending the nearest-distance gap route below
  `61/240` (margin zero at the boundary; endpoint fails at `L=400` for
  `gamma <= 31/100`). Using `d_g` on `F_L` (`sum delta = 1`, final
  separation rejects). Using the candidate-only score `s_g` (exact blind
  pair at `L=2`, audited). Treating `LenCert` as word recovery (it is length
  only). Treating the oracle pair test as an implementable self-check.
* **Recommended next packet.** (i) Prove or refute `(LOW-ML-STAT)` for the
  ML/GLR over `C_506(B)`, starting with `F_L` and the `(C1)` family; (ii)
  `(LOW-ML-ALG)`: an `O(nL)` maximization or certificate for the GLR, or a
  proof that the all-alternative GLR needs the `4^{Bcap}` route; (iii) the
  `61/240 < gamma < 8/25` finite-`L` extension, using the `Clust` rate
  analysis (which survives asymptotically there) and a `gamma`-specific
  gap at larger `L`.
* **Branch and commit.**
  `research/506-s49-r2low-20261211`, based on `origin/optimal-noisy`
  at `914a27ed`; this note and its verifier are committed on that branch.
