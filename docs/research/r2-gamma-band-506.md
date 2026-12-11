# Extending the R2 certified branch from `W_band` to the `gamma = 7/20` band (#506)

Status: **research note, partial result; independently audited in
`r2-gamma-band-audit-506.md` (`360e4e0`): all five items hold after repairs
(the first-pass `M` tail must use `q1`; the majority step needs the
second-pass `M2 = 0` event; the `R_j <= 2jh` budget must be charged; the
`61/240` sentence is inverted as written; the `Bcap` ratio is
`384 C^3 (u/(u+1))^3`), conclusions unchanged**, session 49, 2026-12-11,
branch `research/506-s49-clust735-20261211`, base `origin/optimal-noisy` at
`0e88b67` (which includes [r2-residual-band-506.md](r2-residual-band-506.md)
at `5d915f6` and [r2-residual-band-audit-506.md](r2-residual-band-audit-506.md)
at `595b290`). No Lean formalization, no manuscript claim, no milestone
completion. Milestone 2 and full `X8'` remain open.

This note answers the packet on extending the promise-certified R2 branch
`B*` from `W_band` (`dmin >= 2L/5 - 1`) to
`W_band^(7/20)` (`dmin >= (7/20)L - 1`, `L >= 400`). The short answers:

* **(1) Retuned `Clust` (DEC-gamma): proved here.** The threshold is kept at
  `ceil(L/4)` and the proof is redone with the correct two-binomial capture
  law at clean distance `d >= (7/20)L - 1`. The strong displayed form
  `h q1 <= e^{-0.17L}` of the audited clustering proof is used in exactly two
  places (Sec. 2.5); both need only the weaker bound proved here,
  `ln(hq1) <= -(1543/12000)L + 28/5`, because at base confidence `t0 = 3` the
  seed budget is `2^-3/6`, not `e^{-L^2 t}`. The misassignment mgf at
  `s = -3/2` gives rate `2^{-9L/25 + 8/5}` at `gamma = 7/20` (Sec. 2.4), and
  the aggregation is the audited repair `nb = u+1` blocks (Sec. 2.6). No
  defeating family for the weaker form exists in the audited sense: the
  exact tails at `L = 400` satisfy both seed inequalities with margin
  (Sec. 2.2), and the Chernoff bounds below are uniform in `L >= 400`.
* **(2) Branch `B_gamma`: proved here, conditional on the audited imports at
  their repaired scopes.** `B_gamma` is `B*` with (i) decoder `Clust_gamma`
  (Sec. 2), (ii) final separation check `20*dist >= 7L - 20` in place of
  `5*dist >= 2L - 5`, (iii) `m'`-guard constant `1000`, (iv) length cap
  `Bcap` at constant `4000` (not `1000`; the constant `1000` is infeasible
  for the guard at every scale, Sec. 3.1) with interface soundness constant
  `C0 = 10^9`, and (v) the `gamma = 7/20` gap lemma of the residual note as
  repaired by its audit (`gap >= delta-bar/12`, TV exponent
  `-(19/75)L + 2`, margin `|S| >= 130`). It is promise-certified under
  Definition P on home class `W_band^(7/20)` with
  `N_q(B,L,u) = ceil(6144 B^4 (u+1)/L)`, `c_q = 860160000`, worst-case
  `O(nL)` (Theorem 3.2).
* **(3) New coverage and what remains.** `B_gamma` newly covers exactly
  `{S in R2 : L >= 400, (7/20)L - 1 <= dmin(S) < 2L/5 - 1}` inside
  `R2 \ W_band` (Sec. 4). Still uncovered in `R2 \ W_band`: `A_{<400}`
  (`L < 400`; `(G<400)` open), `B_{>=400}` with `dmin < (7/20)L - 1`
  (including the `(C1)`-word family at `L >= 2^40` and the `F_L` family),
  and the `61/240` gap-route boundary below which the `B*` nearest-distance
  route closes (a method boundary, not an impossibility theorem).

Sources read: the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
[r2-length-composite-506.md](r2-length-composite-506.md) with
[r2-length-composite-audit-506.md](r2-length-composite-audit-506.md)
(`B*`, its Sec. 6 repairs: Markov-mgf Lemma 5.2(a), `(40/21)` factor,
parameters computed once, bounded-time simulation coins, `VERIFY_u` field
checks);
[r2-residual-band-506.md](r2-residual-band-506.md) with
[r2-residual-band-audit-506.md](r2-residual-band-audit-506.md)
(decomposition, `F_L`, `gamma = 7/20` gap lemma with the audit's TV and
`|S| >= 130` repairs, the `Clust` scan finding `k = 85..94` / `89..94`);
[middle-band3-clustering-chernoff-506.md](middle-band3-clustering-chernoff-506.md)
with [middle-band3-audit-506.md](middle-band3-audit-506.md)
(Theorem 3.7 / `Clust` at its repaired scope: correct two-binomial capture
law A.2.1, `q2` rate A.2.2, exponent-chain repairs A.2.3, aggregation repair
F.3 with `nb = u+1`, `t0 = 3`);
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md)
(Definition P, Definition V, `X8'`, `X5(2)` with `c_B = 1/52500`, `X5(3)`,
`X2'(c)`);
[middle-band4-c1-length-506.md](middle-band4-c1-length-506.md) with
[middle-band4-audit-506.md](middle-band4-audit-506.md)
(`LenCert` length-only on `(C1)`, Lemma 6.1 family).
Where a note and its audit disagree, the audit's corrected statement is used.

Companion finite verifier:
[`verify_506_r2_gamma_band.py`](verify_506_r2_gamma_band.py)
(standard library only; exact integer/`Fraction` arithmetic; 286 checks).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | `Clust` seed step at `gamma = 7/20`, threshold `ceil(L/4)`, correct law | **PROVED here** (Sec. 2.2-2.3) + exact checks |
| 2 | Strong form `h q1 <= e^{-0.17L}` needed? | **No**: two displayed uses identified; weaker bound suffices (Sec. 2.5) |
| 3 | Misassignment + majority + aggregation at `gamma = 7/20` | **PROVED here** (Secs. 2.4, 2.6) |
| 4 | Decoder (DEC-gamma) for `W_band^(7/20)`, `O(nL)`, `O(N*)` | **PROVED here** (Theorem 2.1, conditional on audited imports) |
| 5 | `m'` guard `1000` with `Bcap` constant `1000` at larger scale | **REFUTED as stated** (Sec. 3.1): ratio `384^{1/4}1000^{3/4} < 1000` at every scale; repaired with `Bcap` constant `4000`, `C0 = 10^9` |
| 6 | Branch `B_gamma` promise-certified on `W_band^(7/20)` | **PROVED here** (Theorem 3.2), conditional on audited `B*` repairs + gap lemma |
| 7 | Coverage of `R2 \ W_band`; remains | **PROVED here** set algebra (Sec. 4) |

## 1. Setting and imports

Benchmark and scope lock as in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md):
`eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`lambda = 14/15`; `C_506` primitive circular words, `h = |S| >= L >= 2`,
singleton own-length `L`-spectrum fibre; `n` iid uniform-start oriented
reads; estimator gets neither `h` nor `B`; integer exponent `u >= 3`.

```
R2(L)            = {S in C_506 : ceil(6L/5) <= |S| < K},  K = ceil(L sqrt(V^L)), V = 3307/3136
W_band           = {S in R2 : L >= 400, dmin >= 2L/5 - 1}
W_band^(gamma)   = {S in R2 : L >= 400, dmin >= gamma L - 1},  gamma = 7/20
dmin(S)          = min_{x!=y} Hamming(W_x, W_y)
Kguard(L)        = L * 2^{ceil(L/25)} + L     (>= K for L >= 400, B* Lemma 4.2)
```

Imports used at their audited scopes (no new proof of these is claimed):

* `B*` branch architecture, guards, `VERIFY_u` with the Sec. 6 audit repairs,
  `C0 = 10^8` replaced here by `10^9` (Sec. 3.1), `X5(2)` `c_B = 1/52500`,
  `X5(3)`, `X2'(c)` ([composition3-promise-506.md](composition3-promise-506.md),
  [r2-length-composite-506.md](r2-length-composite-506.md)).
* The `gamma = 7/20` gap lemma: for `g` simple with `J <= Kguard`,
  `dmin(g) >= (7/20)L - 1`, `L >= 400`, and `S in C_506` not a rotation of `g`,

  ```
  E_S[d_g] - E_g[d_g] >= delta-bar/12 >= L/(12|S|),
  ```

  with the audit repairs (TV term exponent `-(19/75)L + 2`, coefficient
  `<= 1/1000`; conversion margin needs `|S| >= 130`)
  ([r2-residual-band-506.md](r2-residual-band-506.md) Sec. 5.1-5.2,
  [r2-residual-band-audit-506.md](r2-residual-band-audit-506.md) Secs. 3.1-3.2).
  The constants are rechecked in verifier block H.
* `Clust` budget/ceiling facts (middle-band3 audit Sec. A.1): seed cap gives
  `O(nL)`; `n >= G B^4 t/L` gives `U >= B >= h`; expected reads per window
  `>= 20 L t0` at the parameter choice below.

Log bounds used below (verifier block A): `e in [27/10, 28/10]` by the series
with geometric tail, `ln 2 in [2/3, 7/10]`, and for `cL >= 800`, `L >= 400`,
`ln(cL)/L` is nonincreasing in `L` (since `L ln(1+1/L) <= 1 <= ln(cL)`), with
endpoint values `ln 800 <= 7`, `ln 12000 <= 10`, `ln 24000 <= 11`, `ln 50 <= 4`,
`ln L <= 7L/400`. Hence

```
ln(30L) <= L/40,   ln(60L) <= 11L/400,
ln Kguard <= ln(2L) + (L/25 + 1) ln 2 <= (189/4000) L,
ln h <= (189/4000) L,   ln m <= (299/4000) L,
```

where `ln(2L) <= 7L/400` and `Kguard <= 2L * 2^{L/25+1}`.

## 2. (Q1) Retuned `Clust_gamma` and (DEC-gamma)

### 2.1 Algorithm

`Clust_gamma` is Algorithm 3.1 of middle-band3 with three changes, all inside
the audited budget repairs: the band ceiling `K` is replaced by
`Kguard` (audit A.2.8: an `O(L)`-bit bound `K_hat >= K`), the leader
threshold is the integer `k_L = ceil(L/4)` (create a seed iff the minimum
Hamming distance to existing seeds exceeds `k_L`), and base confidence is
fixed at `t0 = 3` (pruning counter `< 3L`). Precisely, on input
`(Y_1..Y_n, L)` with `G = 64`, `t0 = 3`:

```
U = floor((nL/192)^(1/4))   (U = 0 if nL < 192)
m = min(floor(n/U), Kguard * 60L)   if U >= 1 else 0
leader pass on the first m reads, threshold k_L, at most U seeds
prune seeds with counter < 3L
second pass: reassign all m reads to the least minimizer among survivors;
per-position plurality majority (ties keep the seed letter)
output the majority words with counts
```

On `n >= 192 B^4/L` one has `U >= B >= h` (audited ceiling) and
`E J_x = m/h >= 60L` for every start `x` (audited average-cluster route:
capped case `m/h > 60L` since `Kguard >= K > h`; uncapped case by
`U <= (nL/192)^{1/4}`). Work is `O(mUL) = O(nL)` as in audited Lemma 3.2;
the output has at most `min(U,m)` words.

Per-position laws (Fact 3.3, exact): same window mismatch `29/300`;
different windows at clean distance `d`: mismatch `871/900` on the `d`
differing positions, `29/300` on the rest (audited A.2.1: the capture law is
this two-binomial sum, not `Bin(L, p_avg)`).

Write, at threshold `k_L`,

```
q1 = max_{x!=y} P(Hamming(R_x, R'_y) <= k_L),   q2 = P(Hamming(R_x, R''_x) > k_L).
```

### 2.2 Exact tails at `L = 400` (finite evidence)

At `L = 400`, `k_L = 100`, worst clean distance `d = 139 = (7/20)L - 1`
(verifier block B, exact `Fraction` convolution of the two binomials):

```
q1(d=139,k=100) = 3.80e-36,   h q1 = 6.21e-29  (h = K(400) = 16356417)
q2(k=100) = 1.98e-19,         m q2 = 1.25e-07  (m = Kguard(400)*60*400)
```

so `h q1 <= 1/24000` and `m q2 <= 1/48 = 2^-3/6` both hold at `k = 100`.
(The residual audit's scan `k = 85..94` / `89..94` used the single-binomial
law `Bin(L, p_avg)`, `p_avg = 0.40156`; under the correct two-binomial law
the capture tail is far smaller and `k = 100` is inside the overlap. The
audit's conclusion that the four-point grid does not obstruct is preserved,
with the correct law.) At `k = 100` the strong form fails at `L = 400`
exactly: `h q1 = 6.21e-29 > e^-68` (bracketed in the verifier), while at
`k = 98` it holds. The proof below does not use the strong form.

### 2.3 Chernoff rates, uniform in `L >= 400`

**Capture.** For `0 < r < 1`, `P(S <= k_L) <= r^{-k_L} E[r^S]` with
`S` the two-binomial sum. Take `r = 1/13`. Then
`M_same = 296/325 <= 2^{-1/8}` and `M_diff = 104/975 <= 2^{-16/5}` (exact
integer checks), `13 <= 2^{15/4}`, and the exponent is decreasing in the
clean distance `d`, so the worst case is `d = (7/20)L - 1`. With
`k_L <= L/4 + 1`:

```
q1 <= 2^{-211L/800 + 7}   for all L >= 400.        (verifier block B)
```

Hence `ln q1 <= -(211/1200)L + 49/10` and, with Sec. 1,

```
ln(2 h q1) + ln(30L) <= -(1243/12000)L + 28/5 <= -35  (L >= 400).   (2.1)
```

**Duplicate seeds.** For `r = 3`, `q2 <= 3^{-k_L} (179/150)^L <= 2^{-7L/50}`
(exact integer check `179^200 * 2^28 <= 3^50 * 150^200`). Hence

```
ln(m q2) <= -(223/12000)L <= -7.43 < ln(1/48)   (L >= 400).          (2.2)
```

**Seed lemma (proved here, following audited Lemma 3.4 with the rates
above).** On an event of probability at least `1 - 3/1000`, the leader pass
produces exactly one seed per window and no other seeds. The three failure
budgets are each `<= 1/1000` at `L >= 400`:

* *No seed for `x`.* `J_x ~ Bin(m, 1/h)`, `E J_x >= 60L`, so
  `P(J_x < 30L) <= exp(-7.5L)` (Chernoff); union over `h` gives
  `<= exp(-7L) <= 1/1000`. Conditional on `J_x >= 30L`, the audited
  sequential capture bound gives, for the `j`-th read of `x`,
  capture probability `<= min(1, 2jh q1)`; by (2.1) every factor is `< 1`
  and

  ```
  P(no seed for x) <= prod_{j=1}^{30L} (2j h q1)
                   <= exp(30L * [-(1243/12000)L + 28/5]) <= exp(-2L^2),
  ```

  union over `h` `<= exp(-L^2) <= 1/1000`.
* *Extra/duplicate seeds.* Expected number `<= m q2 <= 1/1000` by (2.2);
  Markov. The cap interaction is ordered as in audit A.2.7: on the
  no-extra-seed event (and `U >= h`) the capped and uncapped passes agree
  until all `h` seeds exist.
* *Pruning survivors.* Let `M` be the total number of first-pass
  misassignments/duplicates after the owner's seed exists; the audited
  pair-union bound gives `E M <= m(h p_ma + q2) <= 2 exp(-7.43)` (Sec. 2.4
  for `p_ma`), so `P(M >= 15L) <= E[M]/(15L) <= 1/1000`. On the complementary
  event every counter is `>= J_x - M_x >= 30L - 15L = 15L >= 3L`, so no true
  seed is pruned (audit A.2.5/A.2.6 inputs `J_x >= 30L`, not `20Lt0`).

### 2.4 Misassignment and majority

**Misassignment (second pass).** For a read `R` of `x` and seeds of `x, y`,
`D = dist(R, seed_y) - dist(R, seed_x)` is a sum of `L` independent
three-point variables. At `s = -3/2`, with `t = e^{3/2} in [44/10, 47/10]`
(from `e in [27/10, 28/10]`), the exact per-position coefficients are
(verifier block E):

```
equal positions:    P(D_i-contrib -1,0,+1) = (827/18000, 8173/9000, 827/18000),
                    mgf <= 1123147/990000 <= 2^{1/5};
differing positions:P(...) = (47953/54000, 2567/27000, 913/54000),
                    mgf <= 1117793/2970000 <= 2^{-7/5}.
```

Worst case `d = (7/20)L - 1` differing positions gives

```
p_ma = P(D <= 0) <= 2^{-9L/25 + 8/5},
ln(m h p_ma) <= -(59/500)L + 28/25 <= -46  (L >= 400),
```

so second-pass misassignment over all `<= mh` pairs is `<= 1/1000`.
(The mgf rate at `gamma = 7/20`, `0.36` bits/position, beats
`ln(mh)/L <= 0.122` nats `= 0.176` bits with margin; at `gamma = 2/5` it is
`0.47` bits. The step does not need the strong capture form.)

**Majority.** A surviving cluster has `>= 30L` reads on the good events.
Per position the plurality is wrong with probability
`<= exp(-2c(1/2-1/20)^2) = exp(-(81/200)c) <= exp(-12.15L)`; union over
`hL` positions `<= exp(-12L) <= 1/1000`.

Summing the six `1/1000` budgets, `Clust_gamma` at base confidence `t0 = 3`
fails with probability `<= 6/1000 < 1/48` (verifier block F).

### 2.5 Exactly where the strong form was used, and why it is not needed

The audited Lemma 3.4(a) display uses `h q1 <= e^{-0.17L}` in two places:
(i) to simplify `min(1, 2jh q1)` to `2jh q1` for `j <= 10Lt0 = 30L`
(`h q1 <= 1/(2j)` suffices), and (ii) to close the product at the displayed
bound `exp(10Lt0(ln(10Lt0) + ln2 - 0.17L)) <= e^{-L^2 t0}`. Neither the
displayed `e^{-L^2 t0}` target nor `1/(2j)` is needed at `t0 = 3`: the
budget (P-complete at base confidence) is total failure `<= 1/48`, i.e.
per-window seed failure `<= 1/(48h)`, i.e. `ln P <= -ln 48 - ln h`, and the
product bound above gives `exp(-2L^2)`. The weaker sufficient condition is
exactly (2.1): `ln(2hq1) + ln(30L) < 0` (so the `min` drops and each factor
is `< 1`) plus the union margin `(ln h)/(30L) = o(1)`. The strong form is
false at `(L, k) = (400, 100)` under the correct law (Sec. 2.2) and is not
used anywhere in Secs. 2.3-2.4 or Sec. 3. This replaces the residual
note's Sec. 5.3 obstruction (which rested on the `Bin(L, p_avg)` law and
the four-point grid) with a uniform proof; no family defeats the weaker
form within `W_band^(7/20)`, because the Chernoff bound is uniform in the
truth (only `dmin >= (7/20)L - 1` and `h < Kguard` are used).

### 2.6 Aggregation and (DEC-gamma)

**Theorem 2.1 (DEC-gamma; proved here given the audited imports).**
Let `S in W_band^(7/20)`, `B >= h`, integer `u >= 3`. There is a
deterministic length-blind estimator (reads split into `nb = u+1` blocks,
`Clust_gamma` per block at `t0 = 3`, least-rotation canonicalization,
strict-majority/Boyer-Moore aggregation) which, for
`n >= 6144 (u+1) B^4 / L`, outputs the exact window multiset of `S` (hence
`h` as the number of clusters and `S` up to rotation by the unique Euler
circuit: `dmin >= (7/20)L - 1 >= 1` gives distinct windows and
`(L-1)`-mers by the Lemma 1.4 argument) with error probability
`<= 2^-u`, in worst-case word-RAM `O(nL)`.

*Proof.* Per block `n_b = floor(n/nb) >= 6144 B^4/L - 1 >= 192 B^4/L`, so
Secs. 2.3-2.4 give exact majorities with failure `<= 1/48` (in fact
`<= 6/1000`). Strict majority of `nb = u+1` independent blocks fails with
probability `<= (2 sqrt(1/48))^{u+1} <= 2^-u` (audited repair F.3:
`(2/sqrt(48))^{u+1} = 2^{-1.79(u+1)}`; verifier block I). Work is Sec. 2.1
per block plus canonicalization as in `B*` Sec. 3.3. `[]`

## 3. (Q2) The branch `B_gamma` under Definition P

### 3.1 Specification (changes from `B*` only)

`B_gamma` takes `(Y_1..Y_n, L, u)`, interface exponent `u >= 3`, internal
`u_int = u+1`, `nb = u+1` blocks, parameters computed once. Guards in order
(`ABSTAIN` on failure), per block as in `B*` Sec. 3.2 with these changes:

1. `L < 400`: `ABSTAIN`. `n < L` or `u > n`: `ABSTAIN`.
2. Length cap (changed constant):
   `Bcap = max{L, max{b : 4000 b^4 u <= nL}}`, `Kguard` as above.
   Every returned `|g| <= Bcap` deterministically; under
   `n >= C0 N*(B,L,2^-u)` with `C0 = 10^9`, `B <= Bcap` since
   `C0 c_B / 4000 = 100/21 >= 1` (Lemma 4.1 argument with `100/21` in place
   of `40/21` for constant `1000`).
3. A reads: `Clust_gamma` (Sec. 2.1) on `N_A = floor(n_b/2)` reads;
   simple-cycle spellings `g_b` via (V1)-(V3) as in `B*`.
4. B reads: `m' = min(floor(n_b/U), n_b - N_A)` fresh reads; guard
   `m' L >= 1000 Bcap^3` (constant `1000`, see Sec. 3.2). Nearest-majority
   distances `d_i`, simulated reference reads from `q_{g_b}` with the
   bounded-time biased coins of the `B*` audit repair, purity test
   `Dbar <= Ehat + 2tau`, `tau = sqrt(25L/m')`, as exact integer test.
5. Strict majority of blocks sharing one canonical `g`; final check
   `Sep_{7/20}(g)`: `20 * Hamming >= 7L - 20` for all distinct window pairs
   (integer form of `dmin >= (7/20)L - 1`), else `ABSTAIN`.
6. `VERIFY_u`: `B*` Sec. 3.4 with `Bcap` at constant `4000`, `m'` guard
   `1000`, and `Sep_{7/20}` in place of `WinSep`; header field checks,
   plurality-as-max-count, saturated arithmetic unchanged.

*Why `Bcap` constant `4000`.* The residual note's Sec. 5.2 plan (guard
`1000` "affordable at a larger completeness scale `C'`") is infeasible with
`Bcap` at constant `1000` at every scale: asymptotically
`m' ~ 2N_A/U` and `Bcap^3/L ~ (2N_AL/1000)^{3/4}/L`, so
`m'/(Bcap^3/L) -> 384^{1/4} * 1000^{3/4}`, and
`(384^{1/4}1000^{3/4})^4 = 384 * 1000^3 < 1000^4` (since `384 < 1000`):
the ratio is `< 1000` independently of the scale constant, because `Bcap`
grows with `n`. With constant `4000` the ratio fourth power is
`384 * 4000^3 >= 1000^4` (verifier block G). The price is only the larger
soundness constant `C0 = 10^9` above.

### 3.2 Per-block lemmas

**Lemma 3.1 (completeness, at `n >= 6144 nb B^4/L`).** Each block succeeds
(exact majorities, all guards, purity pass) with probability
`>= 1 - 1/24`, independently.

*Proof.* `N_A >= 192 B^4/L`, so Theorem 2.1's per-block analysis gives exact
majorities (`J = h`, `g_b` a rotation of `S`) with failure `<= 6/1000`.
Guards: `h in [6L/5, K)`, `B <= Bcap` since
`nL/(4000u) >= 6144 B^4/4000 >= B^4`, `h < K <= Kguard`, and the `m'` guard:
with `X' = N_A^{3/4} L^{-1/4} >= 1`, `m' >= n_b/U - 1 >= 6X'`
(`192^{1/4} >= 37/10`), while
`Bcap^4 <= nL/(4000u) <= (101/150000) N_A L` (using `n < nb(n_b+1)`,
`nb <= 4u/3`, `n_b + 1 <= (101/50)N_A`), so
`1000 Bcap^3/L <= 6X' <= m'` by the exact check
`1000^4 * 101^3 <= 6^4 * 150000^3` (verifier block G). Purity: Bernstein as
in `B*` (`Var <= L+1` from the gamma range term `<= 1/100`, verifier block
H; `tau <= 1/40` from `m' >= 1000L^2`) bounds the three deviation events by
`exp(-8) <= 1/256` each. Total `<= 6/1000 + 3/256 <= 1/24`. `[]`

**Lemma 3.2 (soundness, at `n >= C0 N*`, `C0 = 10^9`).** Conditioned on the
block's A reads, if the guards pass and `g_b` is `Sep_{7/20}`, simple, not a
rotation of the truth `S` (`|S| <= B`), the purity test passes with
probability `<= 1/20`.

*Proof.* `B <= Bcap` (Sec. 3.1), so `m' >= 1000|S|^3/L`. By the imported gap
lemma (Sec. 1), `E_S[d_{g_b}] >= E_g + delta-bar/12` with
`delta-bar >= L/|S|`. The margin `3tau <= delta-bar/24` holds since
`|S| >= L >= 400 >= 130` (`72^2 <= 40*130`). Simulation-side Bernstein
`<= 1/256`. On its complement the test needs a `Dbar` deviation
`>= delta-bar/24`; Hoeffding gives
`exp(-m' delta-bar^2/(288L^2)) <= exp(-m'/(288|S|^2)) <= exp(-1000/288)
<= exp(-10/3) <= 1/22` (using `m'/|S|^2 >= 1000|S|/L >= 1000` and
`e^{10/3} >= 22`). Total `<= 1/22 + 1/256 <= 1/20`. `[]`

Majority amplification as in `B*` Sec. 6 (`D(1/2||1/24) >= ln2`,
`D(1/2||1/20) >= ln2`) gives branch failure `<= 2^-u` both sides.

### 3.3 Theorem

**Theorem 3.2.** `B_gamma` with `VERIFY_u` of Sec. 3.1 is promise-certified
under Definition P with home class `H_q = W_band^(7/20)`,

```
C0 = 10^9,   c_q = 860160000,   N_q(B,L,u) = ceil(6144 B^4 (u+1)/L),
```

and worst-case `O(nL)` word-RAM work (the `B*` Sec. 3.3 accounting with
`Bcap` constant `4000`; the final `Sep_{7/20}` check is `O(J^2 L) <= O(nL)`
by the `B*` Sec. 7.3 argument).

*Proof.* (P-complete): Lemma 3.1 + amplification; `N_q <= c_q N*` by
`X5(2)` (`B > L` on the home class), `(u+1) <= 4u/3`, and the ceil factor
`2` (`16384 * 52500 = 860160000`). (P-sound): Lemma 3.2 + amplification at
`n >= C0 N*`; for `L < 400` the branch abstains. Work as stated. `[]`

This discharges the `W_band^(7/20)` subclass of `X8'`. It does not
discharge `X8'` on `R2 \ W_band^(7/20)`; full `X8'` and milestone 2 remain
open. The uncoupled (COMP)/(O3) items remain as in `B*` Sec. 8 (bypassed
inside the coupled caps, not constructed).

## 4. (Q3) Coverage: what is newly covered, what remains

Set algebra (residual Theorem 2.1 decomposition):

```
W_band = W_band^(2/5)  ⊂  W_band^(7/20)  ⊂  R2,
R2 \ W_band^(7/20) = A_{<400}  ⊔  {L>=400, dmin < (7/20)L - 1}.
```

* **Newly covered by `B_gamma`** (inside `R2 \ W_band`):
  `{S in R2 : L >= 400, (7/20)L - 1 <= dmin(S) < 2L/5 - 1}`.
  On this set `B_gamma` is (P-complete) and (P-sound) by Theorem 3.2;
  `B*` was (P-sound) but (P-complete nowhere) there (its final `WinSep`
  check rejects correct words with `dmin < 2L/5 - 1`).
* **Remains uncovered in `R2 \ W_band`:**
  * `A_{<400}`: all `R2` truths with `L < 400` (decoder ratio by P1 import
    exists; no Definition-P branch; `(G<400)` open). Includes the
    unexhibited-word range `9 <= L <= 26`.
  * `L >= 400`, `dmin < (7/20)L - 1`, subdivided by the gap-route boundary
    `gamma > 61/240` (necessary for the `B*` inequalities
    `theta > 1/10`, `M(gamma,theta) > 0`; residual Sec. 5.4, audited):
    for `61/240 < dmin/L < 7/20` the gap route is not closed but no decoder
    or branch is proved here; for `dmin/L <= 61/240` the `B*` gap route
    closes (method boundary only, not a lower bound). This part contains
    the explicit `F_L` family (`dmin = 2`, Sec. 4 of the residual note,
    where `B*` is incomplete with probability `1` and the
    `delta`-sequence is false) and the `(C1)` Lemma 6.1 family
    (`dmin <= L/5`).
  * `(C1)`-word: genome recovery (not only length) for `(C1)` truths
    (`L >= 2^40`, `h <= L^2` length certified by `LenCert`; word open, and
    any analogue at `400 <= L < 2^40` or `h > L^2` open). Note `(C1)`
    truths with `dmin >= (7/20)L - 1` are already in `W_band^(7/20)`; the
    open word item concerns the low-separation `(C1)` family.

No statement here is a general lower bound: every negative qualifier above
is about the `B*`/`Clust` proof route at its stated scope.

## 5. Finite verifier

`python3 docs/research/verify_506_r2_gamma_band.py` (286 checks, ends
`r2-gamma-band checks passed`) checks, with exact integer/`Fraction`
arithmetic:

1. A: `e` bracket by series + tail, `ln2 in [2/3, 7/10]`, per-position laws,
   `K(400)`, `Kguard(400)`, `K <= Kguard` ingredients, log endpoint bounds,
   `lnKguard/L <= 189/4000` constant.
2. B: capture Chernoff factors at `r = 1/13` (`296/325`, `104/975`, bits
   bound `2^{-211L/800+7}`), exact two-binomial `q1` at `L=400,d=139`,
   `k=90,98,100` (`h q1` values, strong-form bracket at `98`/`100`).
3. C: duplicate-seed Chernoff at `r=3` (`q2 <= 2^{-7L/50}` integer form),
   exact `m q2 <= 1/48` at `k=100`, slope `-223/12000`.
4. D: seed-product algebra (bracket slope/intercept, `exp(-2L^2)` step).
5. E: misassignment coefficients at `s=-3/2`, `t=e^{3/2}` bracket, mgf bit
   bounds `2^{1/5}` / `2^{-7/5}`, net `-9/25`.
6. F: majority constant, six `1/1000` budgets `< 1/48`, `J` concentration.
7. G: branch constants (`Bcap` ratio `384*1000^3 < 1000^4`,
   `1000^4*101^3 <= 6^4*150000^3`, `C0c_B/4000 = 100/21`, `c_q`,
   Bernstein/Hoeffding/margin/majority inequalities).
8. H: imported `gamma = 7/20` gap constants (margin `177/2000`, `eps_L` and
   range endpoints, corrected TV coefficient, gap `>= 1/12`).
9. I: amplification `(2 sqrt(1/48))^{u+1} <= 2^-u`.

Finite checks are evidence for the finite instances and endpoint/rational
inequalities; universal statements (`L >= 400`, all `B, u`) are the arguments
in the text with the stated monotonicity.

## Ledger

* **Question.** (1) Retune `Clust` at `gamma = 7/20` against exact tails,
  choosing `k` in the audit's window, and prove the seed/aggregation steps
  with the weaker tail form actually needed (or show exactly which step
  needs the strong form and give a defeating family). (2) If the seed step
  holds, build (DEC-gamma) for `W_band^(7/20)` and combine with the `B*`
  guards and the `gamma = 7/20` gap lemma into a Definition-P branch with
  explicit `C0, N_q, O(nL)`. (3) State precisely which part of
  `R2 \ W_band` is newly covered and what remains.
* **Result.** (1) `Clust_gamma` proved at threshold `ceil(L/4)` with the
  correct two-binomial law: capture `q1 <= 2^{-211L/800+7}`, duplicate
  `q2 <= 2^{-7L/50}`, misassignment `p_ma <= 2^{-9L/25+8/5}` (Secs. 2.3-2.4).
  The strong form `h q1 <= e^{-0.17L}` is used in the audited display only
  to drop `min(1,.)` and to reach `e^{-L^2t}`; the weaker bound (2.1)
  suffices at `t0 = 3` (Sec. 2.5). Exact `L=400` tails satisfy both seed
  inequalities at `k=100` (the audit's `85..94` window was under the
  single-binomial law). (2) (DEC-gamma) Theorem 2.1; branch `B_gamma`
  Theorem 3.2: promise-certified on `W_band^(7/20)`, `C0 = 10^9`,
  `N_q = ceil(6144 B^4(u+1)/L)`, `c_q = 860160000`, `O(nL)`. One repair to
  the residual plan: guard `1000` with `Bcap` constant `1000` is infeasible
  at every scale (ratio `384^{1/4}1000^{3/4} < 1000`); `Bcap` constant
  `4000` is used instead (Sec. 3.1). (3) Newly covered:
  `L>=400`, `(7/20)L-1 <= dmin < 2L/5-1` in `R2`. Remains: `L<400`,
  `dmin < (7/20)L-1` (incl. `F_L`, `(C1)`-word), gap-route boundary
  `61/240` (Sec. 4). `X8'` full and milestone 2 remain open.
* **Epistemic class.** Proved analytical results in this note (Secs. 2-4)
  conditional on audited imports at their repaired scopes (`B*` with Sec. 6
  repairs, `gamma = 7/20` gap lemma with audit TV/`|S|>=130` repairs,
  `Clust` budget/ceiling facts, `X5(2)`, `X5(3)`, `X2'(c)`); exact finite
  computations (verifier, 286 checks); explicit open statements
  (`(G<400)`, `(C1)`-word, `61/240 < gamma < 7/20` sub-band, uncoupled
  (COMP)/(O3), `9 <= L <= 26` word existence). No Lean, no general lower
  bound, no milestone completion.
* **Assumptions.** `#506` scope lock; `eps = 1/20` exactly; Definition P/V
  of composition3 (audited); `B*` at audited scope with all Sec. 6 repairs;
  residual gap lemma at `theta = 11/100` as repaired; `Clust` repairs of
  middle-band3 audit Sec. A/F (`t0 = 3`, `nb = u+1`, correct capture law).
* **Evidence.** Proofs in Secs. 2-4; `verify_506_r2_gamma_band.py`
  (286 exact checks); audited notes cited at section level in the header.
* **Failed approaches.** Importing `Clust` with the strong
  `e^{-0.17L}` form at `gamma = 0.35` (fails at `(400,100)` under the
  correct law; Sec. 2.5). The residual audit's `Bin(L,p_avg)` capture law
  for exact tails (wrong law per middle-band3 audit A.2.1; correct-law
  tails are smaller at the tested `k`). Guard `1000` with `Bcap` constant
  `1000` at larger scale (ratio `< 1000` at every scale; Sec. 3.1).
  Extending `B*` verbatim (final `WinSep` check rejects correct words;
  `delta`-sequence false, `F_L`). Claiming the `(C1)` length finder
  decodes the word (length only).
* **Recommended next packet.** (i) Independent audit of this note,
  especially Sec. 2.3 seed-product constants and Sec. 3.1 `Bcap4000`
  repair. (ii) The `61/240 < gamma < 7/20` sub-band: gamma-specific
  `theta` gap lemma + capture-rate check at `tau = 1/4` (rate decreases in
  `gamma`; determine the seed threshold). (iii) `(G<400)` certificate
  statistic. (iv) `(C1)`-word recovery at `L >= 2^40`, `h <= L^2`.
* **Branch and commit.** `research/506-s49-clust735-20261211`; this note
  and its verifier are committed on that branch (signed commits in the
  branch history). Not merged.
