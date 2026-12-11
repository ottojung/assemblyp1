# The R2 residual band `R2 \ W_band`: exact decomposition, an explicit family where `B*` fails, a `gamma`-gap lemma, and the bounded-`L` decoder ratio (#506)

Status: **research note, partial result, independently audited** (see
`r2-residual-band-audit-506.md`: the decomposition, the `F_L` family and the
`gamma = 7/20` gap lemma pass, with repairs to the length argument (needs the
`L >= 400` margin), the TV exponent (`-(19/75)L + 2`) and the guard margin
(`|S| >= 130`); the finite `Clust` obstruction at `gamma = 0.35` FAILS as an
obstruction, since the audited seed inequalities hold for `k = 85..94`; the
bounded-`L` result is a decoder ratio only, not a Definition-P branch),
session 49, 2026-12-11, branch `research/506-s49-r2resid-20261211`, base
`origin/optimal-noisy` at `5438375f`. No Lean formalization, no manuscript
claim, no milestone completion. Milestone 2 remains open; `X8'` on the full
band remains open.

This note answers the packet on the residual of the R2 middle band outside
the home class of the promise-certified branch `B*`
([r2-length-composite-506.md](r2-length-composite-506.md), audited in
[r2-length-composite-audit-506.md](r2-length-composite-audit-506.md)).
The short answers are:

* **(1) Exact residual.** `R2 \ W_band` splits into
  `A_{<400}` (all `R2` truths with `L < 400`, `WinSep` or not) and
  `B_{>=400}` (`L >= 400` truths in `R2` failing `WinSep(2/5-1/L)`).
  `R2(L)` is empty for `L <= 8` and nonempty for every `L >= 9`
  (Sec. 2, verifier V1). Both residual parts are nonempty for all large
  `L`: Sec. 4 gives one explicit deterministic family in both, and the
  audited `(C1)` family of [middle-band4-c1-length-506.md](middle-band4-c1-length-506.md)
  Lemma 6.1 gives non-`WinSep` residual truths at every `L >= 2^40`.
  What the audited notes already decode there is tabulated in Sec. 3:
  pointwise everywhere (dense split, exponentially non-competitive),
  competitively only on fixed-`Q` subclasses (bounded defect, sparse lag),
  and length-only on `(C1)` at `L >= 2^40`, `h <= L^2`. `B*` itself is
  (P-sound) on residual truths as rivals but (P-complete) nowhere on the
  residual.
* **(2) No branch is completed on any residual sub-band.** Two of the
  three ingredients of a `B*`-style branch are proved here for narrower
  objects, and the third is shown missing:
  (a) a generalized gap lemma for candidates with window separation
  `dmin >= (7/20)L - 1` at `L >= 400` (Sec. 5.1, proved here verbatim
  adapting the `B*` Sec. 5 proof with `theta = 11/100`, gap constant
  `1/12`), with the exact conversion arithmetic to the `m'`-guard test
  (guard constant `1000` in place of `100`, Sec. 5.2);
  (b) a competitive decoder at `L < 400` by importing the audited dense
  split estimator, with an explicit finite ratio bound (Sec. 6.1,
  proved here given the import);
  (c) the missing halves: no audited clustering proof covers
  `gamma`-separated truths (the imported `Clust` sufficient conditions
  fail at `gamma = 0.35`, `L = 400`, on an exact finite grid, Sec. 5.3),
  and no uniform nearest-distance gap is proved (or true by the `B*`
  route) for close-window candidates or at `L < 400` (Secs. 4.3, 6.2).
* **(3) Where `B*` fails, exactly.** On the explicit family `F_L` of
  Sec. 4 (`L >= 27`, length `2L`, partner windows at distance `2`),
  `B*` is incomplete with probability `1`: for `L < 400` by its abstain
  guard, for `L >= 400` by its final `WinSep` check rejecting the
  correct word. The same family (as candidate `g = F_L`, rival
  `S = A^{L-1}C`) has `sum_z delta_z = 1`, refuting Lemma 5.1(iii) of
  the `B*` note without `WinSep`, and the exact nearest-distance gap at
  `L = 6, 8` is `< L/(4|S|)` (finite exact computation). The `B*`
  gap-proof route itself closes only down to an explicit separation
  threshold: asymptotically `gamma > 61/240` is necessary for its
  inequalities, and on the finite grid at `L = 400` no parameter choice
  works at `gamma <= 0.32` (Sec. 5.4). This is a statement about the
  `B*` proof route, not an impossibility theorem for other statistics.

Sources read: the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
[r2-length-composite-506.md](r2-length-composite-506.md) with
[r2-length-composite-audit-506.md](r2-length-composite-audit-506.md)
(`B*`, `W_band`, `C0 = 10^8`, and the Sec. 6 repairs, applied wherever
`B*` is reused below: the Lemma 5.2(a) Markov-mgf proof in place of the
factor-4 Hoeffding step, the `(40/21)` factor in Lemma 4.1, parameters
computed once, bounded-time simulation coins, and the `VERIFY_u` field
checks);
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (Definition P,
Definition V, `X8'`, `X5(2)`, `X5(3)`, `X2'(c)`);
[middle-band3-clustering-chernoff-506.md](middle-band3-clustering-chernoff-506.md)
with [middle-band3-audit-506.md](middle-band3-audit-506.md)
(Theorem 3.7 / `Clust` at its repaired scope: `t0 = 3`, `nb = u+1`
majority, not the original Lemma 3.8);
[middle-band-certified-branch-506.md](middle-band-certified-branch-506.md)
with [middle-band-certified-audit-506.md](middle-band-certified-audit-506.md)
(score-self-check failures, `(O3)`);
[middle-band4-c1-length-506.md](middle-band4-c1-length-506.md) with
[middle-band4-audit-506.md](middle-band4-audit-506.md) (the fourth-draft
length finder `LenCert` for `(C1)`, Lemma 6.1);
[r2-composite-check-506.md](r2-composite-check-506.md) with
[r2-composite-check-audit-506.md](r2-composite-check-audit-506.md)
(pairwise bound at `6N*`, length-only-cap refutation);
[regime-r2-promise-check-506.md](regime-r2-promise-check-506.md) with
[regime-r2-promise-check-audit-506.md](regime-r2-promise-check-audit-506.md)
(pairwise Chernoff benchmark, exact score refutation at `L = 2`);
[coverage-map-506.md](coverage-map-506.md) (rows P1, P3, P4 and the
uncovered-set witnesses);
[dense-split-certificate-506.md](dense-split-certificate-506.md)
(row P1). Where a note and its audit disagree, the audit's corrected
statement is used.

Companion finite verifier:
[`verify_506_r2_residual.py`](verify_506_r2_residual.py)
(standard library only; exact `Fraction`/integer arithmetic; 1269 checks).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Exact decomposition of `R2 \ W_band`; emptiness for `L <= 8`; both parts nonempty | **PROVED here** (Sec. 2) + finite checks V1 |
| 2 | What audited notes decode on the residual | **SOURCE FACTS** tabulated (Sec. 3) |
| 3 | Explicit family `F_L in R2 \ W_band`, `L >= 27`, `dmin <= 2`, in `C_506` | **PROVED here** (Sec. 4) + finite checks V2 |
| 4 | `B*` (P-complete) fails on `F_L` with probability 1 | **PROVED here** (Sec. 4.2, by the audited `B*` guards) |
| 5 | Lemma 5.1(iii) (`sum delta >= L`) fails without `WinSep`: pair `(F_L, A^{L-1}C)` has `sum delta = 1` | **PROVED here** (Sec. 4.3) + finite checks V2, V3 |
| 6 | Gap lemma for `gamma = 7/20`-separated candidates, `L >= 400`: gap `>= delta-bar/12 >= L/(12|S|)` | **PROVED here** (Sec. 5.1) + finite checks V4 |
| 7 | Conversion to the `m'`-guard purity test at guard constant `1000` | **PROVED here** conditional on a decoder (Sec. 5.2) |
| 8 | `Clust` completeness on the `gamma = 7/20` sub-band | **NOT PROVED**: audited sufficient conditions fail on the exact grid (Sec. 5.3, V6) |
| 9 | Bounded-`L` (`L < 400`) competitive decoder, explicit finite ratio | **PROVED here given import P1** (Sec. 6.1) + finite checks V7 |
| 10 | Promise branch (Definition P) on any residual sub-band; full `X8'` | **NOT PROVED**; missing statements in Sec. 8 |

## 1. Setting

Benchmark and scope lock as in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md):
`eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`lambda = 14/15`; `C_506 = C_506(L)` primitive circular words,
`h = |S| >= L >= 2`, singleton own-length `L`-spectrum fibre;
`q_S` the read law; `n` iid uniform-start oriented reads; estimator
gets neither `h` nor `B`; integer exponent `u >= 3` in Definition P.

```
R2(L)    = {S in C_506 : ceil(6L/5) <= |S| < K},   K = ceil(L sqrt(V^L)), V = 3307/3136
W_band   = {S in R2 : L >= 400, Hamming(W_x,W_y) >= 2L/5 - 1 for all x != y}
```

`B*` ([r2-length-composite-506.md](r2-length-composite-506.md) Sec. 3,
Theorem 7.1, as repaired by its audit Sec. 6) is promise-certified
under Definition P with home class `W_band`, `C0 = 10^8`,
`c_q = 215040000`, `N_q = ceil(1536 B^4 (u+1)/L)`, worst-case `O(nL)`.
The repairs applied below wherever `B*` machinery is reused:
Lemma 5.2(a) proved by the Markov-mgf bound
`P(dist(Y,v') <= dist(Y,v)) <= 2^{-(6/5)(2L/5-1)}` (audit Sec. 2.2),
not by Hoeffding; Lemma 4.1 factor `(40/21)` (audit Sec. 1.1);
block parameters (`U, m', Bcap, Kguard`) computed once (audit
Sec. 3.1); simulated reads generated with bounded-time biased coins
(per-read TV `<= tau/(100L)`, deviations at `0.99 tau`, audit Sec. 3.1);
`VERIFY_u` with exact certificate field lengths checked from the
header, plurality as max-count, saturated header arithmetic, and the
integer `WinSep` form `5*dist >= 2L-5` (audit Secs. 3.2, 3.4);
the `L < 400` abstain guard as part of the branch specification.

## 2. (Q1) The residual, exactly

**Theorem 2.1 (decomposition; proved here).** For every `L >= 2`,

```
R2(L) \ W_band = A_{<400}(L)  disjoint-union  B_{>=400}(L),
A_{<400}(L)    = R2(L)                                  if L < 400,
                 empty                                   if L >= 400,
B_{>=400}(L)   = {S in R2(L) : some x != y with Hamming(W_x,W_y) <= ceil(2L/5-1)-1}
                                                            if L >= 400,
                 empty                                   if L < 400.
```

Moreover the length interval of `R2(L)` is empty iff `L <= 8` and
nonempty for every `L >= 9`. Both residual parts contain explicit
words whenever `L >= 27`: `A_{<400}` for `27 <= L < 400` and
`B_{>=400}` for every `L >= 400` (Sec. 4). For `9 <= L <= 26` the
interval is nonempty but this note exhibits no word in it (the
remark after the proof).

*Proof.* The decomposition is set algebra from the definitions:
`W_band` imposes both `L >= 400` and `WinSep(2/5-1/L)` on top of
`R2`; failure of either condition puts `S` in exactly one part
(`L < 400` decides the part regardless of separation). `R2(L)`
nonempty iff `ceil(6L/5) < K`. For `L >= 9`,
`V^L >= V^9 > (6/5)^2` (exact integer inequality
`25*3307^9 > 36*3136^9`, verifier V8), so
`K >= L*sqrt(V^L) > 6L/5` with `K` integral gives
`K >= ceil(6L/5)+1 > ceil(6L/5)` in all cases. So
`h = ceil(6L/5)` lies in `R2(L)` as an interval; nonemptiness of the
*class* (a primitive singleton-fibre word of that length exists) for
`9 <= L <= 26` is not asserted by interval arithmetic alone — see the
remark below. For `L <= 8`, `K(L) <= ceil(6L/5)` is a finite exact
computation (verifier V1, all `L <= 400`, with the closed forms above
covering `L > 400` for the `>= 9` direction and `2L < K` below).
`2L < K` iff `L >= 27`: `V^{27} > 4` (exact, V8) gives it for all
`L >= 27` by monotonicity, and V1 checks `L <= 26` directly. `[]`

Remark (honesty about `9 <= L <= 26`). Interval nonemptiness gives an
integer `h`, not a word. The decomposition theorem is about the sets
as defined; whether `R2(L)` (as a set of words) is nonempty for
`9 <= L <= 26` is a finite question this note does not settle, and no
conclusion below depends on it. The explicit family of Sec. 4 starts
at `L = 27` because it needs `2L < K`.

Disjointness from the other audited regimes (source facts): the
near-full rows P6–P10 live in `5h < 6L`, disjoint from `R2`
(`h >= 6L/5`); the marker row P14 lives in `3h < 4L`; the dense rows
P15–P17 need `h >= K` or `h >= 64K`, disjoint from `R2` (`h < K`).
So on `A_{<400}` and `B_{>=400}` the only competitive audited
decoders not confined to those disjoint regimes are P3/P4 (fixed-`Q`
subclasses) and, at `L >= 2^40`, length narrowing on `(C1)`.

## 3. What the audited notes already decode on the residual

All rows are at `eps = 1/20`. "Verified" means a `VERIFY_u` certificate
in the sense of Definition V with a proved (P-sound) clause; by
[composition3-promise-506.md](composition3-promise-506.md) Sec. 6.4 and
the `B*` audit Sec. 5, no row except `B*` supplies one.

| Decoder | Scope intersecting the residual | Sample / runtime | Status on residual |
|---|---|---|---|
| P1 dense split ([dense-split-certificate-506.md](dense-split-certificate-506.md) Eq. (1), audited review PASS) | every truth, any `h >= L` | `C[4^L + t(h^4 U V^{L-1} + h^3 V^L)]`, `O(nL+L)` all-input | pointwise everywhere; ratio to `N*` exponential in `L` in general (Sec. 6.1 bounds it for `L < 400`); no Definition-P certificate |
| P3 bounded defect ([bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md), audited) | `h` arbitrary; `<= Q` non-background positions | `C_Q h^4 t/L`, `O_Q(nL+L)` all-input | `h`-correct on the subclass at the `B>L` competitive scale for each fixed `Q`; no verified form; for every fixed `Q` there are residual truths outside it ([coverage-map-506.md](coverage-map-506.md) Sec. 4.2(b): explicit `L=30,h=60` witness outside P3/P4/`(C*)` at `Q<=6`, and the fixed-`Q` growth argument) |
| P4 sparse lag (same source, audited) | some `p <= min(P,L-1)` with `D_p(S) <= Q` | `C_{P,Q} h^4 t/L`, `O_{P,Q}(nL+L)` | as P3, fixed `P,Q` |
| `LenCert` `(C1)` ([middle-band4-c1-length-506.md](middle-band4-c1-length-506.md) Theorem 2.1, audited PASS) | residual truths satisfying `(C1)` (`Q=1`), `L >= 2^40`, `ceil(6L/5) <= h <= min(L^2,K-1)` | `65536 B^4 t/L`, `O(nL)` | **length only**: outputs `h`, does not recover the word (note Sec. 7); no certificate. Its class strictly contains non-`WinSep` residual truths (Lemma 6.1, audited PASS: `Hamming(W_0,W_1) <= L/5 < 2L/5-1`) |
| `B*` ([r2-length-composite-506.md](r2-length-composite-506.md) Thm 7.1, audited PASS with repairs) | home class `W_band` only | `1536 B^4(u+1)/L`, `O(nL)` | on the residual: (P-sound) holds (audit Sec. 4.2: every `S` with `|S| <= B`), (P-complete) fails by construction (Sec. 4.2 below) |
| P12/P13 filtered spectrum / all lengths | `(C)` / `(C*)` subclasses | competitive scales | **unaudited context only** (coverage rows U); not relied on below |

Two consequences often misread: (i) `B*` being (P-sound) on residual
truths does not decode them — soundness bounds wrong *verified*
returns, and on the residual `B*` abstains; (ii) `(C1)` length
narrowing does not decode the word — the `(C1)`/(A) genome-recovery
step in the band is exactly the open `(O1)/(O2)` extension recorded in
[middle-band4-c1-length-506.md](middle-band4-c1-length-506.md) Sec. 7.

## 4. (Q3, completeness half) An explicit residual family where `B*` fails

### 4.1 The family `F_L`

Fix `L >= 27`. Over `{A,C,G,T}` let

```
X = A^{L-1} C,   X' = G T A^{L-3} C,   S_L = X X'   (cyclic, length h = 2L).
```

**Theorem 4.1 (proved here).** For every `L >= 27` (in fact every
`L >= 9` for (i)–(iv)):
(i) all `2L` cyclic `(L-1)`-mers of `S_L` are distinct;
(ii) all `2L` cyclic `L`-windows are distinct;
(iii) `S_L` is primitive with singleton own-length `L`-spectrum fibre,
i.e. `S_L in C_506`;
(iv) `Hamming(W_x, W_{x+L}) = 2` for every `x`, so
`dmin(S_L) <= 2 < 2L/5 - 1` (`L >= 9`): `S_L` fails `WinSep`;
(v) `S_L in R2(L)` iff `2L < K(L)`, which holds iff `L >= 27`
(Sec. 2). Hence `F_L = {S_L}` lies in `A_{<400}` for `27 <= L < 400`
and in `B_{>=400}` for `L >= 400`, with `gamma(S_L) <= 2/L`.

*Proof.* Positions mod `2L`: `C` at `L-1` and `2L-1`, `G` at `L`,
`T` at `L+1`, all other letters `A`.
(i) An `(L-1)`-mer at start `s` is determined by its marker pattern:
if it contains `G` at offset `g`, then `s = L - g (mod 2L)`;
else if it contains `T`, that `T` is at position `L+1` and a short
check shows the only `T`-without-`G` window is `s = L+1` (for
`s <= L` a window containing position `L+1` also contains `L`;
for `s >= L+2` it does not reach `L+1` without wrapping past `L`);
else if it contains `C`: the `C`-only windows are `s = 1`
(`A^{L-2}C`, `C` at offset `L-2`) and `s = 2L-1-c` for `C` at offset
`c <= L-3` (the `C_2` windows in the second copy; the would-be
`C_2` window with `c = L-2` is `s = L+1`, already excluded since it
contains `T`); else it is all-`A`, which forces `s = 0` (the `A`-runs
have lengths `L-1` and `L-3`, and only the first contains a length
`L-1` all-`A` window). Each branch recovers `s`, so starts give
distinct mers.
(ii) An `L`-window's prefix of length `L-1` is an `(L-1)`-mer.
(iii) Distinct `(L-1)`-mers make the spectrum graph in/out-degree
one at every vertex; `S_L` is a closed walk using every edge, so the
graph is one directed cycle and its Euler circuit is unique up to
rotation (the argument of middle-band3 Lemma 1.4). A period would
repeat an `(L-1)`-mer, so `S_L` is primitive.
(iv) `S_{i+L} = S_i` except for the pairs `(0,L)` and `(1,L+1)`,
where the letters are `(A,G)` and `(A,T)`. A length-`L` window meets
each residue mod `L` exactly once, so `W_{x+L}` differs from `W_x`
in exactly the two coordinates hitting those pairs.
(v) is Sec. 2. `[]`

Finite checks (V2): distinctness, partner distance `2`, and
primitivity at `L = 9, 27, 30, 50` by full pairwise computation, and
at `L = 400` by hashing plus distance-1 neighbour generation
(no distance-1 pair exists there, so `dmin = 2` at the tested values;
the proof above needs only `dmin <= 2`).

### 4.2 `B*` is incomplete on `F_L` with probability 1

`B*` abstains deterministically for `L < 400` (guard 1, Sec. 3.1 of
the `B*` note). For `L >= 400` its final step requires `WinSep(g)`
for the returned word; `WinSep` is rotation-invariant and `S_L`
fails it by Theorem 4.1(iv), so even a block that decoded `S_L`
exactly is rejected. Hence on `S_L`, for every `n, u`,
`Pr[B* returns a verified rotation of S_L] = 0`. This is the exact
point of failure: the home-class restriction is load-bearing, not a
proof gap. (The audited middle-band4 Lemma 6.1 family gives the same
conclusion at `L >= 2^40` with `dmin <= L/5` and additionally is
`(C1)`, where length is known but the word is not recovered; `F_L`
needs no length finder and works at every `27 <= L`.)

### 4.3 The gap lemma's `delta`-sequence fails without `WinSep`

Take candidate `g = S_L` (simple spectrum, `J = 2L`, not `WinSep`)
and rival truth `T = X = A^{L-1}C` (length `L`; `T in C_506` by the
same distinct-`(L-1)`-mer argument: its mers are
`A^{L-1}, A^{L-2}C, ..., CA^{L-2}`). Let `delta_z` be the distance
from the `z`-th window of `T` to the window set of `g`, as in
`B*` Sec. 5.

**Proposition 4.2 (proved here).** `delta_1 = 1` and `delta_z = 0`
for all `z != 1`; hence `sum_z delta_z = 1 < L` and
`delta-bar = 1/L`.

*Proof.* `T`-windows have letters only in `{A,C}`. Windows of `g`
containing `G` or `T` are exactly the starts `s in [1, L+1]`
(length-`L` intervals meeting position `L` or `L+1`); starts
`s = 0` and `s = L+z` (`2 <= z <= L-1`) give windows
`A^{L-1-z} C A^z`, i.e. exactly the `T`-windows `z' = 0, 2, ..., L-1`.
The remaining `T`-window `z = 1` (`A^{L-2}CA`) occurs nowhere in
`g`, and the `g`-window at `s = 1` (`A^{L-2}CG`) is at distance
`1`. `[]`

Consequences. Lemma 5.1(iii) of the `B*` note (`sum delta >= L`) is
false for this pair: its proof uses the increment property
Lemma 5.1(ii), which needs `WinSep` (here the nearest window jumps
between the two copies). Theorem 5.4's conclusion
`gap >= L/(4|S|)` also fails in the `WinSep`-free reading: exact
enumeration at `L = 6, 8` (verifier V3, all `4^L` reads as exact
`Fraction`s, the same statistic `d_g`) gives gaps `0.1311` and
`0.0923`, both `< L/(4|S|) = 1/4`. Whether the actual gap at
`L >= 400` for this pair is positive, zero, or negative is **not**
proved here and is not needed: what is proved is that the `B*`
lower-bound route (`gap >= delta-bar/4 >= L/(4|S|)`) collapses,
because its first inequality's hypotheses fail and its conclusion
is false at finite `L`. Any residual branch needs a new separation
lemma (or a different statistic) for close-window candidates;
Sec. 5.4 computes exactly how far the present route can be pushed.

## 5. (Q2, soundness half) The `gamma`-separated sub-band: gap proved, decoder missing

Fix `gamma = 7/20`, `theta = 11/100`, `L >= 400`. Let
`W_band^{(gamma)}` be the truths in `R2` with `L >= 400` and
`dmin := min_{x!=y} Hamming(W_x,W_y) >= gamma*L - 1`. Then
`W_band = W_band^{(2/5)} subset W_band^{(gamma)} subset R2`, and
`F_L` (Sec. 4) and the audited `(C1)` Lemma 6.1 family
(`dmin <= L/5`) lie strictly below it. This section proves the
`B*` gap lemma at `gamma = 7/20` and shows the decoder half does
not follow.

### 5.1 The generalized gap lemma (proved here)

**Theorem 5.1.** Let `g` have simple spectrum, `J = |g| <= Kguard(L)`
(`Kguard` as in `B*` Sec. 3.1), `L >= 400`, and
`dmin(g) >= (7/20)L - 1`. Let `S in C_506` not be a rotation of
`g`, `delta_z, delta-bar` as in `B*` Sec. 5. Then

```
E_S[d_g] - E_g[d_g] >= delta-bar/12 >= L/(12|S|).
```

*Proof.* Adapt `B*` Sec. 5 with threshold `theta*L` in place of
`7L/50`, using the audit's mgf proof of Lemma 5.2(a). All constants
below are exact `Fraction` checks in verifier V4.

Lemma 5.1(gamma): (i) holds verbatim. (ii): if
`delta_z, delta_{z+1} < theta*L`, the nearest window is unique
(other windows are at distance `>= gamma*L-1-delta_z > delta_z`
since `2*theta = 0.22 < 0.35` and `L*(gamma-2*theta) = 52 > 1` at
`L = 400`), and `x(z+1) = x(z)+1` (else two distinct windows of
`g` are at distance `< 2*theta*L+1 < gamma*L-1`). (iii):
`sum delta >= L`: if some `delta >= theta*L`, the Lipschitz path
gives `sum >= P(P+1)/2 >= L` (`theta^2*L + theta >= 2` at
`L = 400`, monotone); else the coordinate sum is
`L * #{j : S_j != g_{x0+j}} >= L` by primitivity as in `B*`.
Lemma 5.2(gamma)(a): `e(v_x) <= L/20` and
`e(v_x) >= L/20 - J*L*2^{-(6/5)(gamma*L-1)}` by the audit's
Markov-mgf bound with `D' >= gamma*L-1`; the range term is
`<= 4L^2 2^{-(19/50)L+11/5} <= 1/100` at `L >= 400` (endpoint
`L = 400` plus monotone ratio, V4) using
`J <= 4L 2^{L/25+1}` (from `J <= Kguard`, `B*` Lemma 4.2 arg.).
Lemma 5.2(gamma)(b): with `delta < theta*L`, the per-window mgf
exponent is at most `-(6/5)(gamma*L-1) + (53/20)*delta`
(the audited type-factor computation, worst case `n_{10} = delta`),
i.e. `-(257/2000)L + 6/5`; summing over `J` windows,
`eps_L <= 4L^2 2^{-(177/2000)L+11/5} <= 1/50` at `L >= 400`
(endpoint exponent `-166/5` at `400`, integer form
`(4*400^2*50)^5 <= 2^166`, monotone ratio
`((L+1)/L)^2 2^{-177/2000} <= 1`, V4).
Lemma 5.2(c) is verbatim. Lemma 5.3 (TV) is verbatim with
`beta <= delta-bar/(theta*L)`. Assembly as in `B*` Theorem 5.4:
bad indices (`delta >= theta*L`) contribute
`>= delta_z - L/10 >= (1 - 1/(10*theta)) delta_z = delta_z/11`
(`theta = 11/100`); good differing indices contribute
`>= (14/15)delta_z - eps_L`; the frequency term is at most
`delta-bar * (16L^2/theta) 2^{-(17/50)L+16/5} <= delta-bar/1000`
at `L >= 400` (V4). Total `>= (1/11 - 1/1000) delta-bar
= (989/11000) delta-bar >= delta-bar/12`. `[]`

### 5.2 Conversion to the purity test (proved here, conditional)

With the `B*` guards (`Bcap` at interface `u` with the corrected
`(40/21)` factor, so `B <= Bcap` under `n >= 10^8 N*`; parameters
computed once; bounded-time simulation coins with deviations at
`0.99*tau` per the audit Sec. 3.1 repair), the per-block soundness
argument of `B*` Lemma 6.2 goes through at `gamma = 7/20` with
two constant changes, both checked in V4: the `m'` guard constant
`100` becomes `1000` (the Hoeffding exponent becomes
`m'/(288|S|^2) >= 1000/288 >= 10/3`, using `e^{10/3} >= 22` via
`e >= 27/10`; with guard `100` it would be only `25/72 < 1`), and
the margin condition `3*tau <= delta-bar/24` holds since
`|S| >= L >= 400 >= 13`. The `1000` guard is affordable at a
completeness scale `N_q' = C' B^4 (u+1)/L` with a larger absolute
`C'` (the `m'`-guard chain of `B*` Lemma 6.1 is monotone in the
scale constant), still `<= c_q' N*` for a larger `c_q'` — *provided
a decoder exists*. No decoder is supplied: Theorem 5.1 is a
candidate-only separation lemma, exactly the role of `B*` Sec. 5.

### 5.3 The decoder half is missing (finite exact obstruction to the imported proof)

`Clust` (middle-band3 Theorem 3.7, audited PASS with repairs) is
proved only on `W_band`: its Lemma 3.4 seed-separation step uses
`d >= 2L/5 - 1` to get `q1 <= e^{-0.2L}` at threshold `L/4`, beating
`ln h` and `ln m` terms with `h < K`. At `gamma = 7/20` the
per-position mismatch probability of two reads of distinct windows
at distance `d = gamma*L` is
`p_diff = (1-gamma)(29/300) + gamma(871/900) = 0.4016` at any `L`,
and the audited sufficient conditions
(a) `h*q1 <= 1/(2j)` for `j <= 10Lt` (here `t0 = 3`: `<= 1/24000`)
and (b) `m*q2 << 1` (here `m <= K*ceil(60L)`) cannot both hold at
`L = 400` for any threshold `tau in {3/20, 1/5, 1/4, 3/10}`:
exact binomial tails (verifier V6) give

```
tau=0.15: h*q1 = 8.6e-21 (a holds),  m*q2 = 1.1e8  (b fails)
tau=0.20: h*q1 = 9.7e-11 (a holds),  m*q2 = 58.9   (b fails)
tau=0.25: h*q1 = 2.2e-03 (a fails),  m*q2 = 7.8e-08 (b holds)
tau=0.30: h*q1 = 2.6e+02 (a fails),  m*q2 = 5.4e-19 (b holds)
```

with `h = K(400) = 16356417`. This refutes the *imported proof* on
this grid (the audited inequalities are sufficient, not necessary);
it does not prove no `gamma`-decoder exists. The missing statement
is recorded as (DEC-gamma) in Sec. 8. Note the failure is at the
seed-capture step, not misassignment (Lemma 3.5's mgf rate at
`gamma = 0.35` still beats `ln(mh)` comfortably) and not majority
recovery.

### 5.4 How far the `B*` gap route goes (method boundary)

For general `gamma`, the route above needs a `theta` with
(i) `theta > 1/10` (bad-index coefficient `1 - 1/(10*theta) > 0`),
(ii) `theta < gamma/2` (uniqueness/increment), and
(iii) margin `M(gamma,theta) := (6/5)gamma - (53/20)theta - 1/25 > 0`
(the `eps_L` bound must beat the `J <= 4L2^{L/25+1}` factor
asymptotically). (i)+(iii) force
`(6/5)gamma > (53/200) + (1/25) = 61/200`, i.e.

```
gamma > 61/240 = 0.25416...
```

necessary for this proof route (proved algebra). At finite
`L = 400` the endpoint condition is stronger: on the grid
`theta in {0.105, 0.110, ..., 0.155}` (verifier V5, exact
comparisons) no `theta` is feasible for `gamma <= 0.32`, while
`(gamma, theta) = (0.35, 0.11)` and the original `(0.40, 0.14)`
are feasible. Below the threshold the mgf bound on
`P(dist(Y,v') <= dist(Y,v))` summed over `J <= Kguard` windows
does not decay, `eps_L` is not `o(1)`, and the assembly collapses;
`F_L` (Sec. 4.3) shows the collapse is real for the
`delta`-sequence, not only for the bound. This is a boundary of
the `B*` method (nearest-distance statistic with
simulated reference), **not** a lower bound against other
statistics or algorithms.

## 6. (Q2, bounded `L`) `L < 400`: decoder yes (finite ratio), certificate no

### 6.1 The decoder half (proved here given the P1 import)

For `L < 400` the dense-split estimator P1
([dense-split-certificate-506.md](dense-split-certificate-506.md)
Eq. (1), audited) has sample bound, for truth length `G`,
`n >= C_P1 [4^L + t (G^4 U V^{L-1} + G^3 V^L)]` with
`U = 59/3136`, at `O(nL+L)` all-input work. Since the bracket is
increasing in `G`, the uniform bound over `G <= B` is
`N_q(B,L,u) = C_P1 [4^L + u (B^4 U V^{L-1} + B^3 V^L)]`
(`t = u`). For home truths in `R2`, `B >= h >= ceil(6L/5) > L`, so
`X5(2)` (`N* >= c_B B^4 u/L`, `c_B = 1/52500`) applies and

```
N_q / N* <= (C_P1/c_B) * [ 4^L L/(3*hmin^4) + L U V^{L-1} + V^L ],
hmin = ceil(6L/5),  u >= 3,  B >= L.
```

The bracket is a computable exact `Fraction` for each `L < 400`;
its maximum over `2 <= L <= 399` is attained at `L = 399`
(verifier V7, exact comparisons; value has a 5435-bit numerator).
Hence there is an absolute (huge) `c_q = (C_P1/c_B) * max_L bracket(L)`
with `N_q <= c_q N*` uniformly for residual home truths with
`L < 400`, and the runtime is `O(nL)`. **Caveat:** `C_P1` is the
absolute constant of the imported dense-split proof ("sufficiently
large" there); the ratio is explicit *modulo that imported
constant*, and the bracket max is explicit. This closes the
(decoder, scale, runtime) half for `A_{<400}`. It does not close
Definition P.

### 6.2 The certificate half is missing at bounded `L`

`B*` abstains for `L < 400` by design (its constants — `eps_L`
endpoint at `400`, the `t0 <= 0.02L/ln2` range, `|S| >= 144` —
do not extend uniformly below `400`). Three obstacles, in order:

1. **The nearest-distance gap route already fails at `27 <= L < 400`.**
   `F_L` lives there too, with `sum_z delta_z = 1` against rival
   `A^{L-1}C` (Proposition 4.2, all `L >= 27`). Boundedness of `L`
   does not repair a false lemma.
2. **Finiteness of the candidate set does not give a uniform gap.**
   For fixed `L < 400` the residual candidate set is finite
   (`h < K(L)`), but (P-sound) quantifies over rivals of length up
   to `B` with `B` unbounded as `n` grows (`B <= Bcap(n)`). A
   uniform bound `inf_S |S| * (E_S[d_g] - E_g[d_g]) >= c > 0` over
   all rivals is exactly what would be needed (statement (G<400)
   in Sec. 8); the audited obstruction family (Theorem 3.3' of
   composition3: simple `g` has rivals `S_k`, `|S_k| -> infinity`,
   with `||q_{S_k} - q_g||_1 <= 2l/h_k`) shows the gap is
   `O(1/|S|)` along that family, so no better order is available,
   and positivity of the infimum is not proved by compactness
   (the rival set is infinite with accumulation at `q_g`).
3. **Restricted-class ML is not (P-sound).** For bounded `L` one
   might run exact ML over the finite home list (per-read cost a
   finite constant depending on `L <= 399`, hence formally
   `O(nL)`). But under a long rival `S_k` with `q_{S_k} -> q_T`
   for a home truth `T` (Theorem 3.3' family at the bounded `L`),
   list-ML returns `T` with probability tending to `1` at the
   promise scale `n >= C0 N*(B)`, `B >= |S_k|`: a verified wrong
   return. Including all lengths `<= Bcap(n)` in the list costs
   `4^{Bcap}` evaluations, not `O(nL)` (composite-check Sec. 4.3,
   audited upper bound). So bounded-`L` ML does not give the
   certificate either. (This paragraph is the Theorem 3.3'
   mechanism applied to the restricted list; it is an argument
   sketch at the stated scope, labelled as such.)

Hence for `A_{<400}`: decoder (P-complete candidate) **yes** by
import + Sec. 6.1; promise branch **no** — the missing piece is a
certificate statistic with a uniform gap at bounded `L`, or a
finite-checkable proof of (G<400) for a statistic other than
`d_g` (the score statistic `s_g` is already refuted as a uniform
route at `L = 2` by the exact `(0011, 01)` pair, audited;
whether a bounded-`L` variant with `L`-dependent constants works
is open and is not settled by that refutation, which is at
`L = 2`).

## 7. Synthesis

| Residual sub-band | Decoder at `O(N*)`, `O(nL)` | Certificate / gap | Promise branch |
|---|---|---|---|
| `A_{<400}`, `27 <= L < 400` | **yes** (P1 import + Sec. 6.1 finite ratio) | **no**: `d_g` gap route false (`F_L`); (G<400) open | **no** |
| `B_{>=400}`, `dmin >= (7/20)L-1` | **no**: `Clust` import fails (Sec. 5.3 finite grid); (DEC-gamma) open. (Subclasses `(C1)` length-only only for `L >= 2^40`, `h <= L^2`) | **gap yes** (Thm 5.1 + Sec. 5.2 conversion, conditional on decoder) | **no** |
| `B_{>=400}`, `dmin < (7/20)L-1` (incl. `F_L`, `(C1)` Lemma 6.1 family) | subclasses only (P3/P4 fixed `Q`; `(C1)` length) | **no** by this route: boundary `gamma > 61/240` necessary for the inequalities (Sec. 5.4); `delta`-sequence false (`F_L`) | **no** |
| `9 <= L <= 26` | P1 pointwise as above | as `A_{<400}` | **no**; explicit members not exhibited here |

`B*` on all of the residual: (P-sound) **yes** (audited, as a
non-return guarantee), (P-complete) **no** (probability `0` on
`F_L`). Full `X8'` remains open; Theorem 3.1'' of composition3
remains conditional on the remaining branches. No milestone is
claimed, and no general lower bound is proved: every negative
statement above is about the `B*`/`Clust` proof route or about
`B*` itself, not about arbitrary algorithms.

## 8. The exact missing statements

* **(DEC-gamma)** There is a worst-case `O(nL)` word-RAM decoder
  recovering the exact spectrum (hence the word and `h`) of every
  `W_band^{(7/20)}` truth at `n >= C B^4 t/L` with error
  `<= 2^{-t}`. The audited `Clust` proof does not prove this
  (Sec. 5.3); a proof needs seed separation beating
  `(ln h)/L ~ 0.0266` and `(ln m)/L` rates simultaneously at
  `L >= 400`, or a non-clustering decoder.
* **(G<400)** There is an `O(nL)` certificate statistic (with the
  `B*` guards `Bcap, Kguard`, parameters computed once, bounded
  simulation coins, `VERIFY_u` field checks of audit Sec. 6)
  whose mean gap over residual candidates with `L < 400` and
  rivals `|S| <= B <= Bcap` is `>= c*L/|S|` for an absolute
  `c > 0` (with `c` allowed to depend on the bounded range
  `L < 400` only through the finite max). The statistic `d_g`
  does not satisfy the `B*` form of this (Sec. 6.2.1).
* **(C1)-word)** Genome recovery (not only length) for `(C1)`
  truths in `6L/5 <= h <= L^2` at `L >= 2^40`, and any analogue
  for `400 <= L < 2^40` or `h > L^2`. (Length is proved;
  middle-band4 Sec. 7.)
* **Uncoupled (COMP) / (O3)** remain as stated in the `B*` note
  Sec. 8: no `Psi(Y,g,u)` for arbitrary presented simple `g` is
  proved, and exact `(O3)` evaluation remains open and bypassed
  only inside `B*`'s coupled caps. A positive (DEC-gamma) +
  Theorem 5.1 + Sec. 5.2 would give a second coupled branch
  without settling uncoupled (COMP).

## 9. Finite verifier

`python3 docs/research/verify_506_r2_residual.py` (1269 checks,
ends `r2-residual checks passed`) checks, with exact
integer/`Fraction` arithmetic:

1. V1: `K(L)` for `L = 2..400` by exact integer binary search;
   `R2(L)` empty iff `L <= 8` (for `L <= 399`), `2L < K` iff
   `L >= 27`, spot values `K(27)=56`, `K(30)=67`, `K(400)=16356417`.
2. V2: `F_L` at `L = 9, 27, 30, 50` (distinct windows/`(L-1)`mers,
   partner distance `2`, min pair distance `2`, primitivity,
   `sum delta = 1` at `z=1` only) and at `L = 400` (distinctness by
   hashing, partner distance `2`, no distance-1 pair by neighbour
   generation, `delta_z = 0` except `delta_1 = 1`).
3. V3: exact gap for the `(F_L, A^{L-1}C)` pair at `L = 6, 8` over
   all `4^L` reads (`0.131107`, `0.092267`, both `< 1/4`).
4. V4: `gamma = 7/20, theta = 11/100` constants: increment,
   `P(P+1)/2`, `c_bad = 1/11`, margin `177/2000`, `eps_L(400) <= 1/50`
   and range `<= 1/100` in integer-power form with monotone ratios,
   TV coefficient `<= 1/1000`, gap `>= 1/12`; conversion constants
   `1000/288 >= 10/3`, `e^{10/3} >= 22` via `e >= 27/10`.
5. V5: `gamma`-feasibility grid at `L = 400` (exact comparisons):
   `(0.35, 0.11)` and `(0.40, 0.14)` feasible; no feasible `theta`
   in `{0.105,...,0.155}` for `gamma in {0.26,0.28,0.30,0.32}`.
6. V6: `Clust` tails at `gamma = 0.35`, `L = 400` (exact binomial
   `Fraction`s): the table of Sec. 5.3.
7. V7: P1 ratio bracket maximum over `L = 2..399` attained at
   `399` (exact `Fraction` comparisons).
8. V8: audit constants `(40/21)`, `(1027/1000)^2 >= V`,
   `(1027/1000)^25 <= 2`, `WinSep` integer form, `V^27 > 4`,
   `V^9 > (6/5)^2`.

Finite checks are evidence for the finite instances and endpoint
inequalities; universal statements (`L >= 400`, all `B, u`) are the
arguments in the text with the stated monotonicity.

## Ledger

* **Question.** (1) Describe `R2 \ W_band` exactly: which class
  truths fail `WinSep` or have `L < 400`, and what audited notes
  already decode there. (2) For each residual sub-band, give an
  `O(nL)` (P-complete)+(P-sound) branch reusing the `B*` guards
  and nearest-distance test with a sub-band gap lemma, or (3)
  show with an explicit family where the `B*` method fails and
  what is missing; check the bounded-`L` argument at `L < 400`.
  Apply the audit Sec. 6 repairs wherever `B*` is reused.
* **Result.** (1) Sec. 2 decomposition (`A_{<400}` /
  `B_{>=400}`; `R2` empty iff `L <= 8` as an interval, nonempty
  for `L >= 9`; both parts nonempty via Sec. 4 for `L >= 27`).
  Audited coverage on the residual is P1 (pointwise), P3/P4
  (fixed-`Q` subclasses), `(C1)` length-only at `L >= 2^40`,
  and `B*` sound-but-incomplete (Sec. 3). (3) `B*` fails
  completeness with probability `1` on the explicit family
  `F_L in R2 \ W_band` (`27 <= L`, partner distance `2`), and
  its gap lemma's `delta`-sequence is false without `WinSep`
  (`sum delta = 1`; exact gaps `< 1/4` at `L = 6,8`). (2, partial)
  Gap lemma proved for `gamma = 7/20`-separated candidates
  (`>= delta-bar/12`) with conversion arithmetic at guard
  constant `1000`; bounded-`L` decoder ratio proved (finite max
  at `L = 399`, modulo the imported P1 constant). No residual
  sub-band gets a complete Definition-P branch: (DEC-gamma) and
  (G<400) are the exact missing statements (Sec. 8). `X8'` and
  milestone 2 remain open.
* **Epistemic class.** Proved analytical results in this note
  (Secs. 2, 4, 5.1, 5.2 arithmetic, 5.4 algebra, 6.1 ratio given
  the P1 import) conditional on audited imports at their scopes
  (`B*` Theorem 7.1 with Sec. 6 repairs, `Clust` scope, `X5(2)`,
  P1, `(C1)` Theorem 2.1/Lemma 6.1); exact finite computations
  (verifier, 1269 checks); explicit open statements
  ((DEC-gamma), (G<400), (C1)-word, uncoupled (COMP)/(O3),
  `9 <= L <= 26` word existence). No Lean, no general lower
  bound, no milestone completion. The Sec. 6.2.3 paragraph is
  labelled a sketch (Theorem 3.3' mechanism), not a proved
  theorem.
* **Assumptions.** `#506` scope lock; `eps = 1/20`; Definition
  P/V of composition3 (audited); `B*` at its audited scope with
  all Sec. 6 repairs; `Clust` Theorem 3.7 at base confidence
  `t0 = 3` with `nb = u+1` aggregation; `X5(2)` with
  `c_B = 1/52500`; P1 Eq. (1) with its absolute constant `C_P1`;
  `(C1)` Theorem 2.1 at `L >= 2^40`. Standard Hoeffding/
  Bernstein/Efron-Stein/Chernoff forms as in the `B*` note.
* **Evidence.** Proofs in Secs. 2–7;
  `verify_506_r2_residual.py` (1269 exact checks);
  audited notes cited at section level in the header.
* **Failed approaches.** Extending `B*` verbatim to the residual
  (final `WinSep` check rejects correct words; `L < 400` guard
  abstains — Sec. 4.2). Extending the `B*` gap proof below
  `gamma = 7/20` (method boundary `61/240` asymptotically,
  Sec. 5.4; `delta`-sequence itself false, Sec. 4.3).
  Retuning the audited `Clust` threshold at `gamma = 0.35`
  (exact grid failure, Sec. 5.3). Bounded-`L` ML over the home
  list as a certificate (Theorem 3.3' mechanism, Sec. 6.2.3,
  sketch). Claiming the `(C1)` length finder decodes the word
  (it does not; middle-band4 Sec. 7). Reading the finite
  `F_L` gap computations at `L = 6, 8` as a statement about the
  actual gap at `L >= 400` (not claimed; Sec. 4.3).
* **Recommended next packet.** (i) Independent audit of this
  note, especially Sec. 5.1 constants and the Sec. 4.1 marker
  proof. (ii) (DEC-gamma): a decoder for
  `W_band^{(7/20)}` (seed separation at `gamma = 0.35` needs
  rates beating `(ln h)/L` and `(ln m)/L` at `L >= 400`, or a
  non-clustering decoder); with Sec. 5 this would give a second
  coupled promise branch. (iii) (G<400): a certificate statistic
  with uniform gap at bounded `L`, or a proof that none of
  nearest-distance/score form can work there. (iv) `(C1)`-word
  recovery at the certified length for `L >= 2^40`, `h <= L^2`.
* **Branch and commit.** `research/506-s49-r2resid-20261211`;
  this note and its verifier are committed on that branch
  (signed commits in the branch history).
