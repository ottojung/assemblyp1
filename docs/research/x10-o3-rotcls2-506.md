# O3 `c = 2`, `q ∤ m`: the `q`-shift identity of the defect, `q`-block cancellation, and the exact obstruction to closing `ROT-CLS-(1)` (#506 milestone 2, exactly `eps = 1/20`)

Status: **analytical note with exact finite checks; independently audited
2026-12-17** ([x10-o3-rotcls2-506-review.md](x10-o3-rotcls2-506-review.md),
PASS with repairs R-O3RC2-1 to R-O3RC2-5 below). No Lean formalization, no
milestone completion, no leaf upgraded.
Issue #506, milestone 2, exactly `eps = 1/20`, under the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Branch
`research/506-s50-o3rotcls2-20261217`, based on `origin/optimal-noisy`.

**Audit repair note (2026-12-17, R-O3RC2-1 to R-O3RC2-5).** Independently
audited in [x10-o3-rotcls2-506-review.md](x10-o3-rotcls2-506-review.md) with
[verify_506_x10_o3_rotcls2_audit.py](verify_506_x10_o3_rotcls2_audit.py)
(written from scratch, no code shared with the packet verifier).
R-O3RC2-1: the verdict table said Corollary E-SYSTEM is "proved from E-ID",
but its proof uses only lag-validity (`D_s = D_{s+q} = 0` for
`1 <= s <= L-q-1`); E-ID is not used, so the corollary is unconditional, not
conditional on the computed E-ID.
R-O3RC2-2: the no-kernel elimination was run at `a0 = 1` only; the kernel is
`0` there, but at `a0 = 7` of the same instance it is one-dimensional (the
weight `(-4, 0, 4)` makes the `p·e`, the `p`-only and the `e`-linear part of
`sum_i alpha_i D_{a0+i}` vanish; only an `e·e` band survives). The claim is
narrowed to `a0 = 1`.
R-O3RC2-3: in Q-BLOCK the uniform part of the `p·e` coefficients of the
`q`-block sum is `2` at every `(t, c)`, i.e. `2 (sum_c p_c) sum_t e_t`, not
`2|u|_1 sum_t e_t` (they differ when `q < d`, e.g. `q = 2`, `d = 4`,
`u = 1010` has `|u|_1 = 2` and one `1` per period). Both vanish for an
anagram; only the coefficient description is corrected.
R-O3RC2-4: the weight formula `w01 = (G-4)/3`, `w02 = (G-1)/3`,
`w12 = (G-7)/3` is stated for `rho = 1` (`G ≡ 1 mod 3`); in the normal-form
regime with `q = d = 3` one has `m > 6d`, hence `G >= 16`, so "positive for
`G >= 8`" is narrowed to "positive at every relevant `G ≡ 1 mod 3`
(`G >= 16`; checked at `G = 16, 19, 22`)".
R-O3RC2-5: Block H has `4` counted checks but one of them is `ck(True)`
(a documented non-check); it holds `3` real mutation tests.
No theorem, proof step or finite count changes.

This packet continues the `c = 2` chain after the rotation-classification
packet [x10-o3-rotcls-506.md](x10-o3-rotcls-506.md) (audited,
[x10-o3-rotcls-506-review.md](x10-o3-rotcls-506-review.md), repairs R-A1..R-A4),
the lag-fibre packet [x10-o3-lagfib-506.md](x10-o3-lagfib-506.md) (audited,
[x10-o3-lagfib-506-review.md](x10-o3-lagfib-506-review.md), repairs R-LF1..R-LF2)
and the `q | m` packet [x10-o3-rotcls1-506.md](x10-o3-rotcls1-506.md)
(audited, [x10-o3-rotcls1-506-review.md](x10-o3-rotcls1-506-review.md), repairs
R-RC1-1..R-RC1-6). It uses **only the repaired statements**: Lemma D-D and
Theorem ROT-CLS-ZERO (`ROT-CLS-(1)` when `q = minperiod(u)` divides `m`) hold;
the `q ∤ m` case is open; the junction census is narrowed, not resolved.

It imports at their audited scope `C2-DEFECT` and the `c = 2` normal form
`TWO-ARC-CLASS`/`C2-FORM` ([x10-o3-c2-506.md](x10-o3-c2-506.md), repairs
R-O3C2-1..7), `ZERO-LAG` ([x10-o3-step-506.md](x10-o3-step-506.md)),
`ROT-GEN`/`ROT-PER` ([x10-o3-rotcls-506.md](x10-o3-rotcls-506.md), as
repaired), `LAG-FIBRE` ([x10-o3-lag-506.md](x10-o3-lag-506.md), repairs
R-LAG-1..4) and Lemma D-D / Theorem ROT-CLS-ZERO
([x10-o3-rotcls1-506.md](x10-o3-rotcls1-506.md)). **O3 stays OPEN.**

The packet asked, in order: (1) prove `ROT-CLS-(1)` when `q` does not divide
`m` with a weighted combination of lags whose boundary terms cancel, or find
an exact counterexample; (2) only if 1 is settled, the junction census; (3)
only if 1 and 2 are settled, the `K = 1` equation of `HIGH-ID`. What is
obtained: (1) is **not settled**. Three new exact structural statements about
the `q`-shift of the defect are proved or computed (Lemma E-ID, Corollary
E-SYSTEM, Lemma Q-BLOCK), two single-lag observations are computed
(`s = G - d` separates every non-orbit rotation in range; the form of
`-D_{G-d}` is a Laplacian), and the obstruction of the weighted-combination
route is exhibited exactly (no `q`-periodic weight removes the `p·e` term).
The all-`u` exact scan for `ROT-CLS-(1)` is reproduced to `m = 72`
(`97200` instances, `401416` lag-valid rotations, no counterexample). (2) and
(3) are **not started**, as the packet requires after an open (1).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Lemma E-ID: `D_{s+q} - D_s` = band difference + `Delta` boundary | **COMPUTED** (exact, every `u`, `m <= 16`, all `k`, all `0 <= s <= G-q`) |
| 2 | Corollary E-SYSTEM: lag-valid implies `E_s = 0` for `1 <= s <= L-q-1` | **PROVED** (from lag-validity alone: `D_s = D_{s+q} = 0`; E-ID is not used; the range is a definition) |
| 3 | Lemma Q-BLOCK: the sum of `q` consecutive `D`'s has no `p`-only part | **COMPUTED** (exact symbolic, every `u`, `m <= 16`, every `a0 in [1, L-q]`) |
| 4 | No `q`-periodic weight removes the `p·e` term of a `q`-block sum | **COMPUTED** (exact rational linear algebra; kernel `0` modulo `sum e_t = 0`, at `a0 = 1` of `m = 19`, `d = 3`, `u = 100`; see R-O3RC2-2) |
| 5 | A lag combination with negative semidefinite form | **NOT FOUND** (documented cone search; not a proof of impossibility) |
| 6 | `ROT-CLS-(1)` for `q ∤ m` | **OPEN**; no counterexample for every `u` with `m <= 72` (COMPUTED) |
| 7 | Single lag `s = G - d` | **COMPUTED**: nonzero for every non-orbit `k` whenever `1 <= G-d < L`, `m <= 26`; the form of `-D_{G-d}` is a Laplacian with nonnegative weights, connected for non-orbit `k`, `m <= 17` (COMPUTED) |
| 8 | The E-system alone excludes every non-orbit `k` | **COMPUTED** for `m <= 30` (default `m <= 24`) |
| 9 | `(S-spectrum)` / `(BAD-FIBRE)` at `c = 2` | **NOT STARTED** (Q1 is open) |
| 10 | `K = 1` equation of `HIGH-ID` | **NOT STARTED** |
| 11 | O3 / leaves | **UNCHANGED, O3 OPEN**; no leaf upgraded, milestone 2 not complete |

## 1. Setting and notation

The `c = 2` normal form of Theorem `TWO-ARC-CLASS` with the reduction
`S = X A`, `T = X X` (Lemma C2-FORM): `m` with `5m < 6L`, `d in [1, m)`,
`G = m - d`, `r = m mod d`, `u = w[:d] in {0,1}^d`, `w` the length-`m` prefix
of the `d`-periodic word `p = u^infty` (so `w = u^{floor(m/d)} u[:r]`, R-RC1-1),
`q` the minimal period of `u` (so `q | d`), `rho := G mod q = m mod q`,
`P = w[:G]`, `v = w[G:m]`, `z` a multiset permutation of `P`,
`S = w + v + z`, `T = w + w`, `h := m - L`. In the regime `G >= L` one has
`h >= d` and `m > 6d`.

The defect is `b := (v z) - w`, a length-`m` word, and

```
D_s := n_11(S,s) - n_11(T,s)
     = sum_j b_j (w_{j-s} + w_{j+s}) + Q_s,   Q_s := sum_{j<m-s} b_j b_{j+s},
```

indices mod `m`, `w` read `m`-periodically (Lemma `C2-DEFECT`, binary
alphabet). A gap word is **lag-valid** when `D_s = 0` for every `1 <= s < L`.
For `z = rot_k(P)` write `e_t := z_t - p_t` for `t in [0, G)`, so
`b = Delta ++ e` with `Delta_j := p_{r+j} - p_j`; `Delta` is `q`-periodic and
`sum_{j<q} Delta_j = 0` (telescoping). `e` has the exact form

```
e_t = f_k(t)          for t < G-k,        f_s(t) := p_{t+s} - p_t,
e_t = f_{k-rho}(t)    for t >= G-k,
```

and `f_{k-rho} - f_k = -Delta_{.+k-rho}`. Both `f_k` and `Delta` are
`q`-periodic with zero period sum. The exact statement under study
([x10-o3-lagfib-506.md](x10-o3-lagfib-506.md) Sec. 3.4) is

> **ROT-CLS-(1).** For every `G >= L` instance and every `k in [0,G)` with
> `q ∤ k` and `q ∤ (G-k)`, some lag `1 <= s < L` has `D_s(rot_k(P)) != 0`.

## 2. Q1: `ROT-CLS-(1)` for `q ∤ m`

### 2.1 Lemma E-ID (computed, exact)

**Statement.** In the normal form of Sec. 1, for every `0 <= s <= G-q`:

```
D_{s+q} - D_s = sum_{t<G-s-q} e_t e_{t+s+q} - sum_{t<G-s} e_t e_{t+s}
              + sum_{j<q} Delta_j (e_{s+j} - e_{G-s-q+j}).
```

**Status.** COMPUTED. It is checked exactly for every `u`, every `k` and
every `s` in range, for every `G >= L` instance with `m <= 16` (verifier
Block B, `6258` checks at the default bounds). No proof is attempted here;
the check is complete for the stated range only. It is a family in `s`: a
shift by a full period `q` of the lag system, whereas Lemma D-D of
[x10-o3-rotcls1-506.md](x10-o3-rotcls1-506.md) is the one-lag identity at `s = d`. It exhibits the
two structures used below: the `e`-band difference and the `Delta` boundary
term.

*Why this is the natural family (analysis, not proof).* The `Delta` weights
are `q`-periodic with zero period sum, so for any `q`-periodic weight `alpha`
the band part of `sum_s alpha_s E_s` cancels up to the boundary terms at
`t` near `G` (the truncation `t < G-s` moves with `s`). That boundary is
exactly where the slip `rho` lives: this is why the `q | m` case (`rho = 0`,
so no slip) closes while the general case leaves a remainder.

### 2.2 Corollary E-SYSTEM (proved from lag-validity)

**Statement.** If `rot_k(P)` is lag-valid and `L - q - 1 >= 1`, then
`E_s := D_{s+q} - D_s = 0` for every `1 <= s <= L-q-1`.

*Proof.* For `s` in that range both `s` and `s+q` lie in `[1, L-1]`, where
lag-validity gives `D_s = D_{s+q} = 0`. `[]`

This is a necessary condition only; Sec. 2.5 shows it is not sufficient as a
statement about all words, and Sec. 2.4 shows what it fails to pin down.

### 2.3 Lemma Q-BLOCK (computed, exact, symbolic)

**Statement.** For every `a0 in [1, L-q]`, the polynomial
`sum_{a=a0}^{a0+q-1} D_a`, written in the independent symbols
`p_0,...,p_{q-1}` and `e_0,...,e_{G-1}`, has no `p`-linear, no `e`-linear and
no `p`-quadratic part: it is a sum of `p·e` cross terms and `e·e` terms.

**Status.** COMPUTED. Exact integer polynomial arithmetic, every `u`, every
`G >= L` instance with `m <= 16`, every `a0 in [1, L-q]` (verifier Block C,
`1375` checks at the default bounds). The `e·e` part is the band
`sum_{a=a0}^{a0+q-1} sum_{t<G-a} e_t e_{t+a}`; the `p·e` part contains
`2 (sum_c p_c) sum_t e_t` (which vanishes because `z` is an anagram of `P`;
it is `2|u|_1 sum_t e_t` when `q = d`, R-O3RC2-3) plus a
boundary correction supported near `t = a0` and `t = G-a0`.

So a `q`-block sum of lags is exactly the "boundary terms only" object the
packet asked for: all the `p`-only content cancels. What survives is the
`p·e` boundary and the `e`-band.

### 2.4 The obstruction: no `q`-periodic weight removes the `p·e` term

For `m = 19`, `d = 3`, `u = 100` (`q = 3`, `G = 16`, `rho = 1`) and
`a0 = 1` the `p·e` coefficients of `sum_{i<q} alpha_i D_{a0+i}` were
collected as a linear function of `alpha in Q^q`, modulo the exact relation
`sum_t e_t = 0` (anagram). The kernel is `{0}`: **no nonzero `q`-periodic
weight kills the `p·e` term** (exact rational elimination, verifier Block C).
The `a0`-dependence is real (R-O3RC2-2): at `a0 = 7` the kernel is
one-dimensional. Since the
`p`-only part already cancels (Q-BLOCK), this is the precise obstruction of
the "weighted combination" route as proposed: weights must be non-`q`-periodic,
or the `p·e` term must be handled by the specific structure of `e`.

A second, independent attempt: search the cone
`{alpha : M(alpha) negative semidefinite}` over all lags `1..L-1`
(`M(alpha)` the quadratic form in `e` of `sum_s alpha_s D_s`, `p` fixed),
with a perceptron-style iteration on the top eigenvector. It found no
feasible `alpha` in `4000` iterations on three instances
(`(19,16,3,100)`, `(20,17,3,110)`, `(22,19,3,100)`). This is **not** a proof
that the cone is empty; it is recorded as a failed approach.

### 2.5 Single-lag observations (computed, finite range)

- **`s = G-d`.** For every `G >= L` instance with `1 <= G-d < L` and every
  non-orbit `k`, `D_{G-d}(rot_k(P)) != 0` (`m <= 26`, every `u`; verifier
  Block E). In contrast `s = L-1` is **not** a universal witness: e.g.
  `m = 28`, `L = 24`, `d = 4`, `u = 1000`, `k = 18` has `D_{L-1} = 0` (the
  packet's earlier `s = L-1` single-lag refutations are regressed in the
  verifier's mutation block). The `s = G-d` range is `h < 2d`. In the
  complementary range `h >= 2d`, `s = L-1` separates every non-orbit `k` for
  `m <= 32` (verifier Block E), while it fails in the `h < 2d` range (the
  counterexample above).
- **Laplacian structure of `-D_{G-d}`.** Substituting `e = e(k)` exactly,
  `D_{G-d}` becomes a quadratic form in `p` alone. For every `u`, every `k`
  and every instance `m <= 17` with `1 <= G-d < L`, that form is
  `-sum_{i<j} w_{ij} (p_i - p_j)^2` with rational weights `w_{ij} >= 0`
  (doubled weights are integers, and are nonnegative); for non-orbit `k` the
  graph `{w > 0}` is connected (verifier Block E, `1605` checks). A
  connected Laplacian is negative definite on the orthogonal complement of
  the constants, so `D_{G-d} < 0` for every non-constant `p`; every binary
  `p` with `q >= 2` is non-constant. This is the shape of a proof of
  `ROT-CLS-(1)` for `h < 2d`, but the weight formula is not proved, so it
  stays COMPUTED.
- Explicit weights for `q = d = 3`, `rho = 1`, `k = 2`
  (`m = G + 3`): `w_{01} = (G-4)/3`, `w_{02} = (G-1)/3`, `w_{12} = (G-7)/3`
  (exact; the `G = 16` case is pinned in verifier Block E; positive at every
  relevant `G ≡ 1 mod 3`, `G >= 16`, R-O3RC2-4).

### 2.6 Finite evidence: the all-`u` scan

Every `G >= L` instance, every `u` (not one representative per rotation
class, per the audit's R-RC1-2), every `k in [0,G)`: every lag-valid rotation
satisfies `q | k` or `q | (G-k)`. With `m <= 72`: `97200` instances and
`401416` lag-valid rotations, no counterexample (verifier Block D;
`python3 verify_506_x10_o3_rotcls2.py --all-u-m 72 --e-m 30`, `413242`
checks, `OK`, about `3` min on billy-dev; the default run is `m <= 48`).
The `m <= 72` counts agree exactly with the independent audit of the
rotcls1 packet (R-RC1-2), which is the only cross-check available here.
This is finite evidence, not a proof beyond `m = 72`.

The E-system alone (Corollary E-SYSTEM) already excludes every non-orbit `k`
for `m <= 30` in the packet run (default `m <= 24`; verifier Block F): for
each non-orbit `k` some `E_s`, `1 <= s <= L-q-1`, is nonzero. Proving that the
E-system forces the `q`-orbit is therefore a sufficient reduction; it is not
proved.

## 3. Q2 not started

The packet makes Q2 conditional on Q1 being settled. Q1 is open, so the
junction census for `(S-spectrum)`/`(BAD-FIBRE)` at `c = 2` is not attacked
here. Nothing about the two recorded obstructions (junction-word collisions
with offsets differing mod `q`; junction words that are `p`-windows) is
changed by this note; their exact witnesses are regressed in verifier Block G.

## 4. Q3 not started

The `K = 1` equation of `HIGH-ID` is conditional on Q1 and Q2; neither is
settled.

## 5. Verification

`python3 docs/research/verify_506_x10_o3_rotcls2.py` (standard library only,
exact Python integers, no randomness, no floating point in any decision):

- **A** (`102`). Imported regression of Lemma D-D at `s = d`, every `u`,
  `m <= 12`.
- **B** (`6258`). Lemma E-ID, every `u`, every `k`, every
  `0 <= s <= G-q`, `m <= 16`.
- **C** (`1375`). Lemma Q-BLOCK, symbolic exact, every `u`, every
  `a0 in [1, L-q]`, `m <= 16`, plus the exact elimination showing that no
  nonzero `q`-periodic weight kills the `p·e` term (`m = 19`).
- **D** (`49774` at the default `m <= 48`, `401416` at `--all-u-m 72`). The
  all-`u` `q`-orbit scan.
- **E** (`1605`). Single lag `s = G-d` for every non-orbit `k` (`m <= 26`),
  the Laplacian/connectedness structure (`m <= 17`), `s = L-1` in the
  `h >= 2d` range (`m <= 32`), and the pinned weights at `m = 19`.
- **F** (`462` at the default `m <= 24`). The E-system excludes every
  non-orbit `k`.
- **G** (`10`). Junction-census obstruction regressions: `J_1 = J_14` at
  `q = 5`, `u = 00101`, `r = 3` with offsets differing by `13` not divisible
  by `5`; `J_4 = 00100` is a `p`-window at `q = 3`, `u = 001`, `r = 1`; the
  length-`8` pair `00011011`, `00100111` with equal pair counts at every lag
  and different `3`-mer multisets.
- **H** (`4`, of which `3` are mutation tests and the fourth is a documented
  non-check `ck(True)`, R-O3RC2-5). Mutation tests: a witness with
  `q | (G-k)` and `q ∤ k` exists
  (so the `q | k`-only mutation of the orbit condition is a real weakening);
  the E-ID with the `Delta` sign flipped fails somewhere; `s = L-1` is not a
  universal witness.

Total at default bounds: `59590` checks, `OK`, about `6` s. With
`--all-u-m 72 --e-m 30`: `413242` checks, `OK`, about `3` min. Peak
memory is a few tens of MB (bitmasks of `2m <= 144` bits, small polynomial
tables), far below `2 GB`.

## 6. Ledger

**Question.** Packet #506/O3, gap-map leaf O3, exactly `eps = 1/20`, case
`c = 2`, in order: (1) prove `ROT-CLS-(1)` when `q` does not divide `m` with a
weighted combination of lags whose boundary terms cancel, or find an exact
counterexample; if a full proof is out of reach, prove it on the largest
explicit subclass; (2) only then the junction census; (3) only then the
`K = 1` equation of `HIGH-ID`.

**Result.** (1) **Not settled; no counterexample.** New exact structure: the
`q`-shift identity E-ID (`D_{s+q} - D_s` = band difference + `Delta`
boundary, COMPUTED every `u`, `m <= 16`), its corollary E-SYSTEM (PROVED:
lag-valid implies `E_s = 0` for `1 <= s <= L-q-1`), and Q-BLOCK (COMPUTED:
the sum of `q` consecutive `D`'s has no `p`-only part). The obstruction is
exact: no nonzero `q`-periodic weight removes the surviving `p·e` boundary
term (kernel `0` modulo `sum e_t = 0`), and no negative semidefinite lag
combination was found by a cone search (not a proof of emptiness). Two
single-lag observations: `s = G-d` separates every non-orbit `k` in range
(`m <= 26`), and `-D_{G-d}` is a connected nonnegative Laplacian for
non-orbit `k` (`m <= 17`) -- the shape of a proof for `h < 2d`, not proved.
The all-`u` scan to `m = 72` finds no counterexample (`97200` instances,
`401416` lag-valid rotations). (2) and (3) **not started** (Q1 open).
**O3 stays OPEN; no leaf upgraded; milestone 2 not complete.**

**Epistemic class.** One short proof (E-SYSTEM, from lag-validity); exact
finite computations (E-ID, Q-BLOCK, the no-kernel elimination, the single-lag
and Laplacian observations, the all-`u` scan, the E-system exclusion)
complete for the stated ranges and not proof beyond them; one failed
numerical search explicitly labelled as such; imported audited results at
their audited scope (`C2-DEFECT`, `ZERO-LAG`, `ROT-GEN`, `ROT-PER`,
`LAG-FIBRE`, Lemma D-D, Theorem ROT-CLS-ZERO). No general lower bound, no
Lean, no milestone completion.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; the all-words fibre
convention of `C_506` (only where the actual class is invoked); exact
arithmetic; `5m < 6L`; binary alphabet in the defect and finite sections;
`G >= L` (`h >= d`, `m > 6d`) in the two-arc sections; no primitivity assumed
in the combinatorial statements.

**Evidence.** Secs. 2-2.6 and
[verify_506_x10_o3_rotcls2.py](verify_506_x10_o3_rotcls2.py) (`59590` exact
checks at default bounds, `OK`; `413242` with `--all-u-m 72 --e-m 30`, `OK`);
the audited statements of [x10-o3-rotcls1-506.md](x10-o3-rotcls1-506.md).

**Failed approaches.** (i) Proving `ROT-CLS-(1)` by a single fixed lag: `s = d`
and `s = L-1` are refuted (imported; `s = L-1` regressed here), and although
`s = G-d` separates in the scanned range its weight formula is not proved.
(ii) A `q`-periodic weighted combination of lags: the `p`-only part cancels
(Q-BLOCK) but the `p·e` boundary term survives for every nonzero `q`-periodic
weight (exact). (iii) A negative semidefinite lag combination: not found by a
cone search (not proved impossible). (iv) The E-system as a complete
sufficient system: it excludes non-orbit `k` in the range but is not proved to
force the orbit.

**Recommended next packet.** (i) Prove the weight formula of `-D_{G-d}` as a
Laplacian `sum w_{ij}(p_i - p_j)^2` with `w >= 0` and connected `{w > 0}` for
non-orbit `k`; this would settle `ROT-CLS-(1)` for `h < 2d` and is the most
concrete surviving route. (ii) Prove Lemma E-ID by hand (the ring form
`D = (1+x^m)(x^{-m} w b^- + b w^-) + b b^-` is the likely starting point) and
then prove that the E-system forces the `q`-orbit. (iii) Only then the
junction census with slip-position bookkeeping. (iv) `c = 3` not started.

**Branch and commit.** `research/506-s50-o3rotcls2-20261217`, based on
`origin/optimal-noisy`; this note, its verifier and the O3 gap-map update are
committed on that branch (signed commit, `Co-authored-by` per AGENTS.md).
