# Independent audit of `x10-o3-base7-506.md` (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit, 2026-12-18, PASS with repairs R-O3B7-1 to
R-O3B7-6.** The audited packet is [x10-o3-base7-506.md](x10-o3-base7-506.md)
(branch `research/506-s50-o3base7-20261217`, tip `27b56c93`, packet commit
`48140e00`), with its verifier [verify_506_x10_o3_base7.py](verify_506_x10_o3_base7.py)
and the O3 gap-map update. This review was written on branch
`research/506-s50-o3base7audit-20261217`, based on the packet branch with
`origin/optimal-noisy` merged. Issue #506, milestone 2, under the scope lock
in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
**O3 stays OPEN; no leaf is upgraded; milestone 2 is not complete.**

The independent verifier is
[verify_506_x10_o3_base7_audit.py](verify_506_x10_o3_base7_audit.py), written
from scratch for this audit with no code shared with the packet verifier:
circular words are Python integers with bit `t` = letter `t`, the defect is
the *definitional* `n_11(S,s) - n_11(T,s)` of the two length-`2m` circular
words `S = w v z`, `T = w w`, computed by bit rotation and popcount (the
packet verifier works with lists and the `C2-DEFECT` formula, extracts the
quadratic form by polarization evaluations and evaluates it with a
recursive subset sum). Standard library only, exact integers, no randomness,
no floating point in any decision. Default run: `13,128,835` checks in about
`71`-`79` s; `--extended`: `30,725,325` checks in about `3m54s`. Peak memory
`15` MB (measured), far below `2 GB`.

## 0. Verdicts

| # | Item (packet) | Verdict |
|---|---|---|
| 1 | Lemma E-FIX in `G`-free form | **PASS**: the proof is correct line by line (threshold `K` common to both instances, `F`/`H`/`Delta` `q`-periodic, `P_x = p_x` for `x < G`); the closed form is checked against the direct `z_t - P_t` for every `t in [0,G)`, at both `(G,k)` and `(G+q,k+q)`, `1752` forms (`2940` extended) |
| 2 | Theorem FIX-K-GEN for every `K in (0,G-2d]` | **PASS with repair** R-O3B7-1: the proof is the audited zone comparison and every hypothesis it uses is `x >= K`, which is exactly `K <= G-2d`; the identity, the sign and both directions of the equality case are reproduced on every mask for `q <= 5`, `D0 <= 2`, every `rho`, `T in {5D0,5D0+1}`, every `K in (0,G-2d]` including the endpoint `K = G-2d` (`1160` forms, `1940` extended); Sec. 3's `m > 6d` is `m >= 6d`, with equality at `T = 5D0, rho = 0` (the `rho = 0` SLIP-ZERO case) |
| 3 | Corollaries FIX-MONO-GEN and C-K-STEP-GEN | **PASS**: both follow from FIX-K-GEN and the audited `C = D + (T-D0) cut_A` form; the equality case and the exact step of `C` and the `T`-independence of `C - T(cut_A - 2N)` are checked on every mask (`620` forms) |
| 4 | Descent of the middle range to `k* in [2d,2d+q)` | **PASS with repair** R-O3B7-3: the descent arithmetic is correct (`T* = max(5D0, ceil((K+2d-rho)/q))`, `k* = qT*+rho-K in [2d,2d+q)` when `T* > 5D0`, `K <= G*-2d`), and the window scan is reproduced exactly by a different method (`360` forms, no violation); but `T*` ranges over `[3D0,T-2D0]` and the window form depends on `T`, so the scan at `T in {5D0,5D0+1}` does not cover every endpoint |
| 5 | The claim that the middle-range kernel is not settled by monotonicity | **PASS with repair** R-O3B7-4: the witness `q = 4, D0 = 1, rho = 2, T = 5, k = 1, p = 1100` is exact (`D(G) = D(G+q) = -8`, `K = 21`, `K mod q = 1`, not invariant), and it does show the equality case fails in the band `k < 2d`; but the descent chain never enters that band, and within it the FIX-K-GEN equality case holds at every step, so the kernel does propagate and the claimed obstruction is refuted |
| 6 | D-INV, MONO-ALL, CORNER-G, BASE-1 | **PASS**: all four are reproduced exactly with the definitional defect and different code: D-INV `380`, MONO-ALL `1808`, CORNER-G `180`, BASE-1 `4364` (`q <= 13`, every `rho`, `k`, `p`; `5421` at `q <= 14` extended); each is labelled COMPUTED exact, not proved |
| 7 | Conditional reduction of the base statement | **PASS with repair** R-O3B7-5: the proposition is correct and its hypotheses are exactly H1-H4, but in the case `t0 = T-5D0` the sentence "the previous argument applies" is invalid for `q < k0 <= d` (`H2` reaches `d = q` only for `k0 <= q`); `H4` applies directly to every `k0 in [1,G0)`, so the stated conclusion is unchanged |
| 8 | Scope | **PASS**: `ROT-CLS-(1)` for `q ∤ m` stays OPEN, O3 stays OPEN, no leaf upgraded, no claim removed by earlier audits is reintroduced, no merged theorem is contradicted |
| 9 | The verifier | **PASS with caveats**: rerun `129189` checks, `OK`, `7/7` built-in mutations caught; there is no `--extended` mode; every block's range is asserted against a form count, so all range reductions I tried are caught; the one-sided `K_invariant` equality checks and a reduced mask loop are not caught |

AUDIT-STATUS: <<item 1 **PASS** (Lemma E-FIX in `G`-free form re-derived: at `(G+q,k+q)` the threshold is `K`, `F`/`H` are `q`-periodic, and the closed form is checked against the direct `z_t - P_t` for every `t in [0,G)`, `1752` forms); item 2 **PASS with repair** R-O3B7-1 (Theorem FIX-K-GEN re-derived zone by zone: every hypothesis used is `x >= K`, exactly `K <= G-2d`; the identity, the sign and both directions of the equality case are reproduced on every mask for `q <= 5`, `D0 <= 2`, every `rho`, `T in {5D0,5D0+1}`, every `K in (0,G-2d]` including the endpoint, `1160` forms; the Sec. 3 sentence `m > 6d` is `m >= 6d`, equality at `T = 5D0`, `rho = 0`, which is the `rho = 0` SLIP-ZERO case); item 3 **PASS** (FIX-MONO-GEN and C-K-STEP-GEN follow from FIX-K-GEN and `C = D + (T-D0) cut_A`; the exact step and the `T`-independence of `C - T(cut_A - 2N)` are checked on every mask, `620` forms); item 4 **PASS with repair** R-O3B7-3 (the descent arithmetic `T* = max(5D0, ceil((K+2d-rho)/q))`, `k* in [2d,2d+q)` is correct and the window scan is reproduced exactly: `360` forms, no violation; but `T*` ranges over `[3D0,T-2D0]` and the window form depends on `T`, so the scan at `T in {5D0,5D0+1}` does not cover every endpoint); item 5 **PASS with repair** R-O3B7-4 (the witness `q = 4`, `D0 = 1`, `rho = 2`, `T = 5`, `k = 1`, `p = 1100` is exact: `D(G) = D(G+q) = -8`, `K = 21`, `K mod q = 1`, not invariant; it does show the equality case fails in the band `k < 2d`, but the descent chain never enters that band, and within it the FIX-K-GEN equality case makes the kernel propagate, so the claimed obstruction is refuted); item 6 **PASS** (D-INV `380`, MONO-ALL `1808`, CORNER-G `180`, BASE-1 `4364` reproduced exactly with the definitional defect, each labelled COMPUTED exact, not proved); item 7 **PASS with repair** R-O3B7-5 (the reduction proposition is correct, but for `q < k0 <= d` the text's `H2 then H3 then H4` is invalid; `H4` covers every `k0 in [1,G0)` directly; the stated conclusion is unchanged); item 8 **PASS** (`ROT-CLS-(1)` for `q ∤ m` and O3 stay OPEN, no leaf upgraded, no repaired claim reintroduced, no merged theorem contradicted); item 9 **PASS with caveats** (packet verifier rerun: `129189` checks, `OK`, `7/7` built-in mutations; all block range reductions are caught by the asserted form counts, but the one-sided `K_invariant` equality checks and a reduced mask loop are not caught); `O3` stays **OPEN**>>

## 1. Method

- Read the packet note and verifier, the O3 entry of the gap map, the scope
  lock, and the `c = 2` chain at its repaired scope:
  [x10-o3-rotcls2-506.md](x10-o3-rotcls2-506.md) and its review
  (R-O3RC2-1..5), [x10-o3-rotcls3-506.md](x10-o3-rotcls3-506.md) and its
  review (R-O3RC3-1..6), [x10-o3-rotcls4-506.md](x10-o3-rotcls4-506.md) and
  its review (R-O3R4-1..7), [x10-o3-rotcls5-506.md](x10-o3-rotcls5-506.md)
  and its review (R-O3R5-1..6), and the imported statements at their audited
  scope (`TWO-ARC-CLASS`, `C2-FORM`/`C2-DEFECT`, the zone identity
  (rotcls3 §4.1, R-O3RC3-3), `SLIP-ZERO` (rotcls4 §2.1), `E-FIX`/`FIX-K`
  (base6 §3, R-O3B6-4)).
- Re-derived Lemma E-FIX and Theorem FIX-K-GEN line by line (the index
  arithmetic modulo `q`, the exact `K`-range, what `K >= d` needs beyond the
  audited `K < d` proof, both directions of the equality case), and the
  corollaries and the reduction proposition.
- Wrote the independent verifier with a different representation (bitmask
  circular words), a different defect definition (the definitional `n_11`
  count instead of `C2-DEFECT` plus polarization) and no shared code, then
  ran it at both bounds.
- Reran the packet verifier unchanged (default and `--mutate`), and
  mutation-tested copies in `/tmp/opencode/b7mut` (the committed file was
  never modified).
- Checked every row of the packet's 12-row verdict table against my own
  computations and the scope statements against the earlier audits.

## 2. Item 1: Lemma E-FIX in `G`-free form (PASS)

**Statement checked.** For every `G = qT+rho`, every `k in [1,G)`, every
binary `q`-periodic `p`: the slip function of `(G,d,k)` is `e_t = F(t)` for
`t < K` and `H(t)` for `t >= K`, and the slip function of `(G+q,d,k+q)` is
the same `ẽ(t)` on `[0,G+q)`.

**The proof.** `z_t = P_{(t+k) mod G}` and `P_x = w_x = p_x` for `x < G`
(`w` is the length-`m` prefix of the `d`-periodic `p` and `G <= m`). For
`t < K = G-k` the index `t+k < G`, so `z_t = p_{t+k}` and `e_t = F(t)`. For
`t >= K`, `(t+k) mod G = t+k-G`, and `t+k-G ≡ t+k-rho (mod q)` because
`G ≡ rho`; hence `z_t = p_{t+k-rho}` and `e_t = H(t)`. At `(G+q,k+q)` the
threshold is `(G+q)-(k+q) = K`, and `F`, `H` are unchanged by `k -> k+q`,
`G -> G+q` modulo `q`. The proof uses only `q | d` (so `w` is well defined)
and `k in [1,G)`; it needs nothing about `m > 6d` or `K < d`. This is
exactly the audited base6 Lemma E-FIX written with the `G`-dependence of the
threshold explicit.

**Independent check.** My Block EF computes `e_t` directly as `z_t - P_t`
and compares it with the closed form for **every** `t in [0,G)` at both
instances, for `q <= 5`, `D0 <= 2`, every `rho`, `T in {5D0,5D0+1}` and
every `k in [1,G)`, every mask (`1752` forms; `2940` at `q <= 6`).

## 3. Item 2: Theorem FIX-K-GEN (PASS with repair R-O3B7-1)

**Statement.** For `K = G-k in (0,G-2d]`:
`D(G+q,k+q) - D(G,k) = -2 #{a in Z_q : p_a = 1, p_{a-K} = 0} <= 0`, with
equality iff `p_a <= p_{a-K}` for all `a`, iff `minperiod(p) | gcd(q,K)`.

**The proof, line by line.** Use the zone identity at `G` and at `G+q` (both
have `m > 6d` except the boundary noted below), with the same `d` and `p`,
and `e` equal to `ẽ` at both by E-FIX (the threshold is the same `K`).

- `R2`: the range `[0,d)`, `r = rho` (`m mod d = G mod d = rho`) and the
  integrand are unchanged: `Delta R2 = 0`.
- `R1`, `R5`: the arguments of the `G` sum run over `q`-periodic blocks
  (`d` is a multiple of `q`) and are `>= G-2d`; each is paired with `x+q` at
  `G+q`. On `[K,∞)` the function `ẽ = H` is `q`-periodic, so `H(x+q) = H(x)`
  needs `x >= K`, i.e. exactly `G-2d >= K`. The `Delta` coefficients and the
  `(p_{t-rho}+p_t)` brackets are `q`-periodic and unchanged.
- `R3`: the first factor has the same argument `t < d`, hence is unchanged
  by E-FIX; the second is at `y = G-d+t >= G-2d >= K` and at `y+q`.
- `R4`: the range grows from `[d,G-2d)` to `[d,G+q-2d)`; the common part has
  the same arguments, unchanged by E-FIX (no `t >= K` is needed for this:
  E-FIX gives equality at equal arguments). The added block is
  `[G-2d,G+q-2d)`, `q` consecutive arguments `>= K`, so
  `Delta R4 = 2 sum_{i<q} H(G-2d+i) p_{G-2d+i+d} = 2 sum_a H(a) p_a`
  because `d ≡ 0 (mod q)` and `p`, `H` are `q`-periodic.

Adding, `Delta D = 2 sum_a (p_{a+k-rho} - p_a) p_a`, and `k = G-K ≡ rho-K`
gives `p_{a+k-rho} = p_{a-K}`, hence
`Delta D = 2(sum_a p_a p_{a-K} - sum_a p_a) = -2#{a : p_a = 1, p_{a-K} = 0}`.
The equality case: `Delta D = 0` iff `p_a <= p_{a-K}` for all `a`; along a
cycle of the shift `K` this gives `p_a <= p_{a-K} <= ... <= p_a`, so `p` is
`K`-invariant, and conversely. Since `minperiod(p) | q`, this is
`minperiod(p) | gcd(q,K)`. Both directions are correct.

**What `K >= d` needs beyond the audited `K < d` proof.** Nothing: the
audited proof used `G-2d > K`, which for `K < d` followed from `G > 5d`;
here it is the hypothesis itself, `K <= G-2d`. The `R4` common part was
phrased in base6 with `t >= d > K`, but the actual reason there is E-FIX at
equal arguments, so the `K >= d` case does not need `t >= K`.

**The repair R-O3B7-1.** Sec. 3 says "`T >= 5D0` (so `G > 5d` and
`m = G+d > 6d`)". At `T = 5D0`, `rho = 0` one has `G = 5d` and `m = 6d`
exactly, outside the audited scope `m > 6d` of the zone identity. That
boundary is `rho = 0`, i.e. `q | m`, and is Theorem SLIP-ZERO (there
`Delta D = -cut_A = -2#{a : p_a = 1, p_{a-K} = 0}`). The note now records
the case split.

**Independent check.** My Block A evaluates the identity, the sign and both
directions of the equality case on every mask for `q <= 5`, `D0 <= 2`,
every `rho`, `T in {5D0,5D0+1}`, every `K in [1,G-2d]` (endpoint included),
`1160` forms, matching the packet; `1940` forms at `q <= 6` extended. The
boundary `T = 5D0, rho = 0` is included and passes with the definitional
defect.

## 4. Item 3: Corollaries FIX-MONO-GEN and C-K-STEP-GEN (PASS)

- **FIX-MONO-GEN.** `D(G+q,k+q) <= D(G,k)` is `-2N <= 0`, and the equality
  case is exactly FIX-K-GEN's. The equivalence to `minperiod(p) | gcd(q,K)`
  is correct in both directions.
- **C-K-STEP-GEN.** With `C(G,k) = D(G,k) + (T-D0) cut_A(k)` and
  `cut_A(k+q) = cut_A(k)` (`cut_A` depends on `k mod q`),
  `C(G+q,k+q) - C(G,k) = -2N + cut_A`. Hence
  `C - T(cut_A - 2N)` is invariant under `T -> T+1` along `k = G-K`, and so
  is `D + 2T N`. Both are exact algebra; the scope is the FIX-K-GEN range.

My Block N checks, on every mask of `q <= 4`, `D0 <= 2`, every `rho`,
`T in {5D0,5D0+1}` and every `K in (0,G-2d]` (`620` forms), the periodicity
of `cut_A`, the exact `C`-step and the `T`-independence. All pass. (The
`C` of rotcls4 is `w - (T-D0)A_k`, the opposite sign convention; the
identity checked here is the one of the note's own definition, and it is
correct.)

## 5. Item 4: the descent of the middle range (PASS with repair R-O3B7-3)

**The descent.** For `T > 5D0` and `k` in `4d+rho < k <= G-d`, so
`d <= K < G-4d-rho`, apply FIX-K-GEN along `(G-tq, k-tq)` while
`K <= (G-tq)-2d`, i.e. `t <= (G-2d-K)/q`. The largest such `t` has
`T* = max(5D0, ceil((K+2d-rho)/q))`, and `k* = qT*+rho-K` satisfies
`K <= qT*+rho-2d < K+q`, i.e. `k* in [2d,2d+q)` when `T* > 5D0`. Every
instance of the chain has `T-t >= T* >= 5D0`, so the section hypotheses
hold. FIX-MONO-GEN then gives `D(G,k) <= D(G*,k*)`, and the first bullet
(`K <= 3d+rho`, so `T* = 5D0` and `k0 = G0-K >= 2d`) correctly reduces the
value bound to the base statement. The arithmetic is right.

**The window scan reproduced.** My Block W evaluates the definitional
defect on every mask for `q <= 6`, `D0 <= 2`, every `rho`,
`T in {5D0,5D0+1}` and every `k in [2d,2d+q)` with `1 <= k < G`: `360`
forms, `D <= 0` everywhere, and every off-orbit zero (`504` instances) has
`minperiod(p) < q`. No violation, exactly the packet's count.

**The repair R-O3B7-3.** The note says the endpoint window is exactly
scanned. But `T* = ceil((K+2d-rho)/q)` depends on `K` and ranges over
`[3D0, T-2D0]`, not just `{5D0,5D0+1}`: e.g. `q = 2`, `D0 = 1`, `rho = 0`,
`T = 10`, `k = 9` (so `K = 9 > 3d+rho = 8`) gives `T* = 7` and
`k* = 5 = 2d+1`. The window form depends on `T` (Block X1: for
`q = 2`, `D0 = 1`, `rho = 0`, `h = 1` the values are `(0,-8,-8,0)` at
`T = 5`, `(0,-10,-10,0)` at `T = 6`, `(0,-12,-12,0)` at `T = 7`), so the
`360`-form scan covers only the endpoints with `T* in {5D0,5D0+1}`. The
note now states this range limitation.

## 6. Item 5: the witness and the kernel claim (PASS with repair R-O3B7-4)

**The witness, exactly.** `q = 4`, `D0 = 1`, `rho = 2`, `T = 5`, `k = 1`,
`p = 1100` (mask `3`): `G = 22`, `d = 4`, `m = 26`,
`D(G,k) = D(G+q,k+q) = -8`, so the step difference is `0`; `K = 21`,
`K mod q = 1`, `gcd(q,K) = 1`, and `p` is not invariant under the shift `1`
(and has minimal period `4`). So the equality case of the step fails here,
in the band `k = 1 < 2d = 8`, outside the FIX-K-GEN range `K <= G-2d = 14`.
This is what the note says and it is exact.

**The repair R-O3B7-4.** The note concludes that the middle-range kernel is
not settled by monotonicity. That inference is wrong. In the descent chain
every step has `K <= G_t-2d`, so FIX-K-GEN's equality case applies at every
step: if `D(G*,k*) = 0` then `D(G_t,k_t) = 0` for all `t` by backward
induction (`D_t <= D_{t+1} = 0` and `D_{t+1}-D_t = -2N_t <= 0` force
`D_t = 0`, `N_t = 0`), and if `D(G,k) = 0` then `D(G*,k*) >= 0`, hence
`= 0`. The chain never enters `k < 2d` (`k_t >= k* >= 2d`), so the witness
does not apply to it. My Block X3 verifies the propagation in both
directions on small chains, and finds no non-orbit middle zero with minimal
period `q`. What actually remains is only the `T`-range of the window
(R-O3B7-3).

## 7. Item 6: the four computed statements (PASS)

All four are reproduced exactly by my own code with the definitional defect,
and all are labelled COMPUTED exact, not proved:

| statement | packet range | packet forms | my forms | result |
|---|---|---|---|---|
| D-INV `D(G+q,d+q,k) = D(G,d,k)` | `q <= 5`, `D0 <= 2`, every `rho`, `T in {5D0,5D0+1}`, `0 <= k <= d` | `380` | `380` | equal on every mask |
| MONO-ALL `D(G+q,k+q) <= D(G,k)` | same, every `k < G` | `1808` | `1808` | sign holds; equality outside `K <= G-2d` with `minperiod = q` exists (the pinned witness) |
| CORNER-G | `d = q`, `q <= 6`, every `rho`, `k < q`, `T in {5,6}` | `180` | `180` | sign holds; equality iff `k`-invariant (`1516` nonzero equalities) |
| BASE-1 | `D0 = 1`, `q <= 13`, every `rho`, every `k in [1,G0)`, every `p` | `4364` | `4364` | `D <= 0`; `11734` off-orbit zeros, all at `minperiod < q` |

`BASE-1` at `q <= 14` also passes in the extended run (`5421` forms,
`17792` off-orbit zeros). My Block R additionally checks the bitmask defect
against a slow list-based definitional count on `1347` small instances and
the pinned accepted values (`m = 19`: `-8,-9`).

## 8. Item 7: the conditional reduction (PASS with repair R-O3B7-5)

**The proposition.** Assume H1 (MONO-ALL), H2 (D-INV for `k <= d`), H3
(CORNER-G), H4 (BASE-1). Then for every `T > 5D0` and `k <= d+(T-5D0)q`:
`D(G,k) <= 0`, and a zero at a non-orbit `k` has `minperiod(p) < q`.

**The proof.** `t0 = min(floor(k/q), T-5D0)`, `k_t = k-tq`,
`G_t = q(T-t)+rho`.

- Case `t0 = floor(k/q)`: H1 gives `D(G,k) <= D(G_1,k_1)` with
  `k_1 = k mod q < q`, `T_1 >= 5D0`. H2 (valid since `k_1 <= q <= d`)
  reduces `D0` to `1` with `T_2 = T_1-D0+1 >= 4D0+1 >= 5`
  (`D(G_1,qD0,k_1) = D(G_2,q,k_1)`, `G_2 = qT_2+rho`). H3 applied `T_2-5`
  times gives `D(G_2,q,k_1) <= D(5q+rho,q,k_1) <= 0` by H4. If
  `D(G,k) = 0`, the chain `0 = D_0 <= D_1 <= ... <= D_last <= 0` forces all
  terms to be `0`, so `D(5q+rho,q,k_1) = 0`; and `k_1` is non-orbit when `k`
  is, because `k_1 = k mod q != 0` and `rho-k_1 != 0`. H4 gives
  `minperiod(p) < q`. Correct.
- Case `t0 = T-5D0 < floor(k/q)`: `D(G,k) <= D(G0,k0)` with
  `k0 = k-(T-5D0)q`.

**The repair R-O3B7-5.** The note says "If `k0 <= d`, the previous argument
applies at the base (H2 then H3 then H4)". That is only valid when `k0 <= q`:
the last H2 step has `d = q` and requires `0 <= k <= d` there. For
`q < k0 <= d` the sentence is wrong. But H4 is assumed for every
`k0 in [1,G0)`, so it applies directly, with both the value and the kernel
conclusion; the proposition is unchanged.

**What base + FIX-K-GEN gives for ROT-CLS-(1).** The note does not claim a
closure, and correctly keeps the leaf OPEN. Precisely: with the base
statement on the full range `k < G0` and FIX-K-GEN, the middle range is
covered (value and kernel) exactly for `K <= 3d+rho`, since the descent
reaches `G0` and `k0 = G0-K` is non-orbit iff `k` is; for `K > 3d+rho` it
needs the endpoint window at `T* > 5D0`, which is not established. So
`ROT-CLS-(1)` for `q ∤ m` is not closed by base + FIX-K-GEN alone.

## 9. Item 8: scope (PASS)

- `ROT-CLS-(1)` for `q ∤ m` is stated OPEN (verdict row 12, summary, ledger);
  O3 stays OPEN; no leaf is upgraded; milestone 2 is not claimed.
- The repaired statements of the earlier audits are used as repaired: the
  zone identity at its audited scope with R-O3RC3-3 (the note does not
  re-derive the false termwise step), the kernel lag `G-d` (R-O3RC3-6),
  `C`'s `D0`-independence only for `k < q` (R-O3R4-1 - not claimed here),
  the narrowed `T`-propagation and reduction consequences (R-O3R4-2,
  R-O3R4-4), the rotcls5 repairs R-O3R5-1..6, and R-O3B6-1..5.
- No merged theorem is contradicted: `ROT-CLS-ZERO` (`q | m`) is untouched,
  `SLIP-ZERO` is used consistently, and the rotcls5 statement that the
  `G`-difference identity fails for `k > G-d` is refined, not contradicted
  (FIX-K-GEN gives the exact family step there).
- `E-ID` is not used as proved (the note says it was not advanced), and
  `h >= 2d` and `c = 3` are not started.

## 10. Item 9: the verifier (PASS with caveats)

- **Rerun.** `python3 docs/research/verify_506_x10_o3_base7.py`:
  `129189` checks, `OK` (about `85` s here; the note records `70` s);
  `--mutate`: `7/7` caught, `OK`. There is no `--extended` mode in this
  verifier. Peak memory `15` MB (measured).
- **Do the checks test the stated claims?** Yes in content: Block A checks
  the FIX-K-GEN identity, sign and equality on every mask; Block B the
  sign of MONO-ALL and the equality in the proved range; Block C the form
  equality of D-INV (matrix and constant); Block D the corner sign and
  equality; Block E the base at `D0 = 1` with the kernel; Block W the
  window; Block F the `T > 5D0` consequence; Block G pins accepted values.
  The ranges are asserted against exact form counts in every block, so a
  reduced range fails the run.
- **Mutations** (copies in `/tmp/opencode/b7mut`, the committed file never
  modified): all seven built-in mutations are caught. Additional mutations
  I tried:

  | mutation | caught? |
  |---|---|
  | `A_Q, A_D0 = 5, 2` -> `5, 1` (and `E_Q`, `W_Q`, `C_Q`, `B_Q`, `D_Q`, `F_T` reduced) | **yes** (each block's form-count assertion) |
  | Block C wrong `T` in the second instance | yes |
  | Block F `T = 5D0+t` -> `T = 5D0` | yes (form count) |
  | Block B equality range restriction removed | yes (the pinned witness) |
  | Block E kernel `< q` -> `== q` | yes (zeros exist) |
  | Block E orbit condition inverted | yes |
  | Block A sign `<= 0` -> `< 0` | yes (the all-zero mask) |
  | Block A mask loop `1 << q` -> `(1 << q) - 1` | **no** (mask coverage is not asserted) |
  | Block A / D `K_invariant` -> `True` | **no** (one-sided equality checks) |

  The misses are the known weaknesses of this verifier family: the
  equality checks are one-sided and the per-form mask coverage is not
  asserted. The checks that remain are non-vacuous (the kernel branches of
  Blocks E and W are exercised, `11734` and `504` off-orbit zero instances).

## 11. The note's 12-row verdict table

| row | claim | audit |
|---|---|---|
| 1 | E-FIX `G`-free, PROVED | correct (independent check over every `t`) |
| 2 | FIX-K-GEN, PROVED HERE | correct (R-O3B7-1 for the boundary parenthetical) |
| 3 | FIX-MONO-GEN, PROVED HERE | correct |
| 4 | D-INV COMPUTED exact, not proved | correct (`380` reproduced) |
| 5 | MONO-ALL COMPUTED exact | correct (`1808` reproduced) |
| 6 | CORNER-G COMPUTED exact | correct (`180` reproduced) |
| 7 | BASE-1 COMPUTED exact | correct (`4364` reproduced) |
| 8 | Endpoint window COMPUTED exact for the stated range | correct as stated; the use of it in Sec. 4 is narrowed by R-O3B7-3 |
| 9 | Conditional reduction PROVED from the computed statements | correct (R-O3B7-5 for one case sentence) |
| 10 | Equality case in the band `k < 2d` FALSE | correct (witness exact); the use made of it is corrected by R-O3B7-4 |
| 11 | Base statement OPEN | correct |
| 12 | `ROT-CLS-(1)` for `q ∤ m` OPEN, O3 OPEN | correct |

## 12. Repairs applied

- **R-O3B7-1** (Sec. 3, first paragraph): `G >= 5d`, `m >= 6d`, with
  equality at `T = 5D0`, `rho = 0`; that case is `rho = 0` and follows from
  SLIP-ZERO.
- **R-O3B7-2** (summary, bullet 1): the checked step is the family step
  `D(G+q,k+q) - D(G,k) <= 0`, not a step at fixed `k`. (An exploratory scan
  of the fixed-`k` version found no counterexample in the same range, but it
  is neither proved nor what Block B verifies.)
- **R-O3B7-3** (Sec. 4, bullet 2; Sec. 5.5 last sentence; summary; ledger):
  the endpoint window is scanned only at `T in {5D0,5D0+1}`, while `T*`
  ranges over `[3D0,T-2D0]` and the window form depends on `T`.
- **R-O3B7-4** (Sec. 4, kernel paragraph; Sec. 5.2 last sentence; summary;
  ledger): the kernel propagates along the chain; the `k < 2d` witness does
  not apply to it.
- **R-O3B7-5** (Sec. 5.3, case `t0 = T-5D0`): `H4` applies directly for
  every `k0 in [1,G0)`; `H2` reaches `d = q` only for `k0 <= q`.
- **R-O3B7-6** (Sec. 5.2): Block B restricts the equality assertion to
  `K <= G-2d`, not to non-orbit `k`.
- The O3 gap-map entry gains this audit's paragraph and AUDIT-STATUS.

No proved theorem or finite count changes. The packet's computed statements
are reproduced exactly by the independent verifier.

## 13. Ledger

**Question.** Is the O3-base7 packet (`x10-o3-base7-506.md`, its verifier,
the O3 gap-map update) correct at its stated scope: the `G`-free E-FIX,
Theorem FIX-K-GEN for every `K <= G-2d`, the corollaries, the descent of the
middle range and the endpoint window, the `k < 2d` equality witness, the
four computed statements D-INV / MONO-ALL / CORNER-G / BASE-1, the
conditional reduction, the scope, and the verifier?

**Result.** All nine items pass; six repairs (R-O3B7-1 to R-O3B7-6). Lemma
E-FIX and Theorem FIX-K-GEN are correct with complete proofs (the only
hypothesis the zone comparison needs is `K <= G-2d`), and the corollaries
follow. The descent arithmetic is correct and the window scan reproduces
exactly (`360` forms, no violation), but `T*` ranges beyond the scanned `T`,
so the reduction to the window is complete only for `T* in {5D0,5D0+1}`.
The kernel does propagate along the chain, contrary to the note's claim; the
`k < 2d` witness is exact but outside the chain. D-INV (`380`), MONO-ALL
(`1808`), CORNER-G (`180`), BASE-1 (`4364`) all reproduce exactly and stay
COMPUTED. The reduction proposition is correct; one case sentence is fixed.
`ROT-CLS-(1)` for `q ∤ m` and O3 stay OPEN.

**Epistemic class.** Independent audit by a different agent with a
from-scratch exact verifier; analytical re-derivation of E-FIX, FIX-K-GEN,
FIX-MONO-GEN, C-K-STEP-GEN and the reduction; exact finite computation for
the scanned statements (complete for the stated ranges, not proof beyond
them). Not Lean-checked.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; binary alphabet in
the defect and finite sections; `5m < 6L`; `G >= L` (`h >= d`, `m > 6d`) in
the two-arc sections; exact arithmetic; `p` ranges over every binary
`q`-periodic word.

**Evidence.** [verify_506_x10_o3_base7_audit.py](verify_506_x10_o3_base7_audit.py)
(`13,128,835` checks default, `30,725,325` with `--extended`, `OK`, about
`3m54s` extended, `15` MB peak; no code shared with the packet verifier),
the packet verifier rerun (`129189` checks, `OK`, `7/7` mutations), and the
mutation table of Sec. 10.

**Failed approaches.** (i) Closing the middle-range kernel by refuting
propagation: fails - the FIX-K-GEN equality case holds at every step of the
chain, so the kernel propagates (R-O3B7-4). (ii) The endpoint window as a
complete reduction: only for `T* in {5D0,5D0+1}` (R-O3B7-3). (iii) The
`H2 then H3 then H4` chain for `q < k0 <= d`: invalid, though `H4` alone
suffices (R-O3B7-5). (iv) The fixed-`k` `G`-step as the verified MONO-ALL:
not what Block B checks (R-O3B7-2).

**Recommended next packet.** (i) Prove the endpoint window `[2d,2d+q)` for
every `T* in [3D0,T-2D0]`, which with FIX-K-GEN closes the middle-range
value bound and kernel. (ii) Prove D-INV, CORNER-G or BASE-1; any one plus
FIX-K-GEN shrinks the corner. (iii) Prove MONO-ALL in the band `k < 2d` with
its exact equality case. (iv) `E-ID` for binary anagrams and the E-system
forcing the `q`-orbit. (v) Only then `h >= 2d` and `c = 3`.

**Branch and commit.** `research/506-s50-o3base7audit-20261217`, based on
`research/506-s50-o3base7-20261217` (`27b56c93`) with `origin/optimal-noisy`
merged; this review, the audit verifier, the repaired note and the O3
gap-map audit update are committed there (signed commit, `Co-authored-by`
per AGENTS.md).

Overall for merge into `optimal-noisy`: **PASS with repairs R-O3B7-1 to R-O3B7-6 (applied on this audit branch); O3 stays OPEN.**
