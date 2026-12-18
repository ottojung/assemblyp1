# Independent audit of `x10-o3-base6-506.md` (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit, 2026-12-17, PASS with repairs R-O3B6-1 to
R-O3B6-5.** The audited packet is [x10-o3-base6-506.md](x10-o3-base6-506.md)
(branch `research/506-s50-o3base6-20261217`, tip `3f301536`), with its
verifier [verify_506_x10_o3_base6.py](verify_506_x10_o3_base6.py) and the
O3 gap-map update. This review was written on branch
`research/506-s50-o3base6audit-20261217`, based on the packet branch with
`origin/optimal-noisy` merged. Issue #506, milestone 2, under the scope lock
in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
**O3 stays OPEN; no leaf is upgraded; milestone 2 is not complete.**

The independent verifier is
[verify_506_x10_o3_base6_audit.py](verify_506_x10_o3_base6_audit.py), written
from scratch for this audit with no code shared with the packet verifier:
circular words are Python integers with bit `t` = letter `t`, the defect is
the *definitional* `n_11(S,s) - n_11(T,s)` of the two length-`2m` circular
words `S = w v z`, `T = w w`, computed by bit rotation and popcount (the
packet verifier works with lists and the `C2-DEFECT` formula, extracts the
quadratic form by polarization evaluations and evaluates it with a recursive
subset sum), and the rational weights are extracted from the definitional
values with an explicit convention check on every mask. Standard library
only, exact integers (`Fraction` only for weights), no randomness, no
floating point in any decision. Default run: `2,970,460` checks in about
`8`-`17` s (load-dependent); `--extended`: `33,029,696` checks in about
`2m12s`. Peak memory `13` MB (measured), far below `2 GB`.

## 0. Verdicts

| # | Item (packet) | Verdict |
|---|---|---|
| 1 | Lemma E-FIX (the slip function is unchanged by `G -> G+q`, `k -> k+q`) | **PASS**: the proof is correct and its hypotheses are the right ones; the closed form is checked against the direct `z_t - P_t` for every `t in [0,G)`, not only for `t < q` |
| 2 | Theorem FIX-K: `D(G+q,k+q) - D(G,k) = -2 #{a : p_a = 1, p_{a-K} = 0}` and the equality case | **PASS with repair** R-O3B6-4: the zone-by-zone proof is correct, the identity is reproduced on every mask (`q <= 6`, `D0 <= 2`, every `rho`, every `K in (0,d)`); the displayed equality `G-2d = 3d+rho` holds only at `G0` |
| 3 | Corollaries FIX-MONO and C-K-STEP | **PASS**: both follow from FIX-K and the audited `C = D + (T-D0) cut_A`; the equality case and the `T`-independence of `C - T(cut_A - 2N)` are checked on every mask; the parenthetical about the rotcls5 remainder is R-O3B6-2 |
| 4 | The base case on the computed range and its three reductions | **PASS as labelled**: the base statement is only COMPUTED, not proved; the scan reproduces exactly with independent code; the three reductions are refuted exactly, not proved |
| 5 | The three refutations (C1, C2, C3) | **PASS with repairs** R-O3B6-1, R-O3B6-5: C2 (`+2` at mask `5`) and C3 (`+2` at mask `1`, `D(5d) = -8`, `D(5d+rho) = -6`) reproduce exactly; C1's increment `(3,4,4)` against `(4,4,4)` and the orbit witness `2, 0` reproduce, but the `m = 25` weight sentence and the displayed C1 formula are wrong (see §6) |
| 6 | The claim that base on `k < G0` plus FIX-K closes `ROT-CLS-(1)` at lag `G-d` | **PASS with repair** R-O3B6-3: given the base, RED covers `k <= 4d+rho` and FIX-K covers `k > G-d`; the intermediate range `4d+rho < k <= G-d` is covered by neither when `T > 5D0`, so the base statement alone does not close it |
| 7 | Scope | **PASS**: `ROT-CLS-(1)` for `q ∤ m` stays OPEN, O3 stays OPEN, no leaf upgraded, the repaired statements of R-O3RC2-1..5, R-O3RC3-1..6, R-O3R4-1..7, R-O3R5-1..6 are used as repaired, no merged theorem is contradicted |
| 8 | The verifier: rerun (default, `--extended`), checks test the stated claims, not vacuous | **PASS with caveats**: `60404` / `119953` checks, `OK`, `7/7` built-in mutations caught; extra mutations of the scan ranges, of the `t` range of the e-invariance loop and of the `G`-independence check are not caught (the counts are printed, never asserted), and the `minperiod` mutation is a direct helper test |

AUDIT-STATUS: <<item 1 **PASS** (Lemma E-FIX re-derived: at `(G+q,k+q)` the indicator is `[t >= K]`, `f_{k+q} = f_k` and `Delta` is `q`-periodic; the closed form is checked against the direct `z_t - P_t` for every `t in [0,G)`, not only at `t < q`); item 2 **PASS with repair** R-O3B6-4 (Theorem FIX-K re-derived zone by zone: `R2` unchanged, `R1`/`R3`/`R5` shift by a full period with every argument above `K`, `R4` gains one full period, and the added period gives `-2#{a : p_a = 1, p_{a-K} = 0}`; the equality case is re-derived in both directions; the proof's `G-2d = 3d+rho` is an equality only at `G0`, the general bound is `G-2d >= 3d+rho > K`; the identity is reproduced on every mask for `q <= 6`, `D0 <= 2`, every `rho`, every `K in (0,d)`, `690` forms); item 3 **PASS** (FIX-MONO and C-K-STEP follow from FIX-K and the audited `C = D + (T-D0) cut_A`; the equality case `minperiod(p) | gcd(q,K)` and the `T`-independence of `C - T(cut_A - 2N)` are checked on every mask); item 4 **PASS as labelled** (the base statement is only COMPUTED, not proved; the scan reproduces exactly `5982`/`13990` and `20097`/`59424` forms/zeros with the definitional defect; the three reduction attempts are refuted, not proved; `rho = 0` is the `q | m` case covered by `ROT-CLS-ZERO`); item 5 **PASS with repairs** R-O3B6-1, R-O3B6-5 (C2 and C3 reproduce exactly, `+2` at mask `5` and mask `1` with `D(5d) = -8`, `D(5d+rho) = -6`; C1's increment is `(3,4,4)` against `(4,4,4)` and the orbit witness `2,0` reproduces, but the note's `m = 25` sentence attributes `-1/2` to `{1,3}` as well as `{1,2}` (exact: `-1/2` on `{1,2}`, `15/2` on `{1,3}`, the balancing pair is `+1/2` on `{0,3}`), and the displayed `w(D0) = 4D0 1 + w(1)` is inconsistent at `D0 = 1` (the checked statement is the increment)); item 6 **PASS with repair** R-O3B6-3 (given the base on `k < G0`, RED covers `k <= 4d+rho` and FIX-K covers `k > G-d`, but the intermediate range is not covered for `T > 5D0`; the claim that the base alone remains is narrowed); item 7 **PASS** (`ROT-CLS-(1)` for `q ∤ m` and O3 stay OPEN, no leaf upgraded, the repaired statements of R-O3RC2-1..5, R-O3RC3-1..6, R-O3R4-1..7, R-O3R5-1..6 are used as repaired, no merged theorem contradicted); item 8 **PASS with caveats** (packet verifier rerun: `60404` checks default, `119953` with `--extended`, `OK`; `7/7` built-in mutations caught, but extra mutations of the scan ranges, the `t` range of the e-invariance loop and the `G`-independence check are not caught, and the `minperiod` mutation is a direct helper test; `O3` stays **OPEN**>>

## 1. Method

- Read the packet note and verifier, the O3 entry of the gap map, the scope
  lock, and the `c = 2` chain at its repaired scope:
  [x10-o3-rotcls2-506.md](x10-o3-rotcls2-506.md) and its review
  (R-O3RC2-1..5), [x10-o3-rotcls3-506.md](x10-o3-rotcls3-506.md) and its
  review (R-O3RC3-1..6), [x10-o3-rotcls4-506.md](x10-o3-rotcls4-506.md) and
  its review (R-O3R4-1..7), [x10-o3-rotcls5-506.md](x10-o3-rotcls5-506.md)
  and its review (R-O3R5-1..6), and the imported statements at their
  audited scope (`TWO-ARC-CLASS` ([x10-o3-twoarc-506.md](x10-o3-twoarc-506.md)
  §2.1), `C2-FORM`/`C2-DEFECT` ([x10-o3-c2-506.md](x10-o3-c2-506.md)
  §1.1-1.2), the zone identity (rotcls3 §4.1, R-O3RC3-3) and `SLIP-ZERO`
  (rotcls4 §2.1)).
- Re-derived Lemma E-FIX and Theorem FIX-K line by line (indices, the
  `K`-range, both directions of the equality case), and the two corollaries.
- Wrote the independent verifier with a different representation (bitmask
  circular words), a different defect definition (the definitional `n_11`
  count) and a different weight extraction, then ran it at both bounds.
- Reran the packet verifier unchanged at both bounds and mutation-tested
  copies in `/tmp/opencode/base6/mut` (the committed file was never
  modified).
- Checked every row of the packet's 10-row verdict table against my own
  computations, and the scope statements against the earlier audits.

## 2. Item 1: Lemma E-FIX (PASS)

**Statement checked.** `e_t = f_k(t) - [t >= K] Delta_{t-K}` and `e_t` is the
same at `(G,k)` and at `(G+q,k+q)`.

**The proof.** At `(G+q,k+q)` the indicator is `[t >= G+q-(k+q)] = [t >= K]`;
`f_{k+q} = f_k` because `p` is `q`-periodic; `Delta_{t+k+q-rho} =
Delta_{t+k-rho}` for the same reason. Correct.

**Hypotheses.** The lemma itself only needs `K in (0,G)` and binary
`q`-periodic `p`; `K < d` is used later, in FIX-K (see §3). The note states
the section hypotheses (`q >= 2`, `d = q D0`, `G = qT + rho`, `m > 6d`,
`K in (0,d)`) before the lemma, which is more than the lemma needs but not
wrong.

**Independent check.** My Block B computes `e_t` directly as
`z_t - P_t` at both instances and compares it with the closed form for
**every** `t in [0,G)` (the packet verifier checks the formula only at
`t in [0,q)`, which misses the slip boundary when `K` is not below `q`; the
theorem's proof covers all `t`, so this is a verifier caveat, not an error).

## 3. Item 2: Theorem FIX-K (PASS with repair R-O3B6-4)

**Statement.** With `K = G-k in (0,d)`,
`D(G+q,k+q) - D(G,k) = -2 #{a in Z_q : p_a = 1, p_{a-K} = 0}`.

**The proof, zone by zone.** All `p` and `Delta` indices are modulo `q`
(the zone sums have arguments in `[0,G)` and use `p` periodically).

- `R2`: the range `[0,d)`, `r = rho` and (by E-FIX) the integrand are
  unchanged. Correct.
- `R1`, `R3`, `R5`: every `e`-argument `x` that is compared across the two
  instances satisfies `x >= G-2d`. Since `x > K`, the indicator difference
  `[x+q >= K] - [x >= K]` is zero. Correct.
- `R4`: the range grows from `[d,G-2d)` to `[d,G+q-2d)`; for `t >= d > K`
  there is no difference, and the added block has exactly `q` terms, one
  full period, so `Delta R4 = 2 sum_a e_a p_a` (after `p_{a+d} = p_a`).
  Correct.
- The added period: `e_t = p_{a+k} - p_a - p_{a-K+rho} + p_{a-K}`; with
  `k = G-K ≡ rho-K (mod q)` the first and third sums cancel and
  `Delta D = 2(sum_a p_a p_{a-K} - sum_a p_a) = -2#{a : p_a = 1, p_{a-K} = 0}`.
  Correct.

**The repair.** The proof says "every such argument `x` is `>= G-2d =
3d+rho > K`" and "On that block `t >= 3d+rho > K`". `G-2d = 3d+rho` holds
only at `G0 = 5d+rho`; in general `G-2d = 3d+rho+(T-5D0)q`. The inequality
that is actually used, `G-2d >= 3d+rho > K` (indeed `G > 5d` gives
`G-2d > 3d > K`), is true. **R-O3B6-4** narrows the equality.

**The equality case, both directions.** `Delta D = 0` iff
`p_a <= p_{a-K}` for every `a`; along a cycle of the shift `K` this gives
`p_a <= p_{a-K} <= ... <= p_a`, so all entries are equal, i.e. `p` is
`K`-invariant. Conversely a `K`-invariant `p` has `p_a = p_{a-K}` and zero
count. Finally `p` is `K`-invariant iff `minperiod(p) | K`; since
`minperiod(p) | q`, this is `minperiod(p) | gcd(q,K)`. Correct.

**Independent check.** Block B evaluates the definitional defect at
`(G,k)` and `(G+q,k+q)` on every mask, for `q <= 6`, `D0 <= 2`, every
`rho`, every `K in (0,d)` and two or three `T` values (`690` forms extended,
`268` default), and asserts the identity and the equality case. It also
checks `Delta D <= 0` implicitly through the count being nonnegative.

## 4. Item 3: Corollaries FIX-MONO and C-K-STEP (PASS)

- **FIX-MONO.** `D(G+q,k+q) <= D(G,k)` is `Delta D = -2N <= 0`, and the
  equality case is the one of FIX-K. "Strict for `minperiod(p) = q` and
  `q ∤ K`" follows since `minperiod(p) = q` does not divide `gcd(q,K)`.
- **C-K-STEP.** With `C(G,k) = D(G,k) + (T-D0) cut_A(k)` and
  `cut_A(k+q) = cut_A(k)`,
  `C(G+q,k+q) - C(G,k) = -2N + cut_A`. Hence
  `C - T(cut_A - 2N)` is unchanged when `T -> T+1` along the family. Both
  are checked on every mask in Block B, together with the audited
  `SLIP-ZERO` form (`C = 0` at `rho = 0`, Block D).

The parenthetical "the rotcls5 remainder `D(G+q)-D(G)+cut_A` equals
`cut_A - 2#{...}` in this family" is only true for the family step
`k -> k+q`: the rotcls5 remainder is defined at fixed `k`, and at
`q = 2`, `D0 = 1`, `rho = 1`, `T = 5`, `k = 10`, `p = 10` it is `0` while
`cut_A - 2N = -2` (Block D). **R-O3B6-2** narrows it.

## 5. Item 4: the base case (PASS as labelled)

**Which parts are proved and which are computed.**

- The base statement (`D_{G0}(p) <= 0` on the binary cube, and every off-orbit
  zero at `minperiod(p) < q`) is **not proved**: it is COMPUTED for
  `q <= 10`, `D0 <= 2` (default) and `q <= 12`, `D0 <= 3` (extended), every
  `rho`, every `k in [1,G0)`, every `p`. The note labels it OPEN in the
  verdict table and "finite evidence only" in Sec. 2.2; the gap-map entry
  says COMPUTED exact, not a proof. Correct.
- The three reductions (`D0`-linearity, `D0`-monotonicity, domination by the
  proved `rho = 0` value) are **refuted** exactly (Sec. 6 below); none of
  them is used as a proof.
- The `rho = 0` case is **proved** by `SLIP-ZERO` in its regime `m > 6d`
  (rotcls4 §2.1), and for `ROT-CLS-(1)` it is the `q | m` case already
  settled by `ROT-CLS-ZERO`. The base scan at `rho = 0` sits at the boundary
  `m = 6d`, where `SLIP-ZERO`'s proof regime does not literally apply; I
  checked the identity numerically at the boundary (`q = 2,3`, `D0 = 1,2`)
  and it holds, and the scan covers it, so nothing depends on this.
- The separation route of Sec. 2.4 is a **sketch**: the boundary transcription
  is not displayed, and the note itself records that it does not close.

**Independent reproduction.** Block A enumerates every binary `q`-periodic
`p` and evaluates the definitional defect: `(5982 forms, 13990 off-orbit
zeros)` at the default bounds and `(20097, 59424)` with `--extended` -
exactly the packet's counts, with no positive value and no off-orbit zero at
`minperiod(p) = q`.

## 6. Item 5: the three refutations (PASS with repairs R-O3B6-1, R-O3B6-5)

I reproduce each pinned witness with the definitional defect.

- **C1 (`D0`-linearity).** `q = 3`, `rho = 1`, `k = 5`: the `-D` weights are
  `(w01,w02,w12) = (9/2, 9/2, 5/2)` at `D0 = 1` and `(15/2, 17/2, 13/2)` at
  `D0 = 2`, so the increment is `(3,4,4)` while `4 * 1_{<k>-cycle}` is
  `(4,4,4)`. The orbit-`k` parenthetical also reproduces (`q = 2`, `rho = 1`,
  `k = 4`: weight `2` at `D0 = 1`, `0` at `D0 = 2`). The refutation is
  genuine. **But** the displayed identity `w(D0) = 4D0 * 1_{<k>-cycle} + w(1)`
  is inconsistent already at `D0 = 1` (it would force `4 * 1_{<k>-cycle} = 0`);
  the statement actually tested is the increment
  `w(D0+1) - w(D0) = 4 * 1_{<k>-cycle}`, i.e. `w(D0) = 4(D0-1) 1 + w(1)`.
  **R-O3B6-5** restates it.
- **C2 (`D0`-monotonicity).** `q = 4`, `rho = 1`, `k = 6`: the increment form
  `D(D0=2) - D(D0=1)` has maximum `+2`, attained at mask `5`
  (`p = 0101`). Since `-D` would have to be nondecreasing in `D0` for the
  reduction, this refutes it. Exact.
- **C3 (domination by `rho = 0`).** `q = 3`, `D0 = 1`, `rho = 1`, `k = 4`:
  `D(5d) = -8 = -4D0 cut_A` on every `p` (and `cut_A(100) = 2`), while
  `D(5d+rho) - D(5d) = +2` at mask `1` (`p = 100`, `D(5d+rho) = -6`). Exact.
  It refutes the comparison, not the base statement (the value is still
  `<= 0`).

Both refutations that are about the base *form* are exact; C1's is about the
D0-dependence of the weights. None of them refutes the base statement.

## 7. Item 6: the closure claim (PASS with repair R-O3B6-3)

The note's Sec. 4 and its recommended next packet say that a proof of the
base statement on the full range `k < G0`, plus the `T > 5D0` kernel step,
would close `ROT-CLS-(1)` for `q ∤ m` at the lag `G-d`. Checking the pieces:

- For `k <= 4d+rho = G0-d`, Corollary RED telescopes
  `D_G = D_{G0} - (T-5D0) cut_A` (rotcls5 §4.1, proved from G-DIFF-POS), so
  the base statement gives `D_G <= 0`, and `D_G = 0` with `T > 5D0` forces
  `cut_A = 0` and hence `minperiod(p) | gcd(q,k) < q` for non-orbit `k`.
  Correct, and it uses the base at `G0` only.
- For `k > G-d`, FIX-K gives `D_G <= D_{G0,k0}` with
  `k0 = G0 - (G-k) in (4d+rho, G0)` non-orbit whenever `k` is; the base
  statement at `k0` gives `D_{G0,k0} <= 0`, equality only at
  `minperiod(p) < q`. Correct.
- **The gap.** For `T > 5D0` and `4d+rho < k <= G-d` (nonempty: Block E
  asserts it on `90` scanned instances), neither argument applies: RED needs
  `k <= G0-d` at the base, and FIX-K needs `K = G-k < d`. FIX-K preserves
  `K`, so no chain of FIX-K steps can connect such a `k` to a base with
  `K < d`. The interval is a genuine hole in the stated route.

So the correct narrowed statement is: base on `k < G0` covers `k <= 4d+rho`
via RED and `k > G-d` via FIX-K, and leaves `4d+rho < k <= G-d` open for
`T > 5D0`. Also note that the goal's base statement is stated for
`k <= 4d+rho` (Sec. 1) while the scan is for `k < G0`; the closure argument
uses the latter. **R-O3B6-3** narrows the note's Sec. 4, summary and
recommended-next-packet sentences.

The note's own local statements inside this route are correct: "for
non-orbit `k` one has `q ∤ K`" (since `K = G-k`), and `D_G = 0` with
`D_{G0} <= 0` indeed forces every step count to vanish.

## 8. Item 7: scope (PASS)

- `ROT-CLS-(1)` for `q ∤ m` is stated **OPEN** in the verdict table (row 9),
  Sec. 4 and the ledger; `O3` stays **OPEN**; no leaf is upgraded; milestone 2
  is not claimed.
- The repaired statements of earlier audits are used as repaired: the zone
  identity at its audited scope with R-O3RC3-3, the kernel lag `G-d`
  (R-O3RC3-6), `C`'s `D0`-independence only for `k < q` (R-O3R4-1 - this note
  does not claim any `D0`-independence), the narrowed `T`-propagation and
  reduction consequences (R-O3R4-2, R-O3R4-4), and the rotcls5 repairs
  R-O3R5-1..6 (the note does not reintroduce the literal `X_t`, the `D(25)`
  label or a `q = 2` claim).
- No merged theorem is contradicted: `ROT-CLS-ZERO` (`q | m`) is untouched;
  `SLIP-ZERO` is used consistently; the rotcls5 statement that the
  `G`-difference identity is false for `k > G-d` is not contradicted but
  refined (Theorem FIX-K gives the exact correction there).
- `E-ID`, `Q-BLOCK`, the no-kernel elimination, the cone search and the
  connectivity claims are not used.

## 9. Item 8: the packet verifier (PASS with caveats)

- **Rerun.** `python3 docs/research/verify_506_x10_o3_base6.py`:
  `60404` checks, `OK` (about `17` s here; the note records `13` s);
  `--extended`: `119953` checks, `OK`, `2m24s` (the note records `2m37s`).
  Per-block default: `A (5982 forms, 13990 zeros)`, `C` three items,
  `D 268 forms`, `Ds 230 forms`, `E` four items. `--mutate`: `7/7` caught.
  Peak memory `13.8` MB (measured).
- **Do the checks test the stated claims?** Yes in content: Block A evaluates
  every mask of the base statement and asserts nonpositivity and the kernel
  condition; Block D checks the `G`-independence, the `C`-step and the
  `Delta`-formula against exact form matrices; Block Ds checks the sign.
  Block E pins the regressions. The `C2`/`C3` witnesses are exact.
- **Mutation tests** (copies in `/tmp/opencode/base6/mut`, the committed file
  never modified): the seven built-in mutations are caught. Additional
  mutations I tried:

  | mutation | caught? |
  |---|---|
  | Block A range `q <= 10, D0 <= 2` reduced to `q <= 5, D0 <= 1` | **no** (count printed, not asserted) |
  | Block D range `q <= 5, D0 <= 2, T: 2` reduced | **no** |
  | Block Ds range `q <= 6, D0 <= 2` reduced | **no** |
  | Block A orbit condition inverted | yes |
  | Block A `minperiod(mask, q) < q` weakened to `<= q` | **no** (tautological) |
  | Block D e-invariance `t` range `q -> 1` | **no** |
  | Block D `Rem == Rem2` (G-independence) dropped | **no** |

  The misses are range reductions and a loop that is sampled at `q` values
  only; the totals are printed but never asserted, the known weakness of this
  verifier family. The checks that remain are non-vacuous. One more caveat:
  Block D compares `deltaD_formula` with the matrix difference only (the
  constant term is not compared); the constant term of this defect is zero,
  so this is harmless, but it is not checked.
- The note's `7/7` mutation claim is accurate, but three of the seven are
  near-tautological (the `minperiod` helper is mutated and tested directly,
  the pinned `m = 19` constant is mutated and tested directly, and the
  `< = 0` vs `< 0` mutation is caught only by the all-zero word). The
  substantive mutations (`k -> k+1` lag, cross-term factor, `cut_A` with
  `k+1`, the `R3` sign) are caught.

## 10. The note's 10-row verdict table

| row | claim | audit |
|---|---|---|
| 1 | base statement OPEN, COMPUTED for `q <= 12`, `D0 <= 3`, every `rho`, `k in [1,G0)` | correct (reproduced exactly) |
| 2 | `w(D0) = 4D0 1_{<k>-cycle} + w(1)` REFUTED | correct refutation of the increment form; the display is repaired (R-O3B6-5) |
| 3 | `-D` not monotone in `D0`, REFUTED at `q = 4, rho = 1, k = 6` | correct (mask `5`, `+2`) |
| 4 | `D(5d+rho) <= D(5d)`, REFUTED at `q = 3, D0 = 1, rho = 1, k = 4` | correct (mask `1`, `+2`) |
| 5 | Lemma E-FIX PROVED | correct |
| 6 | Theorem FIX-K PROVED | correct (R-O3B6-4) |
| 7 | FIX-MONO PROVED | correct |
| 8 | C-K-STEP PROVED | correct (R-O3B6-2 for the parenthetical) |
| 9 | `ROT-CLS-(1)` for `q ∤ m` OPEN | correct |
| 10 | O3 unchanged, OPEN, no leaf upgraded | correct |

## 11. Repairs applied

- **R-O3B6-1** (Sec. 2.4): at `q = 4`, `rho = 1`, `D0 = 1`, `k = 2`, `m = 25`
  the weights of `-D` are `-1/2` on `{1,2}`, `15/2` on `{1,3}` and `1/2` on
  `{0,3}`; the note said `-1/2` on both `{1,2}` and `{1,3}`. The balancing
  witness `p = 0101` (a cut positive edge `{0,3}` balanced by a cut negative
  edge `{1,2}`) is correct.
- **R-O3B6-2** (Sec. 3.3): the rotcls5 remainder is defined at fixed `k`; the
  displayed equality `D(G+q)-D(G)+cut_A = cut_A - 2#{...}` is the family step
  `k -> k+q`. At fixed `k` it fails at `q = 2`, `D0 = 1`, `rho = 1`, `T = 5`,
  `k = 10`, `p = 10` (`0 != -2`).
- **R-O3B6-3** (Sec. 4, summary, recommended next packet): the base statement
  on `k < G0` plus RED covers `k <= 4d+rho`; plus FIX-K it covers `k > G-d`;
  the intermediate range `4d+rho < k <= G-d` is covered by neither for
  `T > 5D0`. The goal's base range (`k <= 4d+rho`) and the scanned range
  (`k < G0`) are distinguished.
- **R-O3B6-4** (Sec. 3.2 proof): `G-2d = 3d+rho` is an equality only at
  `G0`; the general bound is `G-2d >= 3d+rho` (indeed `G-2d > 3d > K`).
- **R-O3B6-5** (verdict row 2, summary, ledger): the reduction actually
  refuted is `w(D0+1) - w(D0) = 4 * 1_{<k>-cycle}`; the displayed
  `w(D0) = 4D0 * 1_{<k>-cycle} + w(1)` is inconsistent already at `D0 = 1`.
- The O3 gap-map entry gains this audit's paragraph and AUDIT-STATUS.

No theorem, proof step or finite count changes otherwise.

## 12. Ledger

**Question.** Is the O3-base6 packet (`x10-o3-base6-506.md`, its verifier,
the O3 gap-map update) correct at its stated scope: the base statement at
`G0 = 5d + rho` and its three refuted reductions (COMPUTED only), Lemma
E-FIX, Theorem FIX-K, Corollaries FIX-MONO and C-K-STEP, the closure claim,
the scope, and the verifier?

**Result.** All eight items pass; five need repairs (R-O3B6-1 to R-O3B6-5).
Lemma E-FIX, Theorem FIX-K, Corollary FIX-MONO and Corollary C-K-STEP are
correct with complete proofs and are reproduced independently on every mask
of the scanned ranges. The base statement stays OPEN and is only COMPUTED;
my independent scan reproduces the packet's exact counts (`5982`/`13990`
default, `20097`/`59424` extended). The three reductions are refuted
exactly. The closure claim is narrowed: the `k`-interval
`4d+rho < k <= G-d` is not covered for `T > 5D0`. Two descriptive sentences
(the `m = 25` weights and the rotcls5-remainder parenthetical) and one
displayed formula (C1) are corrected. The verifier reproduces its counts and
`7/7` built-in mutations, with the range-assertion weakness noted.

**Epistemic class.** Independent audit by a different agent with a
from-scratch exact verifier; analytical re-derivation of E-FIX, FIX-K,
FIX-MONO and C-K-STEP; exact finite computation for the base scans and the
refutations (complete for the stated ranges, not proof beyond them). Not
Lean-checked.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; binary alphabet in
the defect and finite sections; `5m < 6L`; `G >= L` (`h >= d`, `m > 6d`) in
the two-arc sections; exact arithmetic; `p` ranges over every binary
`q`-periodic word.

**Evidence.** [verify_506_x10_o3_base6_audit.py](verify_506_x10_o3_base6_audit.py)
(`2,970,460` checks default, `33,029,696` with `--extended`, `OK`, about
`2m12s` extended, `13` MB peak; no code shared with the packet verifier),
the packet verifier rerun (`60404` / `119953` checks, `OK`, `7/7` mutations),
and the mutation table of Sec. 9.

**Failed approaches.** (i) A proof or an argument covering the gap
`4d+rho < k <= G-d`: none found - FIX-K preserves `K = G-k`, so it cannot
reach a base with `K < d`, and RED needs `k <= G0-d`. (ii) The note-literal
`m = 25` weights and the rotcls5-remainder parenthetical: refuted exactly.
(iii) The displayed C1 identity at `D0 = 1`: false; only the increment form
is meaningful. (iv) The packet verifier's range assertions: absent, so range
reductions are not caught.

**Recommended next packet.** (i) The base statement at `T = 5D0`, `k < G0`:
prove `D_{G0} <= 0` on the binary cube with the off-orbit kernel containment,
or find a counterexample at `minperiod(p) = q` (the scan enumerates every
`p`). (ii) The gap `4d+rho < k <= G-d` at `T > 5D0`: a different lag, or a
normalisation like the FIX-K one that also handles `K >= d`. (iii)
Alternatively `E-ID` for binary anagrams and the E-system forces the
`q`-orbit. (iv) Only then `h >= 2d` and `c = 3`.

**Branch and commit.** `research/506-s50-o3base6audit-20261217`, based on
`research/506-s50-o3base6-20261217` (`3f301536`) with `origin/optimal-noisy`
merged; this review, the audit verifier, the repaired note and the O3
gap-map audit update are committed there (signed commit, `Co-authored-by`
per AGENTS.md).

Overall for merge into `optimal-noisy`: **PASS with repairs R-O3B6-1 to R-O3B6-5 (applied on this audit branch); O3 stays OPEN.**
