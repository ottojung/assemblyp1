# Independent audit of `x10-o3-rotcls3-506.md` (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit, 2026-12-17, PASS with repairs R-O3RC3-1 to
R-O3RC3-6.** The audited packet is [x10-o3-rotcls3-506.md](x10-o3-rotcls3-506.md)
(branch `research/506-s50-o3rotcls3-20261217`, tip `807869ec`), with its
verifier [verify_506_x10_o3_rotcls3.py](verify_506_x10_o3_rotcls3.py) and the
O3 gap-map entry. This review was written on branch
`research/506-s50-o3rotcls3audit-20261217`, based on the packet branch with
`origin/optimal-noisy` merged. Issue #506, milestone 2, under the scope lock
in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
**O3 stays OPEN; no leaf is upgraded; milestone 2 is not complete.**

The independent verifier is
[verify_506_x10_o3_rotcls3_audit.py](verify_506_x10_o3_rotcls3_audit.py),
written from scratch for this audit with no code shared with the packet
verifier: a popcount implementation of the defect (`b` kept as two bitmasks
`b+`/`b-`, the bracket sums as masked rotations) checked against a slow
per-position count; the Laplacian weights extracted by a fast Mobius
transform over `{0,1}^q` (the packet uses a recursive subset sum) and every
statement checked on all `2^q` words; the zone identity re-derived by hand
and checked term by term; the cycle Laplacian built from its edges and its
rank computed by exact rational elimination. Standard library only, exact
integers (rationals only where weights are compared), no randomness, no
floating point in any decision. Default run: `1255479` checks in about `2m23s`.
`--extended`: `2550772` checks in about `2m21s`. Peak memory `17` MB
(measured), far below `2 GB`.

## 0. Verdicts

| # | Item (packet) | Verdict |
|---|---|---|
| 1 | The refutation: negative weight (first `m = 25`) and disconnected positive graph (first `m = 28` for non-orbit `k`) | **PASS with repairs** R-O3RC3-1, R-O3RC3-2: both counterexamples reproduced exactly with exact rationals, and `m = 25` / `m = 28` are first occurrences over the full scan `m <= 40`, every `u`, every `k`; but the threshold wording is not monotone, and connectivity already fails for an orbit `k` at `m = 13` |
| 2 | The positive range `m <= 24`, exhaustive over every `u` and every `k` | **PASS**: `1983` forms reproduced; all weights nonnegative for every `k`, positive graph connected for every non-orbit `k`; row 3's "every `k`" for connectivity is false (see item 1) |
| 3 | The zone decomposition identity (labelled proved, `m > 6d`) | **PASS with repair** R-O3RC3-3: the identity holds exactly for every `u`, `k` and `p` with `m <= 40` (`1146196` checks); the proof's last step is wrong term by term (the correction is only proved in sum) |
| 4 | Negative semidefiniteness with kernel inside the words of period `< q`, `D_{G-d}(u^infty) < 0`, `m <= 40` / `m <= 64` | **PASS**: reproduced independently for every `u` and every non-orbit `k`, `m <= 40` (default) and `m <= 64` (extended, `8176` forms); correctly labelled COMPUTED, not a proof |
| 5 | The computed split `D = -T A_k - C` (`A_k` the cycle Laplacian of `<k>`) and the residue-counting proof sketch | **PASS with repairs** R-O3RC3-5, R-O3RC3-6: the slope is the cycle Laplacian (reproduced with a direct rank and edge-multiset computation); the uniform part of the sketch is exact but the closed form is COMPUTED only, and the sketch is incomplete (see §5) |
| 6 | Scope: `ROT-CLS-(1)` for `q ∤ m` OPEN, goals (2)-(4) not started, O3 OPEN, no leaf upgraded, no earlier claim reintroduced, no merged theorem contradicted | **PASS** |
| 7 | The verifier: rerun, and its checks test the stated claims and are not vacuous | **PASS with repairs** R-O3RC3-6 and caveats: `45865` checks default and `1341158` with `--extended`, `OK`; `8` of `11` mutations caught, the Block F kernel regression tested the wrong lag |

AUDIT-STATUS: <<item 1 **PASS with repairs** R-O3RC3-1, R-O3RC3-2 (the `m = 25` weights `w_01 = 0`, `w_02 = 17/2`, `w_03 = 1/2`, `w_12 = -1/2`, `w_13 = 15/2`, `w_23 = 0` and the `m = 28` weights `w_02 = w_13 = 10` are reproduced with exact rationals; they are first occurrences over the full scan `m <= 40`, every `u`, every `k`; but the thresholds are not monotone: no negative weight at `m = 28` and no disconnected non-orbit positive graph at `m = 29`, and for an orbit `k` the positive graph is already disconnected at `m = 13`, `L = 11`, `d = 2`, `u = 1`, `k = 1`); item 2 **PASS** (the `m <= 24` scan reproduces `1983` forms: nonnegative for every `k`, connected for every non-orbit `k`); item 3 **PASS with repair** R-O3RC3-3 (the zone identity is exact for every `u`, `k`, `p`, `m <= 40`; the proof's termwise step `Delta_j (p_{j+r}+p_j) = p_{j+r}^2 - p_j^2 = 0` is false for binary `p`, the true term is `Delta_j`, and only the sum vanishes); item 4 **PASS** (negative semidefiniteness and kernel containment reproduced for `m <= 40` and `m <= 64`; finite evidence only); item 5 **PASS with repairs** R-O3RC3-5, R-O3RC3-6 (the `G`-slope of `w` is the cycle Laplacian of `<k>`, with `sum_{i<j} a_ij (p_i-p_j)^2 = sum_c (p_c-p_{c+k})^2`, no factor `1/2`; the uniform part of the residue counting is exact but the slip correction is not transcribed, so the closed form is COMPUTED only); item 6 **PASS** (`ROT-CLS-(1)` for `q ∤ m` stays OPEN, goals 2-4 not started, `O3` stays OPEN, no leaf upgraded, `E-ID` is not used as proved, `ROT-CLS-ZERO` is not contradicted); item 7 **PASS with repairs** (packet verifier rerun: `45865` checks default, `1341158` with `--extended`, `OK`; `8` of `11` mutations caught, not caught: the Block F kernel lag `21-4-4 = 13` instead of the stated `G-d = 17` (repaired to `G-d`), a reduced `k` range in Block A, and reduced bounds in `main`, since per-block counts are printed but never asserted); `O3` stays **OPEN**>>

## 1. Method

- Read the packet note and verifier, the O3 entry of the gap map, the scope
  lock, and the notes it builds on at their repaired scope: the
  `c = 2` chain [x10-o3-rotcls2-506.md](x10-o3-rotcls2-506.md) and its review
  [x10-o3-rotcls2-506-review.md](x10-o3-rotcls2-506-review.md) (repairs
  R-O3RC2-1..5), with `C2-DEFECT`/`C2-FORM` ([x10-o3-c2-506.md](x10-o3-c2-506.md)),
  Lemma D-D and Theorem ROT-CLS-ZERO ([x10-o3-rotcls1-506.md](x10-o3-rotcls1-506.md)).
- Re-derived the zone identity by hand (fixing its last step, R-O3RC3-3),
  the uniform part of the residue counting, the cycle-Laplacian slope, and
  the kernel containment statement.
- Wrote the independent verifier with its own conventions (doubled integer
  weights, popcount defect, Mobius extraction).
- Ran the packet verifier unchanged at both bounds, and mutation-tested it
  on copies in `/tmp` (the committed file was never modified except the
  Block F lag repair).

## 2. Item 1: the refutation (PASS with repairs)

**Reproduced exactly.** At `m = 25`, `L = 21`, `d = 4`, `u = 1000`, `k = 2`
(`q = 4`, `G = 21`, `s = 17`, non-orbit) the unique rational weights are
`w = {01:0, 02:17/2, 03:1/2, 12:-1/2, 13:15/2, 23:0}`, and
`D_{G-d}(u^infty) = -9`; also `D_{L-1} = 0`. At `m = 28`, `L = 24`, `d = 4`,
`u = 1000`, `k = 2` (`G = 24`, `s = 20`) the weights are `w_02 = w_13 = 10`,
all others `0`, with components `{0,2}` and `{1,3}`; `D_{G-d} = -10` and
`D_{L-1} = 0`. The representation is unique because the functions
`(p_i - p_j)^2` are linearly independent on `{0,1}^q` (rank `q(q-1)/2` for
`2 <= q <= 8`, checked exactly).

**Thresholds are first occurrences, not monotone ranges (R-O3RC3-2).** My
scan of every `G >= L` instance with `5m < 6L`, `1 <= G-d < L`, every `u`
and every `k`, `m <= 40`, gives first negative weight at `m = 25` and first
disconnected positive graph for a non-orbit `k` at `m = 28`, matching the
packet. But it also gives **no** negative weight at `m = 28` and **no**
disconnected non-orbit positive graph at `m = 29` (disconnectedness recurs
only at `m = 32, 36, 38, 40`). "From `m = 25` on" / "from `m = 28` on" is
therefore narrowed to "first at". I did not find any `m <= 24` failure.

**Connectivity for orbit `k` (R-O3RC3-1).** The positive graph for
`m = 13`, `L = 11`, `d = 2`, `u = 1`, `k = 1` (`q = 2`) has `w = 0`, hence two
components. The note's Sec. 3 restricts connectivity to non-orbit `k`, but
verdict row 3, the introductory paragraph and the ledger said "every `k`";
they are narrowed. Nonnegativity does hold for every `k`.

**Also checked.** The packet's parenthetical that the rotcls2 verifier's
`laplacian_data` returns `None` at this instance: I ran that function on
`m = 25`, `d = 4`, `u = 1000`, `k = 2` and it returns `None`.

## 3. Item 2: the surviving range `m <= 24` (PASS)

Exhaustive over every `u` and every `k`: `1983` forms (exactly the packet's
count, and it equals `sum_m sum_h sum_d (m-d) 2^d` computed directly). For
every form the shape is a pure Laplacian (no constant, no degree `>= 3`
part, linear part the Laplacian one), all doubled weights are `>= 0`, and
`{w > 0}` is connected for every non-orbit `k`. No earlier failure than
item 1's exists in this scan. The orbit-`k` connectivity exception is
item 1's R-O3RC3-1.

## 4. Item 3: the zone decomposition (PASS with repair)

**Statement checked.** For `m > 6d`, `s = G-d`:

```
D_s = sum_{j<d} Delta_j e_{G-2d+j} + sum_{t<d} e_t (p_t + p_{t+r})
    + sum_{t<d} e_t e_{G-d+t} + 2 sum_{t=d}^{G-2d-1} e_t p_{t+d}
    + sum_{t=G-2d}^{G-1} e_t (p_{t-r} + p_t),
```

all `p` and `Delta` indices modulo `d` (equivalently modulo `q`).

**Reproduced exactly** for every `u`, every `k`, every binary `q`-periodic
`p` and every instance with `m <= 40`: `1146196` checks, all equal to
`C2-DEFECT`. The ranges and the `Q_s` split in the proof are correct.

**Repair R-O3RC3-3.** The proof's last sentence claims
`Delta_j (p_{j+r} + p_j) = p_{j+r}^2 - p_j^2 = 0` for binary `p`. The first
equality is right, but binary `p` gives `p_{j+r}^2 - p_j^2 = p_{j+r} - p_j`,
which is `Delta_j`, not `0` (e.g. `q = 3`, `r = 1`, `p = 101` gives
`Delta_0 = p_1 - p_0 = -1`). The intended argument is that the sum over
`j < d` vanishes because `Delta` is `q`-periodic with `sum_{j<q} Delta_j = 0`.
The identity (and its proof up to the last step) is unaffected; only that
sentence is corrected.

## 5. Item 4 and item 5: negative semidefiniteness, the slope and the sketch

**Item 4 (PASS).** For every `G >= L` instance, every `u` and every
non-orbit `k`, `D_{G-d}(p) <= 0` on all `2^q` words, every zero has
`minperiod(p) < q`, and `D_{G-d}(u^infty) < 0`: reproduced for `m <= 40`
(default, `1175` forms / `24520` separations) and `m <= 64` (extended,
`8176` forms, `1296330` separations). This is labelled COMPUTED in the note
and is finite evidence, not a proof; I agree with that label. The kernel
statement is correctly stated only as a containment: `m = 25`, `d = 4`,
`k = 19` has `D_{G-d}(0101 periodic) = 0` with `gcd(4,19) = 1`.

**Item 5 (PASS with repairs).** The computed slope is the cycle Laplacian
`a` of `<k>`: reproduced for `q <= 7`, `d in {q, 2q}`, every `rho`, every
`k != 0` and the first `4` values of `T` (`9732` weight comparisons), where
the weights depend on `G` affinely with slope exactly `a_ij`. The kernel of
`a` has dimension `gcd(q,k)` (checked by exact rank), and
`sum_{i<j} a_ij (p_i-p_j)^2 = sum_c (p_c-p_{c+k})^2` for every `p`
(R-O3RC3-5: the note had `(1/2)` on the right; at `q = 3`, `k = 1`,
`p = 100` both sides are `2`). Note that `a` has `q` edges counted with
multiplicity, so `a_ij > 1` is possible (`q = 2` has `a_01 = 2`).

**The residue-counting sketch has a gap.** The uniform part
`e_t = p_{t+k} - p_t` of the zone identity reproduces the displayed formula
exactly for every `p` at `m <= 24` (`9222` checks):

```
D_uni = 2 (S_k - |p|) (G - d - rho) / q + 2 sum_{c<rho} (p_{c+k} p_c - p_c),
```

including the partial-period boundary sum. But `D_uni` is not the closed form:
at `m = 25`, `d = 4`, `k = 2`, `q = 4`, `p = 1000100010001...` one has
`D_uni = -10` while `D_{G-d} = -9`; the slip corrections are nonzero, are
not transcribed by hand, and the note itself labels the closed form
COMPUTED, not proved. Also `D_uni` alone is not a Laplacian shape at
`m = 27`, `d = q = 4`, `k = 2` (the Breitbart/Mobius extraction returns
`None`), so the slope argument needs the slip. I did not complete the
sketch: the missing step is exactly the slip-correction bookkeeping
(`e_t = p_{t+k-rho} - p_t` for `t >= G-k`) summed over the five ranges.

## 6. Item 6: scope (PASS)

`ROT-CLS-(1)` for `q ∤ m` is stated OPEN; goals (2)-(4) are stated not
started; O3 is OPEN and no leaf is upgraded; the note uses `E-SYSTEM` as
proved and `E-ID` as computed only (R-O3RC2-1), confines the no-kernel claim
to `a0 = 1` (R-O3RC2-2) and the uniform coefficient to
`2 (sum_c p_c) sum_t e_t` (R-O3RC2-3); `ROT-CLS-ZERO` (`q | m`) is not
contradicted (the note's negative-definiteness scan is off the `q`-orbit and
on `q ∤ m` instances where `m` is typically not divisible by `q`). No merged
theorem is contradicted.

## 7. Item 7: the verifier (PASS with repairs and caveats)

- Rerun unchanged: `45865` checks, `OK`, about `7` s (default); `1341158`
  checks, `OK`, about `92` s (`--extended`). Per-block default:
  `230/8/1983/24520/12976/11`.
- Mutation tests (on copies): caught: the `m = 28` component count, the
  strictness of nonnegativity, connectivity restricted to non-orbit `k`,
  the strictness of nonpositivity, the kernel condition, the slope sign, the
  pinned weights. **Not caught**: the Block F kernel regression used
  `s = 21-4-4 = 13` instead of the stated `s = G-d = 17` (both vanish; R-O3RC3-6,
  repaired to `G-d`), a reduced `k` range in Block A, and reduced bounds in
  `main`, because per-block counts are printed but never asserted.
- The checks are not vacuous: each block's constraints fail under the
  mutations above (except the three listed).

## 8. Repairs applied

- R-O3RC3-1: connectivity of `{w > 0}` is stated only for non-orbit `k`
  (verdict row 3, the introductory paragraph, the ledger); the orbit-`k`
  counterexample `m = 13`, `L = 11`, `d = 2`, `u = 1`, `k = 1` is added to
  Sec. 2.2 and to verdict row 2.
- R-O3RC3-2: "from `m = 25` on" / "from `m = 28` on" are narrowed to first
  occurrences (the title, verdict rows 1-2, Sec. 2.3, the ledger), and the
  failed-approaches line `m = 27` is corrected to `m = 28` for the non-orbit
  positive graph.
- R-O3RC3-3: the last step of the Sec. 4.1 proof is corrected (the termwise
  value is `Delta_j`, and only the sum vanishes).
- R-O3RC3-4: the false sentence "Block B-F use the identity" is replaced by
  the true statement that the packet blocks use `C2-DEFECT` and that the
  identity is checked in the audit verifier.
- R-O3RC3-5: the factor `1/2` in the Sec. 4.3 edge-sum identity is removed.
- R-O3RC3-6: Block F of the packet verifier now uses `s = G - d`.
- The O3 gap-map entry gains this audit's AUDIT-STATUS.

Overall for merge into `optimal-noisy`: **PASS with repairs; O3 stays OPEN.**

