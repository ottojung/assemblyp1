# Independent audit of `x10-o3-base10-506.md` (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit, 2026-12-18, PASS with repairs R-O3B10-1 to
R-O3B10-3.** The audited packet is [x10-o3-base10-506.md](x10-o3-base10-506.md)
(branch `research/506-s50-o3base10-20261218`, tip `87a78ae6`), with its
verifier [verify_506_x10_o3_base10.py](verify_506_x10_o3_base10.py) and the
O3 gap-map update. This review was written on branch
`research/506-s50-o3base10audit-20261218`, based on the packet branch with
`origin/optimal-noisy` merged. Issue #506, milestone 2, under the scope
lock in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
**O3 stays OPEN; no leaf is upgraded; milestone 2 is not complete.**

The independent verifier is
[verify_506_x10_o3_base10_audit.py](verify_506_x10_o3_base10_audit.py),
written from scratch for this audit with no code shared with the packet
verifier: words are integer bitsets and the defect is the *definitional*
ordered pair count `n_11(S,s) - n_11(T,s)` on the two length-`2m` circular
words `S = w v z`, `T = w w`, with the cut blocks computed by popcount of
masked rotations; quadratic forms are recovered by polarisation with exact
`Fraction`s and tested for semidefiniteness by exact elimination. Standard
library only, exact integers, no randomness, no floating point in any
decision. Default run: `6,922,046` checks, `OK`, about `110` s; `--wide`:
`21,087,729` checks, `OK`, about `4` min `51` s; peak memory `14` MB
(measured), far below `2 GB`.

## 0. Verdicts

| # | Item (packet) | Verdict |
|---|---|---|
| 1 | Theorem WIN-BASE: `D <= -D0 Q(rho) <= 0` at the window, kernel `minperiod \| gcd(q,rho,j)`; every proof line and hypothesis; counterexample search | **PASS with repair** R-O3B10-1: the theorem and every step except the Sec. 4.2 upper bound are correct; `w_a <= 3D0+2` and `w'_a >= 5D0-2` are false, the repaired bounds still give `w'_a >= 3D0` |
| 2 | WIN-BASE-EXT on `[2d, 3d+rho]`; the sharpness witness `q = 8`, `rho = 1`, `k = 2`, alternating `p` | **PASS**: `R3 = 0`, the weight bounds and the kernel hold on the whole range; the witness has `D = 0`, `Q = 8`, and `w'_0 = 1 < 3D0` there, so the strong bound provably fails below `2d` |
| 3 | Consequences: END-WINDOW at every `T*`, MID-WINDOW, the `ROT-CLS-(1)` instance at `s = G-d` | **PASS with repair** R-O3B10-2: END-WINDOW and the middle chain re-derived and reproduced; the Sec. 5.2 sentence "descends to `(T*, k*)` with `k* in [2d,2d+q)`" holds only for `T* > 5D0` |
| 4 | Failed approaches: the NSD observation, averaging over rotations, extending the cut count, `E-ID` by the `b`-form | **PASS with narrowing**: exact NSD confirmed for `q <= 8` but unproved (a finite observation); the `Y`/`M + L_rho` failures, the rotation non-invariance and the off-range weight failure are reproduced; the `b`-form route is not completed; "not diagonal in the interval basis" was not reproduced |
| 5 | Scope: O3 OPEN, no leaf upgraded, milestone 2 not complete, no repaired claim reintroduced, no merged theorem contradicted | **PASS** |
| 6 | The verifier: rerun; checks at the stated strength; non-vacuity by mutations | **PASS with repair** R-O3B10-3: `756540` checks, `OK`, `9/9` built-in mutations, 10 of 12 statement-level mutations caught; the docstring does not list Block F |

The note's own 12-row verdict table, row by row:

| # | Note's row | Audit |
|---|---|---|
| 1 | `2D = cut_T(s) - cut_S(s)` | **confirmed** (re-derived from `n_11 = \|X\|_1 - cut/2` and the anagram; scanned) |
| 2 | `cut_T(s) = 4D0 Q(rho)` | **confirmed** |
| 3 | block decomposition of `cut_S` | **confirmed** |
| 4 | `R3 = 0` at the window and on `[2d,3d+rho]` | **confirmed** (`R3` is nonzero outside, so the check has content) |
| 5 | weight bounds `w_a, w'_a >= 3D0` | **confirmed with repair R-O3B10-1** (the conclusion is right, the printed bound was not) |
| 6 | `E_F + E_H >= Q(rho)` | **confirmed** |
| 7 | Theorem WIN-BASE | **confirmed with repair R-O3B10-1** |
| 8 | Theorem WIN-BASE-EXT | **confirmed with repair R-O3B10-1** |
| 9 | Corollary END-WINDOW | **confirmed** |
| 10 | Corollary MID-WINDOW | **confirmed**; the case `k0 in (3d+rho, G0)` stays OPEN as stated |
| 11 | Base at `T = 5D0` on `[1,2d)` and `(3d+rho, G0)` | **OPEN, unchanged**; no counterexample in my hunt (Sec. 9) |
| 12 | `E-ID`, E-system, `ROT-CLS-(1)`, O3 / leaves | **OPEN / unchanged**, O3 OPEN |

AUDIT-STATUS: <<item 1 **PASS with repair** R-O3B10-1 (WIN-BASE re-derived line by line: 2D = cut_T - cut_S from the anagram, cut_T = 4 D0 Q(rho), the four-block identity with R3 = 0 at the window and on [2d,3d+rho], the weight rearrangement, E_F + E_H >= Q(rho) from B_rho = A_{rho-j}(B_j - B_{j-rho}), and the kernel both ways; the one wrong step is Sec. 4.2's upper bound, w_a <= 3D0+2 and w'_a >= 5D0-2 being false (pinned: q = 2, D0 = 1, rho = 1, K = 7, w_0 = 7; q = 2, D0 = 2, rho = 0, K = 11, w'_0 = 6), while the repaired w_a <= 5D0+2 (a < rho), w_a <= 5D0 (a >= rho) with the totals still gives w'_a >= 3D0; reproduced on every mask by a from-scratch bitset verifier: the full window battery q <= 10, D0 <= 2 (339952 forms), the bound at q <= 11, D0 <= 2 (835568) and ad hoc q <= 14, D0 <= 2 (11206640), the definitional kernel q <= 12, D0 <= 2 (2015216), the weights with both bounds q <= 12, D0 <= 3; no counterexample in any scanned range, equality cases exercised); item 2 **PASS** (WIN-BASE-EXT: R3 = 0, the weight bounds at K in [2d,3d+rho], cut_T k-independent and the kernel reproduced for q <= 9, D0 <= 2, every k (278496 forms); the sharpness witness q = 8, rho = 1, k = 2, alternating p has D = 0, Q = 8, and at the same point w'_0 = 1 < 3D0, so the bound is provably false below 2d); item 3 **PASS with repair** R-O3B10-2 (END-WINDOW re-derived from the audited WINDOW-BASE (i)-(iv) and WIN-BASE, kernel by equality propagation; reproduced definitionally for q <= 6, D0 <= 2, T <= 5D0+2; MID-WINDOW re-derived with the descent bookkeeping, reproduced on the middle range; but the descent lands in the window [2d,2d+q) only for T* > 5D0, at T* = 5D0 it lands at k0 in [2d,4d+rho]; the ROT-CLS-(1) instance at the lag s = G-d follows for h < 2d, rho != 0, primitive p; still OPEN: the base at T = 5D0 on [1,2d) and (3d+rho,G0), the E-system forcing); item 4 **PASS with narrowing** (the NSD observation is reproduced exactly for q <= 8 (203 form matrices, all NSD) but is a finite observation, not a proof; Y is not NSD on the cube and M + L_rho is not NSD as a form (17 of 203 cases); D is not rotation invariant (q = 3, D0 = 1, rho = 1, j = 2, p = 001: -9 against -7 for 010); the weight argument fails outside [2d,3d+rho] as pinned; the b-form route is not completed; the "not diagonal in the interval basis" sub-claim was not reproduced); item 5 **PASS** (O3 stays OPEN, no leaf upgraded, milestone 2 not claimed complete, no earlier-audited claim reintroduced, no merged theorem contradicted); item 6 **PASS with repair** R-O3B10-3 (packet verifier rerun 756540 checks, OK, 90 s, 9/9 built-in mutations; ranges match the note; 10 of 12 statement-level mutations caught, the removed kernel-converse check and a weakened Block D pin survive; the docstring does not list Block F); O3 stays **OPEN**>>

## 1. Method

- Read the packet note and verifier, the O3 entry of the gap map, the scope
  lock, and the `c = 2` chain at its repaired scope:
  [x10-o3-base9-506.md](x10-o3-base9-506.md) with its
  [review](x10-o3-base9-506-review.md), base8 with its review,
  base7/base6 with theirs, the `ROT-CLS-(1)` packets rotcls..rotcls5 with
  their reviews, and the imported statements at their audited scope
  (`TWO-ARC-CLASS`, `C2-FORM`/`C2-DEFECT`, the zone identity (R-O3RC3-3),
  `SLIP-ZERO`, `ROT-CLS-ZERO`, `E-SYSTEM`, E-FIX, FIX-K, FIX-K-GEN,
  FIX-MONO-GEN, C-K-STEP-GEN, G-DIFF-POS, CORNER-G, COMP-INV, CUT-CRIT,
  WINDOW-BASE, MID-CLOSED, RED).
- Re-derived WIN-BASE, WIN-BASE-EXT and the consequences by hand, checking
  for each step which import it uses and at which exact hypothesis.
- Wrote the independent verifier with different primitives (integer
  bitsets, popcount of masked rotations, exact `Fraction` elimination) and
  no shared code, then ran it at the default and the wide bounds.
- Reran the packet verifier unchanged (default and `--mutate`) and
  mutation-tested reduced copies in `/tmp/opencode/b10mut` (the committed
  file was never modified except the R-O3B10-3 docstring).
- Ran an independent Gray-code counterexample hunt (Sec. 9).
- Checked every row of the note's verdict table and the scope statements
  against the earlier audits.

## 2. Item 1: Theorem WIN-BASE

**Setting.** `p` binary `q`-periodic, `d = qD0`, `G = 5d+rho = qT+rho`,
`m = G+d`, `k = 2d+j`, `s = G-d`, `K = G-k = 3d+rho-j`,
`F(a) = p_{a+k}-p_a`, `H(a) = p_{a+k-rho}-p_a`, `e_x = F(x)` for `x < K`,
`e_x = H(x)` for `x >= K` (E-FIX).

- **Anagram and `2D = cut_T - cut_S`.** `|S|_1 = |w|_1+|v|_1+|z|_1 =
  |w|_1+|P|_1+|w|_1 = 2|w|_1 = |T|_1` because `z` is a rotation of `P` and
  `w = P ++ v`; with `n_11 = |X|_1 - cut_X/2` this gives the identity.
  Correct.
- **`cut_T = 4D0 Q(rho)`.** `T = ww` is `m`-periodic; for `t < 2d` (two
  full `d`-periods) the summand is `|p_t - p_{t+rho}|`, for `t >= 2d` it is
  `0` because `t+s-m = t-2d ≡ t (mod q)`. Correct.
- **Four blocks.** I recomputed all four ranges of `S = w v z` against
  `s = G-d`: `S_t = p_t` on `[0,m+d)` (using `m ≡ rho (mod q)`), the block
  `3D0 Q(rho)` on `[0,3d)`, `R2 = sum_{x<G-d} |e_x|` on `[3d,m+d)`,
  `R3 = sum_{x<d} |z_x - z_{x+s}|` on `[m+d,N-s)`, and
  `R4 = sum_{x=d}^{G-1} |e_x|` on `[N-s,N)` (there `S_{t+s-N} = p_{t+s-N}`
  and `t+s-N ≡ x (mod q)` because `q | d`; the note writes the intermediate
  residue `t-4d-rho`, which equals `x+2d` modulo `q`). Correct.
- **`R3 = 0`.** For `x < d` and `k in [2d,3d+rho]`: `x+k < 4d+rho < G`, so
  `z_x = p_{x+k}`; `x+s = x+4d+rho` and `(x+k+4d+rho) - G = x+k-d` lies in
  `[d, 3d+rho)`, so `z_{x+s} = p_{x+k-d} = p_{x+k}`. Correct. (`R3` is
  nonzero for other `k`, so the statement is not vacuous.)
- **Weight rearrangement.** `R2+R4 = sum_x c_x |e_x|` with `c_x = 2` on
  `[d,G-d)`, `1` on `[0,d) u [G-d,G)`, regrouped by residue because `F`,
  `H` are `q`-periodic. Correct; I recomputed `c` and the totals.
- **`E_F + E_H >= Q(rho)`.** `B_j - B_{j-rho} = A_{j-rho} B_rho`, so
  `B_rho = A_{rho-j}(B_j - B_{j-rho})`; `A` is an `L1` isometry and
  `Q(l) = ||B_l p||_1` for binary `p`. Correct.
- **The weight bounds (R-O3B10-1).** `t < D0` has `a+tq < d`, so
  multiplicity `1`; every `t in [D0,T]` (`T = max{t : a+tq < K}`) has
  `a+tq in [d,K) ⊂ [d,G-d)`, so multiplicity `2`; hence
  `w_a = D0 + 2(T-D0+1) >= 3D0`, and `T <= 3D0` (`a < rho`) or
  `T <= 3D0-1` (`a >= rho`), so `w_a <= 5D0+2` resp. `5D0`. The note's
  "at most one further position can be added, so `w_a <= 3D0+2`" is
  **false** (pinned: `q = 2`, `D0 = 1`, `rho = 1`, `K = 7` has `w_0 = 7`),
  and its consequence `w'_a >= 5D0-2` is **false** too (pinned: `q = 2`,
  `D0 = 2`, `rho = 0`, `K = 11` has `w'_0 = 6 < 8`). With the totals
  `8D0+2` (`a < rho`) and `8D0` (`a >= rho`) the repaired bounds give
  `w'_a >= 3D0`, which is what the proof needs. Repair R-O3B10-1.
- **Equality case.** If `D = 0` then `cut_S = cut_T = 4D0 Q` and
  `cut_S >= 3D0 Q + 3D0(E_F+E_H) >= 6D0 Q`, so `Q(rho) = 0` and every
  inequality is an equality; then `R2 = R4 = 0` gives `e = 0` on `[0,G)`,
  `F = 0` on the `K >= 2d+1 > q` positions `[0,K)` and `H = 0` on the
  `G-K >= 2d > q` positions `[K,G)`, so `F = H = 0` identically and
  `minperiod(p) | gcd(q,rho,j)`. Conversely the divisibility makes
  `F = H = 0` and `D = 0`. Both directions reproduced on every mask
  (`q <= 12`, `D0 <= 2` definitionally, `q <= 13`, `D0 <= 3` wide).
- **Hypotheses.** WIN-BASE is a standalone combinatorial statement: it
  never uses `L`, `m`, `5m < 6L` or `G >= L`; those enter only through the
  two-arc setting (`m > 6d`, `h >= d`) of the imported statements and the
  consequences. The binary hypothesis is used exactly for
  `Q = ||B p||_1` and the `minperiod` form of the kernel. Nothing is
  assumed silently: all indices are modulo `q`, and `q | d` is the normal
  form's hypothesis.

**Counterexample search.** No counterexample: the full battery up to
`q = 10` (`D0 <= 2`), the bound to `q = 14` (`D0 <= 2`, ad hoc), the
kernel to `q = 13` (`D0 <= 3`, wide), and the base statement on the open
ranges by Gray code (Sec. 9). The proof is complete after R-O3B10-1.

## 3. Item 2: Theorem WIN-BASE-EXT and the sharpness witness

- **EXT.** The four-block decomposition holds for every `k`; `R3 = 0` on
  `[2d,3d+rho]` is the calculation above; `cut_T` does not depend on `k`;
  `K in [2d,3d+rho]` is exactly the range of the weight bounds. The kernel
  proof is the same. Reproduced for `q <= 9`, `D0 <= 2`, every `rho` and
  every `k in [2d,3d+rho]` (`278496` forms), value and kernel both ways.
- **Sharpness witness.** `q = 8`, `rho = 1`, `D0 = 1`, `k = 2`,
  `p = 10101010`: the definitional defect is `D = 0` while `Q(rho) = 8`.
  Correct (pinned). I also computed the weights there:
  `K = 39`, `w_0 = 9` and `w'_0 = 1 < 3D0`, so the weight bound itself
  fails, not only the final bound; this is exactly why the same argument
  cannot be extended below `k = 2d`.

## 4. Item 3: the consequences

- **END-WINDOW.** At `T = 5D0+1`, WINDOW-BASE (iii) gives
  `D(G0+q,k) = D(G0,k) - cut_A(p)` for the window `k`; WIN-BASE gives
  `D(G0,k) <= 0`, and a zero forces `D(G0,k) = cut_A = 0`, hence
  `minperiod(p) | gcd(q,k)`, which is `< q` at a non-orbit `k`. WINDOW-BASE
  (i)/(ii)/(iv) then dominate every endpoint window point by
  `(5D0+1, k*)`, and the kernel propagates because every inequality is an
  equality at a zero and `k* ≡ k (mod q)`, `G0 ≡ G (mod q)`. Reproduced
  definitionally for `q <= 6`, `D0 <= 2`, `T in [5D0, 5D0+2]`, every
  window `k`, every `p` (`6912` forms).
- **MID-WINDOW.** The chain of MID-CLOSED gives `D(G,k) <= D(G*,k*)`.
  If `T* > 5D0`, END-WINDOW at `T*` closes it. If `T* = 5D0`, the landing
  is `(G0,k0)`, `k0 = G0-K in [2d,4d+rho]`; WIN-BASE-EXT closes
  `k0 <= 3d+rho` and the case `k0 in (3d+rho,G0)` stays OPEN (it is exactly
  the base statement there). Reproduced on the middle range
  (`4d+rho < k <= G-d`, `T in [5D0+1,5D0+2]`, `q <= 6`, `D0 <= 2`:
  `13824` forms), including the bookkeeping of the descent.
- **`ROT-CLS-(1)` instance.** `ROT-CLS-(1)` asks for `1 <= s < L` with
  `D_s(rot_k(P)) != 0` at non-orbit `k`. At `s = G-d` one has
  `s < L` iff `h < 2d` and `s >= 4d >= 1`; `q ∤ m` means `rho != 0`, so
  `gcd(q,rho,j) <= gcd(q,rho) < q`, and with `minperiod(p) = q` the kernel
  impossibility gives `D_s != 0` (indeed at every `k`, not only the
  non-orbit ones). Correct as far as it goes; the remaining `k` and the
  E-system forcing stay OPEN.

## 5. Item 4: the failed approaches

- **(i) NSD of the form matrix.** I tested the form matrix of `D(1)` at the
  window exactly (rational elimination) for `q <= 8`, every `rho`, `j`
  (`203` cases): all are NSD. This is a finite observation consistent with
  the note's numerical claim through `q = 24`, which I did not re-run; no
  proof exists and none is claimed. The supporting failures are real: `Y`
  takes positive values on the cube, and `M + L_rho` is not NSD in `17` of
  the `203` cases. I did not reproduce the sub-claim that the form is
  "not diagonal in the interval basis" (basis-specific and not used).
- **(ii) Averaging over rotations.** `D` is not rotation invariant: pinned
  `q = 3`, `D0 = 1`, `rho = 1`, `j = 2`, `p = 001` has `D = -9`, its
  rotation `010` has `-7`.
- **(iii) Extending the cut count.** Correct: the sharpness witness has
  the weight bound failing (`w'_0 = 1 < 3D0`), so the argument does not
  extend past `[2d,3d+rho]`, and the strong bound is false there.
- **(iv) `E-ID` by the `b`-form.** Not completed, no claim; nothing to
  check, and the note does not claim any advance.

## 6. Item 5: scope

O3 stays **OPEN** (gap-map `E16` keeps `LABEL: OPEN`), no leaf is
upgraded, milestone 2 is not claimed complete, and the note says so in its
status, item (3), row 12 and ledger. The note claims WIN-RED's reduction
"superseded", not contradicted, and I confirm the equivalence is
consistent with WIN-BASE (both directions now hold). No earlier repair is
reintroduced: `T*` is at the repaired range, the `rho = 0` boundary is left
to SLIP-ZERO, and the WIN-KERN wording stays at the repaired scope. No
merged theorem is contradicted (WIN-BASE is consistent with the base9
closed forms `-D0Q`, `-2D0Q`, `-4D0Q` and with X-NSD).

## 7. Item 6: the verifier

Rerun of `verify_506_x10_o3_base10.py`: `756540` checks, `OK`, `90` s,
`13` MB; `--mutate`: `9/9` caught, `OK`. Every range asserted in the code
matches the note's Sec. 8 (A `52208`, B `40416`, C `339952`, F `202728`),
and the pinned values of Block D reproduce in my independent verifier.

Statement-level mutations (reduced copies in `/tmp/opencode/b10mut`, never
the committed file):

| mutation | result |
|---|---|
| `R3` asserted `== 1` | caught |
| weight chain `+1` | caught |
| `E_F+E_H >= Q` `+1` | caught |
| bound `D <= -D0Q` strengthened by `1` | caught |
| affine law drops `Y` | caught |
| `cut_T` `+2` | caught |
| anagram sign flipped | caught |
| kernel direction inverted | caught |
| Block C `j` range reduced | caught |
| Block D pin weakened | **not caught** |
| kernel converse check removed | **not caught** |

The two survivors are removals of one-off assertions, not wrong statements;
every mutation that falsifies a stated claim is caught. The docstring did
not list Block F (R-O3B10-3).

Non-vacuity: on a subrange I counted `1618` weight-chain equalities,
`2940` `E_F+E_H == Q`, `1618` `D == -D0Q`, `668` zeros; the kernel branches
are exercised; `R3` is nonzero outside the range.

## 8. Repairs

- **R-O3B10-1** (note Sec. 4.2): `w_a <= 3D0+2` and `w'_a >= 5D0-2` are
  false; replaced by `w_a <= 5D0+2` (`a < rho`), `w_a <= 5D0` (`a >= rho`)
  and the derivation of `w'_a >= 3D0` from the totals. No theorem changes.
- **R-O3B10-2** (note Sec. 5.2): the descent lands in `[2d,2d+q)` only for
  `T* > 5D0`; at `T* = 5D0` it lands at `k0 in [2d,4d+rho]`.
- **R-O3B10-3** (packet verifier docstring): Block F was missing from the
  block list.

## 9. Counterexample hunt

Beyond the committed verifier I ran a Gray-code enumeration of the doubled
form matrix (cross-checked against the direct defect on a small range),
covering the base statement at `T = 5D0` on **every** `k in [1,G0)` -
including the OPEN ranges `[1,2d)` and `(3d+rho,G0)` - for `q <= 10`,
`D0 <= 4` and `q <= 12`, `D0 <= 2`, every `rho` and every binary
`q`-periodic `p`: the maximum defect is `0` and every zero at a non-orbit
`k` has `minperiod(p) < q`. No counterexample; this is evidence only.
The window bound was additionally scanned to `q = 14`, `D0 <= 2`
(`11,206,640` forms).

## 10. Ledger

**Question.** Is `x10-o3-base10-506.md` correct: does the cut-count
argument really prove Theorem WIN-BASE (the window base for every `D0`,
`D <= -D0 Q(rho)` with the exact kernel) and WIN-BASE-EXT, do the
consequences follow at the audited scopes, are the failed approaches and
the scope honest, and does the verifier test them at the stated strength?

**Result.** Yes, with three repairs. WIN-BASE is a correct theorem and the
proof is complete once the Sec. 4.2 upper bound is repaired (R-O3B10-1);
WIN-BASE-EXT is correct; END-WINDOW and MID-WINDOW follow (R-O3B10-2 is a
landing-range correction); the remaining open case is the base at
`T = 5D0` on `[1,2d)` and `(3d+rho,G0)`. **O3 stays OPEN; no leaf
upgraded; milestone 2 not complete.**

**Epistemic class.** Independent audit by a different agent with a
from-scratch exact verifier; analytical re-derivation of the theorem and
its consequences; exact finite computations complete only for the stated
ranges.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; binary alphabet;
`5m < 6L` and `G >= L` in the two-arc sections; exact arithmetic; `p`
ranges over every binary `q`-periodic word.

**Evidence.** [verify_506_x10_o3_base10_audit.py](verify_506_x10_o3_base10_audit.py)
(`6,922,046` checks default, `21,087,729` with `--wide`, `14` MB peak, no
code shared with the packet verifier), the packet verifier rerun
(`756540` checks, `OK`, `9/9` mutations), the statement-level mutation
table of Sec. 7, and the Gray-code hunt of Sec. 9.

**Failed approaches.** (i) An exact NSD proof of the `D(1)` form matrix:
not found (exact NSD verified on `q <= 8` only). (ii) Reproducing the
q = 24 numerical NSD observation: not attempted (the exact test is
expensive and the claim is numerical). (iii) Reproducing "not diagonal in
the interval basis": not done (basis-specific wording, not load-bearing).

**Recommended next packet.** (i) The base at `T = 5D0` on `[1,2d)` and
`(3d+rho,G0)` - the only remaining input of the middle-range closure.
(ii) `E-ID` and the E-system forcing the `q`-orbit. (iii) Then
`ROT-CLS-(1)` for `q ∤ m`, `h >= 2d` and `c = 3`.

**Branch and commit.** `research/506-s50-o3base10audit-20261218`, based on
the packet branch `87a78ae6` with `origin/optimal-noisy` merged; this
review, the audit verifier, the repaired note and verifier and the O3
gap-map AUDIT-STATUS are committed there (signed commit, `Co-authored-by`
per AGENTS.md).

Overall for merge into `optimal-noisy`: **PASS with repairs R-O3B10-1 to R-O3B10-3 (applied on this audit branch); O3 stays OPEN.**
