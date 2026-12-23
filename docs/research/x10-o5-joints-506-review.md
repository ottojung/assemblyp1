# Independent audit: x10-o5-joints-506 (O5 joints, corrected `T4` decomposition, weighted pair mass, `B = L`, `eps = 1/20`)

Status: **independent audit research note; every packet item passes after
the repairs R-O5JT-1 and R-O5JT-2 (applied on this audit branch). No closure
is claimed, no general lower bound is proved, the universal O5 statement
stays OPEN, and it is not Lean-checked. O5 stays OPEN.**

Session 51, 2026-12-23, branch `research/506-s50-o5jointsaudit-20261223`,
based on `origin/research/506-s50-o5joints-20261223` at
`b29ae4f1dac8212e6143d72e79232724b069ec9b` (note
[x10-o5-joints-506.md](x10-o5-joints-506.md), verifier
[verify_506_x10_o5_joints.py](verify_506_x10_o5_joints.py)), with
`origin/optimal-noisy` merged first (it is already an ancestor of the target
tip through the target's own merge `a679c114`, so the merge is a no-op).
Exactly `eps = 1/20` symmetric substitution; no other noise rate is
considered. The scope is the one of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2) at the slice `B = L` of the `X10'` branch; the estimator is blind
to `h` and `B`, the target is `N_A <= C N*(B,L,delta)` uniformly in `B >= L`
and `0 < delta <= 1/8`, and no `B > L` claim is made or audited here.

Context read first on `origin/optimal-noisy`: the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); the O5/E23
section of [m2-gap-map-506.md](m2-gap-map-506.md) (E23 OPEN); the target note
and verifier; [x10-o5-massfix-506.md](x10-o5-massfix-506.md) with
[x10-o5-massfix-506-review.md](x10-o5-massfix-506-review.md) (R-O5MF-1..6);
[x10-o5-s3near-506.md](x10-o5-s3near-506.md) with
[x10-o5-s3near-506-review.md](x10-o5-s3near-506-review.md) (R-O5S3N-1..3).
Only repaired/audited forms are used as imports, and this audit re-opens no
imported statement.

Independent verifier (this audit):
[verify_506_x10_o5_joints_audit.py](verify_506_x10_o5_joints_audit.py) (my own
code, no shared code, no repository module imported, Python standard library
only, no numpy, exact `Fraction`/integer arithmetic, no randomness, one
process). Result: `118 checks, 0 failed`, `OK`, 182 s, 231 MB peak memory
(well under 1.5 GB). It contains my own engines written from the definitions:
an agreement-run staircase for a single origin, a rotation trie/failure
matcher, and a first-hit-booking scan DP with a sliding hit mask; all are
validated exhaustively against literal enumeration of every read on short
circular words. It then independently reproduces the whole `F1_140` record of
the note, including the exact `T4` and the improved bounds.

Target verifier rerun: `python3 docs/research/verify_506_x10_o5_joints.py`
=> `514 checks, 0 failed`, `OK`, 301-304 s, 471 MB peak memory. It imports
only `itertools`, `math`, `os`, `sys`, `time`, `collections` and `fractions`;
numpy is not involved.

## 0. Verdicts

AUDIT-STATUS: <<Independent audit `o5jointsaudit-20261223` (2026-12-23), [x10-o5-joints-506-review.md](x10-o5-joints-506-review.md) §0. Verdicts: item 1 **PASS** (the corrected T4 decomposition is correct and the W formula is exact); item 2 **PASS** (the S_3 bound 0.077643756942676 is honestly reported against the window 0.068582396570...: not closed); item 3 **PASS** (audited imports, no numpy, no axiom/sorry/admit); item 4 **PASS** (O5/E23 stay OPEN, exactly eps = 1/20); item 5 **PASS with repairs** R-O5JT-1 (the ledger's 483 checks are 514) and R-O5JT-2 (the averaging step of Theorems 4.1/4.2 is spelled out). Independent verifier `verify_506_x10_o5_joints_audit.py` (my own code, no shared code, no repository module imported, stdlib only, exact fractions, 118 checks, 0 failed, OK, 182 s, 231 MB peak) validates the engines exhaustively on short words and independently reproduces every F1_140 value of the note (T4 exact, Xbar, W, M_req < 1/60, the T2/T3/S_3 bounds). O5 stays **OPEN**; no milestone or lower bound is claimed.>>

| Item | Claim audited | Verdict |
|---|---|---|
| 1 | The restructured moment DP accumulating `X`-weighted pair masses is correct, or the corrected decomposition without close-pair overcount is correct (plus the exact `W` formula and the base cases) | **PASS** (the decomposition route is delivered and correct; the `W` formula is exact) |
| 2 | The rigorous `S_3` bound is honestly reported against the window; no false O5 closure | **PASS** |
| 3 | Imports at audited scope; no numpy; no new axiom/sorry/admit | **PASS** |
| 4 | O5/E23 remains OPEN; no label or milestone upgrade; exactly `eps = 1/20` | **PASS** |
| 5 | Verifier reruns with pinned, non-vacuous checks; a small independent audit verifier exists | **PASS with repairs R-O5JT-1, R-O5JT-2** |

### Item 1: the corrected `T4` decomposition, the `W` formula and the base cases (PASS)

The note delivers the second of the two named routes ("a corrected
decomposition without close-pair overcount"); the first (a restructured
moment/trace DP accumulating `X`-weighted pair masses) is not delivered, and
the note says so. What is delivered is correct.

Theorem 2.1 is re-derived here. On a far triple the close graph has components
that are singletons, edges, paths or triangles. `0` is far from every far
origin, so `P[O_0 O_x O_y O_z] = p_loc P[O_x O_y O_z]` by (I-Z). A single-edge
triple `{b,c}` plus isolated `d` has three pairwise disjoint hit windows
around `b,c,d`, so its probability is `P2(b,c) f(d)` (this is `E1`). For
`M_y = E[1_{O_y} C(k_y,2)]`, a pair `{x,z}` counted at `y` is a path with
middle `y` when `x,z` are far apart and a triangle when they are close;
every path is counted at its unique middle and every triangle at each of its
three vertices, hence `E2 + 3 E3 = sum_y M_y`. For `R_x`, every pair counted
in `(x, x+30]` is automatically pairwise close, and a triangle's three origins
lie in an arc of length at most 30 (its two smaller gaps are each at most 30
and their sum is the pairwise distance of the arc ends), so each triangle is
counted exactly once, at its leftmost origin: `E3 = sum_x R_x`. Hence
`T4 = p_loc (E1 + sum_y M_y - 2 sum_x R_x)`. No step uses an unaudited
statement.

The recurrence and base cases of the moment accumulator are checked
exhaustively against literal read enumeration on short circular words
(`L = 8, 9`, `w = 2`, and `L = 9`, `w = 3`): single-origin staircase, joint
origins, anchored/filtered two-sided and one-sided `C(k,t)` moments. At a
larger toy (`L = 35`, `w = 5`) the identity is checked against the direct
triple sum, and the moment accumulator against explicit pair sums of `M_y` and
`R_x`. At `F1_140` my independently computed `sum_y M_y` and `sum_x R_x`
equal the note's displays.

The `W` formula is exactly the `W` of massfix Section 5.3:
`W = 60 NNSUM + 60 NFCLOSE + sum_{b<c} P[O_0 O_b O_c] X_{b,c}`, and
`P[O_0 O_b O_c] = p_loc P2(b,c)` because `0` is far from far `b,c`; the note's
`p_loc sum P2 X` form is the same number. Reproduced exactly:
`W = 5.781691547683492...`. The weighted mean `Xbar = 74.898621169777550...`
is independently reproduced and is not the unweighted mean
`71.393611540443...` (massfix Section 3), as the note says.

### Item 2: honest reporting of the `S_3` bound (PASS)

Independently reproduced: `T2 <= 0.005026827563237` (disjoint part exactly
`0.002894131396569749`, close part at most `0.002132696166667`),
`T3 <= 0.046967429357429`, `T4 = 0.019376637889487` exactly, hence
`S_3 <= 0.077643756942676`. The window end is the audited exact-input bracket
`[0.0685823965707651, 0.0685823965707656]`, so the bound is above it by at
least `0.009061360371910`: the window is **not** closed at `F1_140`, and the
note says so in its status, result, Section 5 and ledger ("not closed",
"O5 stays **OPEN**", "no milestone is completed", "no general lower bound").
No closure is claimed. The bound is rigorous given the audited imports: the
`T2`/`T3` close terms use the repaired per-origin mass `1/60` (massfix
Theorem 4.1 with R-O5MF-2) and the exact counts, and `T4` is exact.

### Item 3: imports, numpy, axioms (PASS)

Every import of the note's Section 1 table is an audited O5 statement at its
repaired scope: (I-MF) with R-O5MF-1..6, (I-S3N) with R-O5S3N-1..3, (I-O3C)
with R-O5O3C-1..4, (I-O4) with R-O5O4-1..5, (I-OK) with R-O5O5-1..3,
(I-S3UB) with R-O5S3-1..2, plus (I-PV) and (I-Z). The window end used is the
exact-input bracket (R-O5S3N-2 / R-O5O3C-3), not the superseded `...361`
value; the count `X <= 89` is massfix Corollary 3.2 (R-O5S3N-1). No unaudited
statement is used as a premise. The target branch changes only the note and
the verifier (no Lean file, no `AssemblyP1` change), so no axiom, `sorry` or
`admit` is introduced; the verifier imports no numpy (checked by my `[0]`).

### Item 4: O5/E23 status (PASS)

O5/E23 stays OPEN: the note repeats "O5 stays **OPEN**", "no milestone is
completed" and "no general lower bound is claimed", and the E23 entry keeps
its OPEN label (this audit appends an AUDIT-STATUS only, no upgrade).
Exactly `eps = 1/20` is stated throughout; no other noise rate appears.

### Item 5: verifiers (PASS with repairs R-O5JT-1, R-O5JT-2)

Target verifier: reruns as `514 checks, 0 failed, OK` in about 5 minutes. Its
checks are pinned and non-vacuous: `[A]` exhaustive literal validation of
`hit_prob`, `joint_prob` and `window_moment` (two-sided, one-sided, anchored,
filtered) and of the full `T4` decomposition at two widths; `[B]` the
`F1_140` displays and the exact `S_2` decomposition; `[C]` the exact `T4` and
its comparison with the pair-overcount and massfix bounds; `[D]` the exact
weighted mass, `W` and `M_req < 1/60`; `[E]` the `T2`/`T3`/`S_3` bounds and
non-closure; `[F]` the 22 pinned displays (every table row except the
imported window end) plus three semantic mutations (OPEN label, `T4` and
`S_3` decimals). Some individual checks are weak
(nonnegativity in `[C]`, the `30 <= mean_X <= 89` bracket in `[D]`), but each
is backed by a display pin in `[F]`.

- **R-O5JT-1 (check count in the ledger; applied to the note).** The note's
  ledger said `verify_506_x10_o5_joints.py` performs `483` checks. The
  verifier is unchanged since its only commit and reports `514 checks,
  0 failed`. The count is corrected to 514.
- **R-O5JT-2 (the averaging step of Theorems 4.1 and 4.2; applied to the
  note).** The notes write `P[O_c | O_0 O_a O_b] <= 1/60` as if it followed
  directly from (I-MF). (I-MF) bounds `P[O_c | W]` for a realised set `W` of
  fixed alignment-window letters: `1/60` if `c` is outside `W` (since `c` is
  far, `Z[c] != C`), and `0` if `c` lies in `W` (the fixed letter is
  `Z[c-d] != C` because the unique `C` is at 0 and `c != d`). Averaging over
  the realisations of `W` gives the displayed conditional bound. The
  inequality was already correct; the proof sentence now spells out the
  conditioning.

## Recorded observations (not repairs)

- Every one of the 22 computable displayed values of the note's Section 3
  table (all rows except the imported window end) is the correct rounding of
  the exact value at its printed precision (0 truncations according to my pin
  classification). The note's Section 3 statement that the displays are
  rounded is accurate.
- The context exact `S_3 = 0.066372967749...` of massfix Section 5.4 (not a
  premise) is consistent with the bound `S_3 <= 0.077643756942676`.
- The "`T2` is nearly so" phrase is informal: the certified close part of
  `T2` is `0.002132696166667` of the `0.005026827563237` bound.
- The trace-DP obstruction (949 forward states, about `3.6 x 10^8` pairing
  visits) is a failed-approach record, not a premise; it is not independently
  reproduced here.

## Recorded limitations of this audit

The imported audited statements (I-PV, I-Z, I-O3C, I-O4, I-OK, I-S3UB,
I-S3N, I-MF) are used as the mathematical framework; their concrete `F1_140`
values are independently reproduced here, but their proofs are not re-audited.
The window-end bracket is imported audited and not rederived. The trace-DP
state count and cost are not checked. Runtime and memory are single
measurements on this machine.

## Files

- [x10-o5-joints-506.md](x10-o5-joints-506.md) (R-O5JT-1, R-O5JT-2 applied)
- [verify_506_x10_o5_joints.py](verify_506_x10_o5_joints.py) (unchanged)
- [verify_506_x10_o5_joints_audit.py](verify_506_x10_o5_joints_audit.py) (my independent audit verifier, 118 checks)
- [x10-o5-joints-506-review.md](x10-o5-joints-506-review.md) (this review)
- [m2-gap-map-506.md](m2-gap-map-506.md) (O5/E23 audit status appended; O5 remains OPEN)

## Required checks

- `python3 docs/research/verify_506_x10_o5_joints.py` => `514 checks, 0 failed`, `OK`
- `python3 docs/research/verify_506_x10_o5_joints_audit.py` => `118 checks, 0 failed`, `OK`
- `python3 docs/research/verify_506_m2_gap_map.py` => `OK`
- `python3 scripts/check-research-docs.py` => `research documentation integrity checks passed`

Overall for merge into `optimal-noisy`: **PASS with repairs R-O5JT-1..R-O5JT-2 (all applied on this audit branch). The corrected `T4` component decomposition, the exact weighted pair mass and the `W` formula are independently reproduced, as are the improved `T2`, `T3` and `S_3` bounds; the window is not closed and O5 remains OPEN (E23).**
