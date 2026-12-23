# Independent audit: x10-o5-joint3-506 (O5 at `B = L`: pair ledger, three-term target, run-class clustering term, `eps = 1/20`)

Status: **independent audit research note; every item passes after the repairs
R-O5J3-1--R-O5J3-5 (applied on this audit branch). No closure is claimed, no
general lower bound is proved, the universal O5 statement stays OPEN, and it is
not Lean-checked. O5 stays OPEN.**

Session 51, audit packet `o5joint3audit`, 2026-12-23, branch
`research/506-s50-o5joint3audit-20261223`, based on
`origin/research/506-s50-o5joint3-20261223` at
`4367a8213c35562235b247ef8a2f055fc62d2e01` (note
[x10-o5-joint3-506.md](x10-o5-joint3-506.md), verifier
[verify_506_x10_o5_joint3.py](verify_506_x10_o5_joint3.py)), with
`origin/optimal-noisy` merged first (`ec3aa7aa`; it is already an ancestor of
the target tip, so the merge is a no-op). Exactly `eps = 1/20` symmetric
substitution; no other noise rate is considered. The scope is the one of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2) at the slice `B = L` of the `X10'` branch; the estimator is blind
to `h` and `B`, the target is `N_A <= C N*(B,L,delta)` uniformly in `B >= L`
and `0 < delta <= 1/8`, and no `B > L` claim is made or audited here.

Context read first on `origin/optimal-noisy`: the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); the O5/E23
section of [m2-gap-map-506.md](m2-gap-map-506.md) (E23 OPEN); the target note
and verifier; [x10-o5-jointlaw-506.md](x10-o5-jointlaw-506.md) with
[x10-o5-jointlaw-506-review.md](x10-o5-jointlaw-506-review.md) (R-O5JL-1..8);
[x10-o5-massfix-506.md](x10-o5-massfix-506.md) with
[x10-o5-massfix-506-review.md](x10-o5-massfix-506-review.md) (R-O5MF-1..6);
[x10-o5-s3near-506.md](x10-o5-s3near-506.md) with
[x10-o5-s3near-506-review.md](x10-o5-s3near-506-review.md) (R-O5S3N-1..3).
The target's other imports ([x10-o5-joints-506.md](x10-o5-joints-506.md) with
R-O5JT-1..2, [x10-o5-order3c-506.md](x10-o5-order3c-506.md) with
R-O5O3C-1..4 and [x10-o5-s3ub-506.md](x10-o5-s3ub-506.md) with R-O5S3-1..2)
were read in their repaired forms. Only repaired/audited forms are used as
imports, and this audit re-opens no imported statement.

Independent verifier (this audit):
[verify_506_x10_o5_joint3_audit.py](verify_506_x10_o5_joint3_audit.py) (my own
code, no shared code, no repository module imported, Python standard library
only, no numpy, exact `Fraction`/integer arithmetic, no randomness, one
process). Result: `OK: x10-o5-joint3 audit: 72 checks passed`, 8.1 s, 75 MB
peak memory (well under 1.5 GB). It has its own constant arithmetic, its own
exhaustive read-law enumeration on small circular words (assignments over the
union of the relevant spans, counted by agreement number and weighted exactly),
its own `F1_140` construction and pair filter, and its own document parser; it
does not import the packet verifier.

Target verifier rerun: `python3 docs/research/verify_506_x10_o5_joint3.py` =>
`70 checks, 0 failed`, `OK`, 3.0 s, 72 MB before the repairs; `71 checks,
0 failed`, `OK`, 3.7 s after R-O5J3-5. It imports only `itertools`, `re`, `sys`
and `fractions`; numpy is not involved.

## 0. Verdicts

AUDIT-STATUS: <<Independent audit `o5joint3audit-20261223` (2026-12-23), [x10-o5-joint3-506-review.md](x10-o5-joint3-506-review.md) §0. Verdicts: item 1 **PASS with repairs** R-O5J3-1 (the §0 summary wrote the five-term display sum as the exact `S_2`; it is `0.321530983537779`, agreeing with `S_2 = 0.321530983717791` to `1.8 x 10^-10`) and R-O5J3-2 (`C(399,4)` is `1040232501`, not `1047465000`); item 2 **PASS with repairs** R-O5J3-3 (Lemma 3.1's window disjointness needs the cyclic hypothesis `b + 2w - a <= L`; without it the displayed equality fails, e.g. `L = 5`, `w = 2`, `Z = C A^4`, `a = 1`, `b = 3`, though the tested lower-bound direction still holds; `F1_140` satisfies it) and R-O5J3-4 (the `(19/20)^15` factor is per close origin, not the pair constant against `1/60`); the order-3 target `> 0.019253682` is correctly assessed as non-binding; item 3 **PASS** (no O5 closure, no numpy, no axiom/sorry/admit); item 4 **PASS** (O5/E23 stay OPEN, exactly `eps = 1/20`); item 5 **PASS with repair** R-O5J3-5 (the packet verifier printed its check count but did not pin it, contrary to the note; now pinned at `71`). Independent verifier `verify_506_x10_o5_joint3_audit.py` (my own code, stdlib only, no shared code, 72 checks, 0 failed): the ledger arithmetic, the window target, the `F1_140` runs and 105 pairs with cyclic disjointness, the literal read law on small words (including the overlapping-window instance), and the document hygiene are reproduced exactly. O5 stays **OPEN**; no milestone or lower bound is claimed.>>

| Item | Claim audited | Verdict |
|---|---|---|
| 1 | The exact pair ledger and the three-term target localization (every term and the arithmetic) | **PASS with repairs R-O5J3-1, R-O5J3-2** |
| 2 | The run-class clustering term is correctly computed and honestly positive/negative; the order-3 lower-bound target `> 0.019253` at `F1_140` is correctly assessed | **PASS with repairs R-O5J3-3, R-O5J3-4** |
| 3 | No O5 closure unless the full obligation is proved; no numpy; no new axiom/sorry/admit | **PASS** |
| 4 | O5/E23 remains OPEN; exactly `eps = 1/20` | **PASS** |
| 5 | The verifier reruns with pinned, non-vacuous checks; a small independent audit verifier exists | **PASS with repair R-O5J3-5** |

### Item 1: the pair ledger and the three-term target (PASS with repairs R-O5J3-1, R-O5J3-2)

**The five pair classes are a partition.** For `A_d = O_0 cap O_d` (`d != 0`),
`S_2 = E[C(N_A,2) 1_{O_0}]` is the sum of `P[O_0 O_b O_c]` over unordered pairs
of nonzero origins. Splitting by `Near = {1 <= cyc(d,0) <= 30}` gives the five
classes of the note, and the identifications are the audited ones:
`NearNear = NNSUM`, `NearFarSpread = NearFar` (disjoint windows),
`NearFarClose = NFCLOSE` (exact close joints), `FarFarSpread = Pair_far`
(disjoint windows), `FarFarClose = p_loc FFCLOSE_sum` (the `0` window is
disjoint from every far pair). I checked the definitions in the jointlaw,
s3near and joints notes; no class is missing or double counted.

**The arithmetic.** With the imported displays,
`0.004772077715322 + 0.113648232 + 0.017251918822457 + 0.126308236 +
0.059550519 = 0.321530983537779`, while the exact `S_2` of (I-O3C) is
`0.321530983717791`; the difference is exactly `1.80012 x 10^-10`. Three of the
five displays have 9 decimals and two have 15, so the true display radius is
`3 x 5 x 10^-10 + 2 x 5 x 10^-16 = 1.500000001 x 10^-9`, above the difference;
the note's `<= 2.5 x 10^-9` is a valid but looser bound. My verifier checks the
difference and the true radius exactly.

**R-O5J3-1 (Section 0, Proposition 2.2 summary; applied).** The summary wrote
the five-term sum as the exact `S_2` (`= 0.321530983717791`), while the same
sentence said they agree at display precision to `1.8 x 10^-10`. The five-term
sum is `0.321530983537779`; the sentence now shows both values. Proposition 2.2
itself was already correct.

**The three-term target.** Lemma 2.1 is exact: for `M = N_A >= 1`,
`(M-1)_+ = sum_{k>=2} (-1)^k C(M,k)` and the tail is
`sum_{k>=4} (-1)^k C(M,k) = C(M-1,3)`, so `K = S_2 - S_3 + R_4` with
`R_4 = E[C(N-2,3) 1_{O_0}] >= 0`; hence `K >= S_2 - S_3`, and the certificate
proves `K > K_req` when `S_3 < S_2 - K_req = Window`. The exact `Window` lies in
the audited bracket `[0.0685823965707651, 0.0685823965707656]`
(I-S3UB/I-O3C), consistent with `S_2 - K_req`, since
`0.321530983717791 - 0.068582396570765 = 0.252948587147026` rounds to the
`K_req` display `0.252948587`. Against the merged bound
`S_3 <= 0.077643756942676` (I-JT, R-O5JT-1..2) the gap is
`0.009061360371911`; even against the upper end of the window bracket it is
`0.0090613603719104 > 0`, so the window is not closed. The exact-`S_3` context
value `0.066372967749` (external trace DP, not a premise; see observations)
would give the margin `0.002209428821765`, displayed `0.002209428822`.

**The near-near attribution.** The jointlaw necessary condition
`Sum_pairs > K_req + Triple_far` reads `Sum_pairs > 0.259210150`. Since
`Sum_pairs = S_2 = 0.321530983717791`, it is satisfied, and
`S_2 - 0.239956468 = 0.081574515537779` (`0.081574516` displayed) is above
`0.019253682`. The correction is right. The sharpest reading is that
`NearNear = 0.004772...` alone is *below* `0.019253682`; the close terms supply
the rest, so `0.019253682` is not a requirement on `NearNear` alone. What
remains is indeed the triple side, `S_3 < Window`.

**R-O5J3-2 (Remark 2.5; applied).** `S_4` was said to run over
`C(399,4) = 1047465000` quadruples. But `399 x 398 x 397 x 396 / 24 =
1040232501`, and `1047465000` is not `C(399,4)`. Corrected in the note; my
verifier checks both values.

### Item 2: the run-class clustering term and the order-3 target assessment (PASS with repairs R-O5J3-3, R-O5J3-4)

**Lemma 3.1 and Theorem 3.2.** With `j_0 = w - a`, the three alignment windows
are `[a-w, a-1]`, `[a, a+w-1]` and `[b, b+w-1]`. On the first, every
requirement is `read[u] = Z[u]`, probability `19/20`; on the second and third,
the position at the origin is `Z[0] = C` against `Z[a] = x` (respectively
`Z[b] = x`), a `1/60` factor, and the other `w-1` positions lie in the constant
run and match at `19/20`. The product is `(19/20)^(3w-2)/60^2` and the
intersection is contained in `O_0 cap O_a cap O_b`. On that event `N >= 3`, so
`K = E[(N-2)_+ 1_{O_0}] >= P[O_0 O_a O_b] >=` the constant; linearity of
`E[C(N_near,2) 1_{O_0}]` over the `M` pairs gives `NearNear >= M` times the
constant. All of this is correct given disjointness.

**R-O5J3-3 (Lemma 3.1, its proof, Corollary 3.3 and verifier `[C]`; applied).**
The proof asserted disjointness from `a-w <= a-1 < a` and `a+w-1 < b`, an
integer argument. Modulo `L` the first window can wrap: its wrapped part
`[L+a-w, L-1]` meets `[b, b+w-1]` when `b + 2w - a > L` (possible only near
`b = L-w` for small `a`). Then the displayed equality fails because an
overlapping position is counted twice: at `L = 5`, `w = 2`, `Z = C A^4`,
`a = 1`, `b = 3`, exhaustive enumeration gives `(19/20)^3/60^2`, which is
`20/19` times the displayed `(19/20)^4/60^2`; at `L = 8`, `w = 2`, `Z = C A^7`,
`a = 1`, `b = 6` the same ratio appears. In both instances the triple
probability still dominates the product, and the containment underlying
Theorem 3.2 holds regardless, but the equality needs the hypothesis
`b + 2w - a <= L` (equivalently `b + w - 1 < L + a - w`). The hypothesis is now
stated in Lemma 3.1; every `F1_140` pair has `b + 2w - a <= 61 <= 400`, and
the verifier checks it for all 105 pairs. My audit verifier independently
enumerates an overlapping and a disjoint instance.

**R-O5J3-4 (Section 3.2; applied).** The note said the construction is a
factor `(19/20)^15` below the sharp per-origin mass. That is true for each
close origin's factor `(19/20)^15/60`, but not for the pair constant against
`1/60`: `((19/20)^46/3600)/(1/60) = (19/20)^46/60 = 0.001574...`. The sentence
now states the exact factorisation
`(19/20)^16 ((19/20)^15/60)^2 = (19/20)^46/3600`.

**The `F1_140` instance.** `Z = C A^140 G T^257 A` has the `A`-run `[1,140]`.
The pairs with `1 <= a <= w`, `b >= a + w`, `b` near (`b <= 30`), run
containment (`b + w - 1 <= 140`) and cyclic disjointness are exactly
`1 <= a <= 14`, `a + 16 <= b <= 30`: `sum_{a=1}^{14}(15-a) = 105`. The per-pair
constant is `0.000026241178927149...` and `105` times it is
`0.002755323787350687...`, i.e. `0.577385 x NNSUM`. The exact ratio is
`0.577384517...`, so the 6-decimal rounding is correct but only
`1.7 x 10^-8` above the rounding boundary (recorded, not a defect). The note
honestly reports the bound as far below `K_req` and not a gate proof.

**The order-3 lower-bound target.** The assessment is correct. The
`> 0.019253` figure came from a necessary condition combined with *lower*
bounds on the other pair terms; with the complete audited ledger the pair sum
is `0.3215`, already far above `K_req + Triple_far = 0.2592`. The lower-bound
target is therefore non-binding, and the real remaining inequality is the
upper-bound one `S_3 < Window`. The note says exactly this.

### Item 3: scope, numpy, axioms (PASS)

The note proves no `(P-sound)` statement and closes no O5 obligation. It
repeats "O5 stays **OPEN**", "no milestone is completed" and "no general lower
bound on the gate is claimed"; the run-class bound is explicitly "not a gate
proof". The target branch changes only the note and the verifier
(`git diff --stat origin/optimal-noisy 4367a821` shows two files), so no Lean
file and no axiom, `sorry` or `admit` is introduced. The verifier imports only
`itertools`, `re`, `sys`, `fractions`; numpy is not imported anywhere, and the
note contains no `sorry`/`admit`/`axiom` token.

### Item 4: O5/E23 status (PASS)

`ENTRY E23` in [m2-gap-map-506.md](m2-gap-map-506.md) has `LABEL: OPEN`
(`NODE: X10' slice (P-sound) at B=L`), and the O5 section keeps its OPEN
statement. The note states exactly `eps = 1/20` at every rate mention; no other
noise rate appears. This audit appends an `AUDIT-STATUS` only and upgrades
neither label.

### Item 5: the verifier (PASS with repair R-O5J3-5)

The packet verifier reruns as `70 checks, 0 failed`, `OK` (3.0 s, 72 MB)
before the repair, and `71 checks, 0 failed`, `OK` after it. Its checks are
non-vacuous: `[A]` decides the ledger and window arithmetic exactly from the
displayed Fractions and checks `+-1e-9` robustness; `[B]` enumerates the full
literal read law on a 9-letter word, checks the product, the containment read
by read, pins the exact triple probabilities and catches an overlapping-window
mutation; `[C]` reconstructs `F1_140`, its runs and the 105 pairs; `[P]` pins
the note's displays by exact decimal capture, and six semantic mutations of
the note are each caught.

- **R-O5J3-5 (check-count pin; applied).** Section 6 claimed "the check count
  is pinned", but `main()` only printed `CHECKS`, so a silently dropped block
  would not have failed. Repaired with `PINNED_CHECKS = 71` and a final
  `check(CHECKS == PINNED_CHECKS - 1, ...)`; the run prints `71 checks,
  0 failed`.
- Weak spots recorded, not defects: the five-term requirement uses the
  9-decimal `K_req` display (a display-level statement, robust at `0.009`);
  the ratio pin is close to its rounding boundary (previous item); the `[P]`
  "ledger difference" pin checks presence of `1.8 x 10^-10` only.
- The independent audit verifier exists:
  [verify_506_x10_o5_joint3_audit.py](verify_506_x10_o5_joint3_audit.py), my
  own code, `72 checks`, 0 failed, 8.1 s, 75 MB.

## Repairs

All repairs are applied on this audit branch.

* **R-O5J3-1** (Section 0, Proposition 2.2 summary). The five-term display sum
  was written as the exact `S_2`; it is `0.321530983537779`, which agrees with
  the exact `S_2 = 0.321530983717791` to `1.8 x 10^-10`. Both values are now
  shown.
* **R-O5J3-2** (Remark 2.5). `C(399,4) = 1047465000` is wrong;
  `399 x 398 x 397 x 396 / 24 = 1040232501`. Corrected.
* **R-O5J3-3** (Lemma 3.1 and proof, Corollary 3.3, packet verifier `[C]`).
  The windows are pairwise disjoint only under the cyclic condition
  `b + 2w - a <= L`; without it the displayed equality fails (exact instances
  at `L = 5, w = 2` and `L = 8, w = 2`). The hypothesis is now stated,
  `F1_140` satisfies it (`b + 2w - a <= 61 <= 400`), and the verifier checks it
  for every pair.
* **R-O5J3-4** (Section 3.2). The `(19/20)^15` factor applies to each close
  origin's factor `(19/20)^15/60`, not to the pair constant against `1/60`; the
  exact factorisation is now displayed.
* **R-O5J3-5** (packet verifier). The check count is now actually pinned
  (`PINNED_CHECKS = 71`), as Section 6 already claimed.

## Recorded observations (not repairs)

* The exact-`S_3` value `0.066372967749` is context only, from the trace DP of
  the unmerged `x10-o5-massbound-506.md` packet (whose audit failed item 1 but
  reproduced the value). The note and this audit use it in no proof line.
* The `2.5 x 10^-9` display radius is a valid upper bound; the actual radius is
  `1.500000001 x 10^-9`.
* The window-end display `0.068582396570765` is the truncation of the lower end
  of the audited bracket `[0.0685823965707651, 0.0685823965707656]`; every
  strict conclusion is unchanged at the upper end.
* The phrase "`T2` is nearly so" (Section 0(d)) is informal: the certified
  close part of `T2` is `0.002132696166667` of the `0.005026827563237` bound,
  as the joints audit already recorded.
* `K = 0.262179576` is a display of the exact ledger value.

## Recorded limitations of this audit

The audited import values (in particular `NNSUM`, `NFCLOSE`, `FFCLOSE_sum`,
`NearFar`, `Pair_far`, the `T2`/`T3`/`S_3` bounds and the window end) are used
as the mathematical framework; I check their arithmetic relations, their exact
`S_2` reconciliation and their consistency, but I do not recompute the large
window and joint DPs that produced them - those are proved in their own
audited notes. The exact pair-class decomposition is not re-derived by an
independent 62-window DP here. Runtime and memory are single measurements on
this machine.

## Files

- [x10-o5-joint3-506.md](x10-o5-joint3-506.md) (R-O5J3-1--R-O5J3-4 applied)
- [verify_506_x10_o5_joint3.py](verify_506_x10_o5_joint3.py) (R-O5J3-3,
  R-O5J3-5 applied)
- [verify_506_x10_o5_joint3_audit.py](verify_506_x10_o5_joint3_audit.py) (my
  independent audit verifier, 72 checks)
- [x10-o5-joint3-506-review.md](x10-o5-joint3-506-review.md) (this review)
- [m2-gap-map-506.md](m2-gap-map-506.md) (O5/E23 audit status appended; O5
  remains OPEN)

## Required checks

- `python3 docs/research/verify_506_x10_o5_joint3.py` => `71 checks, 0 failed`, `OK`
- `python3 docs/research/verify_506_x10_o5_joint3_audit.py` => `OK: x10-o5-joint3 audit: 72 checks passed`
- `python3 docs/research/verify_506_m2_gap_map.py` => `OK`
- `python3 scripts/check-research-docs.py` => `research documentation integrity checks passed`

## Ledger

- **Question.** Is the O5 joint3 packet correct at exactly `eps = 1/20`,
  `B = L`: the exact pair ledger, the three-term target localization and the
  run-class clustering term (plus its assessment of the order-3 lower-bound
  target)?
- **Result.** Yes, with repairs R-O5J3-1--R-O5J3-5. The ledger is the exact
  five-class partition, reconciling to `S_2` within the true display radius,
  and the target is exactly `S_3 < Window = 0.068582396570765...`; the merged
  bound `S_3 <= 0.077643756942676` misses it by `0.009061360371911`. The
  run-class bound is correct once the cyclic disjointness hypothesis is added,
  and it is honestly reported as far below the gate. The `C(399,4)` value and
  the per-origin factor were corrected, and the verifier's count is now
  pinned.
- **Epistemic class.** Independent audit with an independently written exact
  verifier; no Lean, no general lower bound, no milestone completion.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; slice `B = L`;
  `L >= 400`; `S in SING`; Definition P/V; the Section 1 imports at their
  audited scopes and repaired forms.
- **Evidence.** `verify_506_x10_o5_joint3_audit.py` (72 checks: constants,
  ledger arithmetic, exhaustive small-word read laws, `F1_140` structure and
  ratio, document hygiene and the packet verifier's pinned count);
  `verify_506_x10_o5_joint3.py` (`71 checks, 0 failed`).
- **Failed approaches.** None retried: the packet's Section 5 records the
  overlapping-window single-alignment attempt, the left `T`-run and the
  incomplete-ledger "ceiling"; my audit confirms the last is not a ceiling,
  and I added the cyclic hypothesis rather than an overlapping-window bound.
- **Recommended next packet.** As the packet recommends: the exact `T3` chain
  sums at `F1_140` (batched moment DP over the `930` near-far-close pairs, or
  the exact cyclic trace in a compiled engine), which would decide
  `S_3 < Window` at `F1_140`; or a lower bound on `R_4` with an upper bound on
  `S_5`; the alternative remains the exact counterexample search where `Q` at
  the gate exceeds `(7/30 - s)/2`.
- **Branch and commit.** `research/506-s50-o5joint3audit-20261223`, based on
  the packet branch `4367a821` and `origin/optimal-noisy` (`ec3aa7aa`, merged
  as a no-op); signed commits per `AGENTS.md`, pushed by the ssh URL.

Overall for merge into `optimal-noisy`: **PASS with repairs R-O5J3-1--R-O5J3-5 (applied on this audit branch); the pair ledger, the window target, the run-class clustering term and the order-3 target assessment are independently reproduced, the universal O5 statement stays OPEN, and O5/E23 stay OPEN**
