# Independent audit: x10-o5-massbound-506 (O5 close-overlap mass bound and exact `S_3` at `F1_140`, `B=L`, `eps=1/20`)

Status: **independent audit research note; item 1 FAIL (Lemma 2.2 and Lemma
2.3 are false as stated), items 2-5 PASS with recorded corrections
(R-O5MB-1--R-O5MB-4). No closure is claimed, no general lower bound is
proved, the universal O5 statement stays OPEN, and it is not Lean-checked.
O5 stays OPEN.**

Session 51, 2026-12-23, branch `research/506-s50-o5massboundaudit-20261223`,
based on `origin/research/506-s50-o5massbound-20261223` at
`8a46fdfd74f07da5342a4996a527394e680d7aec` (note
[x10-o5-massbound-506.md](x10-o5-massbound-506.md), verifier
[verify_506_x10_o5_massbound.py](verify_506_x10_o5_massbound.py)), with
`origin/optimal-noisy` merged first (`f82ae2ab`, the tip at setup time; the
shared ref advanced to `4af8df98` during the audit and was merged as well,
keeping both sides of every gap-map entry). Exactly
`eps = 1/20` symmetric substitution; no other noise rate is considered. The
scope is the one of [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506, milestone 2) at the slice `B = L` of the `X10'` branch; the
estimator is blind to `h` and `B`, the target is `N_A <= C N*(B,L,delta)`
uniformly in `B >= L` and `0 < delta <= 1/8`, and no `B > L` claim is made or
audited here.

Context read first on `origin/optimal-noisy`: the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); the O5/E23
section of [m2-gap-map-506.md](m2-gap-map-506.md) (E23 OPEN); the target note
and verifier; [x10-o5-s3near-506.md](x10-o5-s3near-506.md) with
[x10-o5-s3near-506-review.md](x10-o5-s3near-506-review.md) (R-O5S3N-1..3);
[x10-o5-s3ub-506.md](x10-o5-s3ub-506.md) with
[x10-o5-s3ub-506-review.md](x10-o5-s3ub-506-review.md) (R-O5S3-1..2);
[x10-o5-orderk-506.md](x10-o5-orderk-506.md) with
[x10-o5-orderk-506-review.md](x10-o5-orderk-506-review.md) (R-O5O5-1..3);
[x10-o5-mass-506.md](x10-o5-mass-506.md) with
[x10-o5-mass-review-506.md](x10-o5-mass-review-506.md). Only
repaired/audited forms are used as imports, and this audit re-opens no
imported statement: where a target claim is found false (R-O5MB-1,
R-O5MB-2) the finding is recorded here and the target note is left
unchanged.

Independent verifier (this audit):
[verify_506_x10_o5_massbound_audit.py](verify_506_x10_o5_massbound_audit.py)
(my own code, no shared code, no repository module imported, Python standard
library only, no numpy, exact `Fraction`/integer arithmetic, no randomness,
one process). Result: `90 checks, 0 failed`, about 7 minutes, peak memory
15 MB (well under 1.5 GB). It was written from the definitions and
validated against exhaustive enumeration on a small word of the same shape
(`CAATTTTA`, window `w = 2`, all `4^8` reads): the hit automaton against the
literal window-union definition, the moment DP (moments 0-3) against direct
enumeration, and the per-origin hit formula against enumeration. It then
independently checks Lemma 2.1 on all `17^3` run triples with the mutation
`14 -> 15` caught, the Lemma 2.2 and Lemma 2.3 counterexamples, the T2/T3/T4
close-origin counts, the mass-table arithmetic, the `f`-sum displays
(`S_sum`, `S_far`, `S_near`, `FFFAR_sum`, `Triple_far`) from its own `f(d)`
and far DP, the order-`k` identities on exact atom models, and the cyclic
trace DP at `F1_140`: `p_loc` exactly the audited fraction, `Sigma0` and
`S_2` at the audited exact values, and `S_3 = 0.066372967749030...`.

Target verifier rerun: `python3 docs/research/verify_506_x10_o5_massbound.py`
=> `93 checks, 0 failed`, `ALL CHECKS PASSED (93 checks)`, `11m23s`. It loads
`verify_506_x10_o5_fs.py` and `verify_506_x10_o5_order3.py` with numpy-import
lines stripped (same pattern as R-O5O5-1 / R-O5S3-2, documented in note §7);
numpy is not installed in this environment and is not needed.

## 0. Verdicts

AUDIT-STATUS: <<Independent audit `o5massboundaudit-20261223` (2026-12-23), [x10-o5-massbound-506-review.md](x10-o5-massbound-506-review.md) §0. Verdicts: item 1 **FAIL** -- Lemma 2.2 bounds the union over the 16 anchor offsets by its largest single term: at c = 100 with no conditioning the exact P[O_c] = 0.008114490742... exceeds mu* = 0.007721520502..., and Lemma 2.3's `|N(x) union N(y)| <= 60` is false (91 at (100,130); the T4 count is 89, as in R-O5S3N-1), so the mass table T2u/T3u/T4u and 0.172281859845 are not established (the no-closure conclusion is unaffected); item 2 **PASS with repair recorded** R-O5MB-3 (the `mu*` sharpness claim is false; the T3 split text omits NFCLOSE S_far); item 3 **PASS** (audited imports, no numpy in the verifier itself, no axiom/sorry/admit); item 4 **PASS** (O5/E23 stay OPEN, exactly eps = 1/20); item 5 **PASS with repair recorded** R-O5MB-4 (target verifier 93 checks, 0 failed, 11m23s; its [U] section certifies arithmetic from the unproved mass step). Independent verifier `verify_506_x10_o5_massbound_audit.py` (my own code, stdlib only, no code reuse, 90 checks, 0 failed, about 7 min): it confirms the exact trace-DP S_3 = 0.066372967749... at F1_140 (p_loc exact, Sigma0 and S_2 at the audited values), the f-sum displays, Lemma 2.1 exhaustively, and the Lemma 2.2 / Lemma 2.3 counterexamples. O5 stays **OPEN**; no milestone or lower bound is claimed.>>

| Item | Claim audited | Verdict |
|---|---|---|
| 1 | The structural upper bound on the close-overlap 4-way hit probability is correctly proved; the `+60` count factor is validly replaced by an explicit mass bound (constants, case split) | **FAIL** (R-O5MB-1, R-O5MB-2) |
| 2 | The honest assessment of whether the window can be closed is accurate; no false O5 closure | **PASS with repair recorded R-O5MB-3** |
| 3 | Imports at audited scope; no numpy; no new axiom/sorry/admit | **PASS** |
| 4 | O5/E23 remains OPEN; no label or milestone upgrade; exactly `eps = 1/20` | **PASS** |
| 5 | Verifier reruns with pinned, non-vacuous checks; a small independent audit verifier exists | **PASS with repair recorded R-O5MB-4** |

### Item 1: the structural mass bound (FAIL)

The case split itself is a genuine partition: `S_3 - Triple_far = T1 + T2 + T3
+ T4` by the number of near origins (`Near = {1 <= cyc(d,0) <= 30}`), and the
all-far pairwise-far class cancels exactly against `Triple_far` by the audited
product law (I-Z); this is Lemma 2.2 of the s3near note, imported audited. The
constants `mu* = (19/20)^15/60 = 0.0077215205026625565...` and
`60 mu* = (19/20)^15 = 0.463291230159753...` are arithmetically right, and
for one fixed anchor offset `j` a hit needs at most 15 further positions,
each contributing at most `19/20`.

- **R-O5MB-1 (Lemma 2.2, union over the anchor offsets; recorded, not
  applied).** `O_c` is the **union** over `j in [0,15]` of the events
  "`Y[c+u] = Z[u]` for `u in [-j,15-j]`". The note bounds this union by
  `max_j prod_j`, which is only a bound on the largest single term. Exact
  counterexample, already with `D = empty` and `c = 100` (truth `A`,
  `Z[c] != C`):
  ```
      mu(c) = mu*            = 0.0077215205026625565...
      P[O_c]                 = 0.008114490742530204...   (exact Fraction)
      ratio P[O_c]/mu*       = 1.050892857142857...        (> 1)
  ```
  The excess is exactly the overlap of the `j = 0` and `j = 1` windows: the
  union event is `R_- + R_+ >= 15` in agreement runs, whose probability is
  `0.4868...`, while `max_j prod_j = (19/20)^15 = 0.4632...`. My verifier
  computes `P[O_100]` with the agreement-run formula (validated exhaustively
  at `w = 2`, and exact at `w = 16`: it reproduces `f(0) = p_loc` exactly).
  The same mechanism applies under the conditioning used by Theorem 2.4, when
  part of `c`'s window is free: the correct statement is
  `P[O_c | W(D)] <= kappa_C(c) * min(1, sum_j prod_j)` (union bound; at most
  `16 mu*`) or the exact staircase value, not `mu*`.

- **R-O5MB-2 (Lemma 2.3, close-origin count; recorded, not applied).**
  `|N(x) union N(y)| <= 60` is false: `N(100) union N(130) = [70,160]` has
  `91` origins. The T2 and T3 uses are still bounded by `60` for their own
  geometry (my verifier: exact maxima `60` and `59`), but the T4 use needs the
  far count `X_{b,c} <= 89` already established by R-O5S3N-1 (exact maximum
  `89`, mean `71.39`; my verifier computes the maximum `89` at `(309,339)`).
  The note therefore regresses R-O5S3N-1 by re-using the uniform count `60`.

Consequences. The mass-replaced displays
`T2u = 0.005104993151...`, `T3u = 0.062630330007...`,
`T4u = 0.098273674553...`, `S_3 <= 0.172281859845...` and the gap
`0.103699463274...` are **not established**. The direction of the conclusion
is unaffected: with the audited count `89` alone,
`T4u = 0.115586607366...` already exceeds the window end
`0.068582396570...`, and any union-corrected per-origin mass is larger than
`mu*`.

Observations on the constants: `Triple_far` is imported as a 27-digit display
`0.006261562929628163581467861521`; my exact computation gives
`p_loc * Far3 = 0.006261562929628340...`, a difference of `1.8e-16`
(relative `2.8e-14`), so the last digits of that display are not exact. Every
use in the record is pinned at `1e-12`, so the mathematics is unaffected; the
display is over-precise. `S_sum`, `S_far`, `S_near`, `FFFAR_sum` are
reproduced exactly (to their displays).

### Item 2: honesty about closure (PASS with repair recorded)

The note states throughout that the mass bound alone does not close the
order-3 window (`2.5` times the window end), that the exact trace DP decides
one word only, that no uniform statement follows, and that O5 stays OPEN with
no milestone completed; it makes no `N*` claim. That assessment is accurate
and there is no false O5 closure.

- **R-O5MB-3 (sharpness claim and T3 split text; recorded).** (i) Section
  0(e) says "the per-origin mass `mu*` is sharp (attained in the `A`-run), so
  the mass route cannot be improved by a better `mu`": the `j = 0` term
  attains `mu*`, but the true mass at `A`-run origins is
  `1.050892857... mu*`, so `mu*` is not an upper bound and the route would
  get worse, not better, from the exact value. (ii) Section 3 says the T3
  bound "splits into `Sigma0_near (FFFAR_sum + FFCLOSE_sum) = 0.040702039091...`
  plus `NFCLOSE 60 mu* = 0.007992...`", which omits
  `NFCLOSE * S_far = 0.013936290916...`: the two quoted pieces add to
  `0.048694...`, not to the table's `T3u = 0.062630330007...`.

### Item 3: imports, numpy, axioms (PASS)

Every import in the note's Section 1 table is an audited O5 statement at its
repaired scope ((I-PV), (I-Z), (I-O3C), (I-OK), (I-O4), (I-S3UB), (I-S3N)),
each with a merged audit; no unaudited statement is used as a premise. The
verifier imports only `os`, `sys`, `types`, `fractions`; it executes
`verify_506_x10_o5_fs.py` / `verify_506_x10_o5_order3.py` with numpy-import
lines stripped, which the note documents and which is the recorded pattern of
R-O5O5-1 / R-O5S3-2 (its own logic is stdlib; numpy is not installed here).
The target branch touches only the note and the verifier (no Lean file, no
`AssemblyP1` change), so no axiom, `sorry` or `admit` is introduced; a text
search finds none in either file.

### Item 4: O5/E23 status (PASS)

O5/E23 stays OPEN: the note repeats "O5 stays **OPEN**", "no milestone is
completed" and "no general lower bound is claimed" in status, result, honesty,
and ledger; the E23 entry keeps its OPEN label and is not touched by the
target branch. Exactly `eps = 1/20` is stated throughout and no other noise
rate appears.

### Item 5: verifiers (PASS with repair recorded)

Target verifier: 93 checks, 0 failed, `11m23s`. Its checks are pinned and
non-vacuous for what they test: `p_loc` is checked two ways (exact fraction and
closed form), `[E]` is an exhaustive equivalence over the 4096 run triples with
a caught mutation, `[X]` checks the trace moments against the audited exact
`p_loc`, `Sigma0`, `S_2` and pins `S_3` and the margin, `[J]`/`[A]`/`[BC]`
reproduce the exact near and family sums against the audited displays, and
`[P]` pins the note's displays with semantic mutations.

- **R-O5MB-4 (verifier limitation; recorded).** The verifier cannot detect
  the item-1 errors because they are structural: `[M]` checks only the
  arithmetic of `mu*`, and `[U]` certifies the arithmetic of a bound derived
  from the false Lemma 2.2/2.3. The independent audit verifier covers that
  gap by testing the lemmas directly (counterexamples) and by reproducing the
  exact trace-DP value.

## Recorded limitations of this audit

The exact family sums `A`, `B`, `C` and the joint displays `J(0,x)`,
`P2(x,y)`, `NNSUM`, `NFCLOSE`, `FFCLOSE_sum`, `T1`, `T2_disjoint`,
`Sigma0_near` were not recomputed here; they are imported audited
(R-O5S3N-1..3, R-O5O3C, R-O5O4) and are reproduced by the target verifier.
The auditor's independent verifier covers `p_loc`, `Sigma0`, `S_2`, `S_3`,
the `f`-sum displays, Lemma 2.1 exhaustively, the Lemma 2.2 / Lemma 2.3
counterexamples, the close-origin counts, the mass-table arithmetic and the
order-`k` identities.

## Files

- [x10-o5-massbound-506.md](x10-o5-massbound-506.md) (audited; unchanged here)
- [verify_506_x10_o5_massbound.py](verify_506_x10_o5_massbound.py) (audited; unchanged here)
- [verify_506_x10_o5_massbound_audit.py](verify_506_x10_o5_massbound_audit.py) (independent audit verifier, 90 checks)
- [x10-o5-massbound-506-review.md](x10-o5-massbound-506-review.md) (this review)
- [m2-gap-map-506.md](m2-gap-map-506.md) (E23 audit status appended; O5 remains OPEN)

## Required checks

- `python3 docs/research/verify_506_x10_o5_massbound_audit.py` => `OK: x10-o5-massbound audit passed`
- `python3 docs/research/verify_506_x10_o5_massbound.py` => `ALL CHECKS PASSED (93 checks)`
- `python3 docs/research/verify_506_m2_gap_map.py` => `OK`
- `python3 scripts/check-research-docs.py` => `research documentation integrity checks passed`

Overall for merge into `optimal-noisy`: **FAIL for item 1 (R-O5MB-1 and R-O5MB-2 recorded: Lemma 2.2's union-over-offsets step and Lemma 2.3's count are false, so the mass-replaced upper bound is not established), while items 2-5 pass, the exact trace-DP `S_3 = 0.066372967749...` at `F1_140` is independently reproduced, and O5 remains OPEN (E23).**
