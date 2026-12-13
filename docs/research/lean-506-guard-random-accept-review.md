# Independent review of the accept side of the variance-excess guard at `h = L` (#506 milestone 3, exactly `epsilon = 1/20`)

Status: **independent review note, PASS with one comment-only repair applied; no FAIL.**
Session 50, 2026-12-13, branch `research/506-s50-leanve4chk-20261213`,
based on `origin/research/506-s50-leanve4-20261213` at `50c1a8f4`
(which is based on `origin/optimal-noisy` at `31549252`; I merged the current
`origin/optimal-noisy` at `e10489f6` into the review branch first).
The reviewer wrote none of the reviewed Lean, documentation or verifier.
Exactly `epsilon = 1/20`; no other noise rate is considered. No milestone
completion is claimed.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2/3: exactly `epsilon = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).
This review changes no goal and proves no general lower bound.

Reviewed material (all at `50c1a8f4`, before this review):
`AssemblyP1/Noisy5BLGuardRandomRepair.lean` (the accept-side block added on
top of the already-reviewed soundness block), the `#print axioms` block in
`AssemblyP1.lean` lines 1630-1677, [lean-506-guard-random-accept-506.md](lean-506-guard-random-accept-506.md),
the mapping-table update in [lean-506-guard-random.md](lean-506-guard-random.md),
and the new checks in `verify_506_lean_guard_random.py`. Source note:
[full-read-bl-guard-repair-506.md](full-read-bl-guard-repair-506.md) (independently
audited in [full-read-bl-guard-repair-audit-506.md](full-read-bl-guard-repair-audit-506.md));
its Lemma VE item 4 is the claimed statement.

Environment: billy-dev, Lean `v4.34.0` (`leanprover/lean4:v4.34.0`),
`LEAN_NUM_THREADS=2`, one build at a time. The worktree `.lake` was populated
by copying the package tree and compiled artifacts from an already-built
checkout (`cp -a`; the originals were not modified), so Mathlib was not built
from source.

## Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | `lake build --wfail AssemblyP1.Noisy5BLGuardRandomRepair` | **PASS** |
| 2 | `lake build AssemblyP1` (root) | **PASS** |
| 3 | `#print axioms` on every new endpoint | **PASS** (48/48, exactly `[propext, Classical.choice, Quot.sound]`) |
| 4 | No `sorry`/`admit`/`axiom`/`native_decide`/`implemented_by`/`unsafe` | **PASS** |
| 5 | Each Lean statement matches the note statement it claims | **PASS** |
| 6 | Replacing `(3/2)L^3` by `4L^3` leaves the final constants unchanged | **PASS** |
| 7 | Honesty of the new note about what is and is not formalized | **PASS with repair** (one stale module docstring, repaired) |
| 8 | Existing proof links / proof-link checks | **PASS** |
| 9 | Python verifier `verify_506_lean_guard_random.py` | **PASS** (30 checks) |
| 10 | `git merge-tree` into `origin/optimal-noisy` | **PASS** (clean) |
| 11 | `python3 scripts/check-research-docs.py` | **PASS** |
| 12 | Overall | **PASS with repair** (comment-only; no mathematical or kernel issue) |

## 1-2. Builds

```
$ LEAN_NUM_THREADS=2 lake build --wfail AssemblyP1.Noisy5BLGuardRandomRepair
✔ [9156/9156] Built AssemblyP1.Noisy5BLGuardRandomRepair (127s)
Build completed successfully (9156 jobs).        # exit 0

$ LEAN_NUM_THREADS=2 lake build --wfail AssemblyP1
Build completed successfully (10040 jobs).       # exit 0
```

The job counts agree with the author's recorded evidence (9156 and 10040).
`--wfail` was used on both, so no warning was turned into a pass. After the
comment repair of Section 12 the module was rebuilt (`9156 jobs`, 30 s) and
the root again (`10040 jobs`), both exit 0.

## 3. Axioms

All 48 endpoints of the new block are printed with `#print axioms` in
`AssemblyP1.lean` lines 1630-1677 (one per theorem; I checked the name set
against the module). Each reports exactly
`[propext, Classical.choice, Quot.sound]`; none reports `sorryAx`,
`Lean.ofReduceBool` or `Lean.trustCompiler`. Four lines wrap in the log
(`var_le_oscillation_sq_div_four`, `Tsum_boundedDifferences`,
`Zsum_boundedDifferences`, `expect_readCount_eq_mLetter`); I expanded and
checked them individually.

## 4. Forbidden constructs

`grep -nE '\b(sorry|admit|axiom|native_decide|implemented_by|extern|unsafe|opaque)\b'`
over the module matches only the word "axiom" in the header comment
("No `sorry`, `admit` or `axiom` is used"). There is no `set_option`, no
`@[implemented_by]`/`@[extern]`, no `unsafe`, no `opaque`, no macro or
`run_tac`. The imports are ordinary repository modules plus
`Mathlib.Analysis.Complex.ExponentialBounds`.

## 5. Statement fidelity

I read the Lean statements and the corresponding note statements side by
side. The repository read model is the one used: `noisy5Law S L` is
`noisyLaw (1/20)`, i.e. the uniform-start **contiguous circular** window law
`circularReadPMF` through the product channel `readChannel (1/20)` built from
`baseChannel (1/20)` (`19/20` on a match, `1/60` otherwise), and
`lam5 = 14/15`.

- **Lemma VE item 4** ([full-read-bl-guard-repair-506.md](full-read-bl-guard-repair-506.md)
  line 203): `U_tail` has `S.len = L`, `L >= 2`, `n >= 2`, `u >= 3`,
  `2^29 L (u + ln L) <= n`, and concludes
  `eventProb (noisy5Law S L) n (fun r => Theta L < Ustat r) <= (1/2)^(u+2)`.
  This is exactly the note's `Pr[U' > Theta] <= 2^{-(u+2)}` at the note's
  threshold. `hn : 2 <= n` is redundant (the threshold already forces it)
  but is not a weakening: it is an extra explicit hypothesis, not an extra
  assumption needed to reach the note's conclusion in its range.
- **Lemma VE item 4, decision form**: `U_accept_correct` states
  `1 - (1/2)^u <= eventProb (noisy5Law S L) n (fun r => Ustat r <= Theta L)`,
  i.e. the `U'` conjunct accepts with probability at least `1 - 2^{-u}`.
- **Definitions**: `Ustat r = (1/(n-1)) sum_i sum_a (X_{i,a} - Xbar_a)^2`
  is exactly the note's `U'`; `Theta L = 29L/300 + 49L/450` is exactly the
  note's `Theta`; `Xbar` is `(1/n) sum_i X_{i,a}`. None uses `h` or `B`.
  These are the only definitions of `Ustat`, `Theta`, `Xbar` in the library,
  so nothing is shadowed or silently changed.
- **No weakened hypotheses**: the theorem is stated for every `S` with
  `S.len = L` (not only primitive `S` or `S in C_506`), which is more general
  than the note's use. `L >= 2` and `u >= 3` are the model's and Theorem
  SG-2L's standing ranges.
- **Non-vacuity**: the hypotheses are jointly satisfiable. For `L = 2`
  (a genome of length 2 exists), `u = 3` and `n = 2^32` one has
  `2^29 * 2 * (3 + ln 2) < 2^32`, so `U_tail` applies to a real event; the
  conclusion `<= 1/32` is a genuine content bound, and `eventProb` is the
  ordinary iid product probability, not a placeholder.
- **Supporting results claimed in the note**: `varNoisy_eq_mix` and
  `varNoisy_le_of_window` are the window-mixture decomposition;
  `avgP_sq_sub_avgP_le` is the bounded-differences variance bound for
  position-dependent product measures (proved by an Efron-Stein induction
  with the one-coordinate Popoviciu bound `var_le_oscillation_sq_div_four`);
  `var_noisy_Zsum_le` is `Var(sum_a X_a^2) <= 4L^3`, `var_noisy_Tsum_le` is
  `Var(sum_a m_a X_a) <= L^3/4`; `Ustat_eq` is `U' = n/(n-1)(V - W)`; the
  exact means are `avg_Vstat`, `avg_Tbar`, `meanT_eq`, `sum_mLetter`,
  `avg_Wstat`, `avg_Xbar_sq`. I read each statement and it states what the
  note attributes to it.

## 6. The `(3/2)L^3` to `4L^3` replacement

The note's own route used `Var(Z) <= (3/2)L^3`. The Lean route proves the
stronger-in-scope but numerically weaker `Var(Z) <= 4L^3` (and the stronger
`Var(T) <= L^3/4`). The Bernstein exponent for the `V` event is
`-(n/L) A1` with `A1 = 2401/(1440000 (8 + 49/1800))`, and the threshold gives
`n/L >= 2^29 (u + ln L)`. Exact rational arithmetic (independent of the
verifier, `fractions.Fraction`):

- `2^29 A1 = 111515.24... >= 2`; with the note's `(3/2)L^3` the value would be
  `295702.66...`. Both are far above the `2` needed for
  `2 (u + ln L) >= (u + 3) ln 2` at `u >= 3`.
- `2^29 A2 = 435717.63... >= 2` for `A2 = 2401/(5760000 (1/2 + 49/3600))`.

So the internal margin of the `Z` tail is about `2.65` times smaller, but the
final statement is unchanged: the same `Theta`, the same `2^29 L(u + ln L)`
threshold and the same `2^{-(u+2)}` failure probability. The note says
exactly this and does not claim the internal constant is preserved.

## 7. Honesty of the note

The new note's status line says it is the author's note and not independently
audited (true before this review), and its "What is not claimed" and
"Limitations" sections correctly exclude the assembled guard `Psi_U'`, the
gate/primitivity/`(V)`/`(S)`/`(UM)`/`(BND)`/`(Q)` conjuncts, `h != L`,
Proposition 1.3, Theorem OB, Theorem SG-2L and Proposition SP. The mapping
table in [lean-506-guard-random.md](lean-506-guard-random.md) now marks item 4
and its decision form as kernel-checked and still marks Theorem SG-2L and
Proposition SP as not formalized. The ledger's epistemic class
("kernel-checked Lean (positive result), author's note, not an independent
audit") is accurate.

One stale comment was found and repaired (Section 12): the docstring of
`U_reject_correct` still said that the accept side "is not formalized".

## 8. Proof links

`python3 paper/test-proof-links.py`: 12 tests, OK.
`python3 paper/generate-proof-links.py --output /tmp/... --lean-checks /tmp/...`
resolves all 414 `\LeanProof` declarations ("Lean source links: 414 exact
declaration locations", exit 0), and the generated Lean check file compiles
with `lake env lean -DautoImplicit=false -DwarningAsError=true` (exit 0).
`paper/verify-proof-links.py` checks hyperlinks in a built PDF and needs a
paper build; it is not part of this packet and was not run. The repository
version has no separate `PROOFLINKS` script; these are its proof-link checks.

## 9. Verifier

`python3 docs/research/verify_506_lean_guard_random.py`: all 30 exact
`Fraction` checks pass, including the new accept-side ones
(`Theta = 29L/300 + 2t`, `(2t + 29L/300)/n < t/2` at `n = 8`,
`L(4L)^2/4 = 4L^3`, `L L^2/4 = L^3/4`, `2^29 A1 >= 2`, `2^29 A2 >= 2`,
the `u`-dependent exponent check on the grid `3 <= u < 200`, and
`2 (1/2)^(u+3) = (1/2)^(u+2) <= (1/2)^u`). These are finite arithmetic
checks, not substitutes for the kernel proofs; the all-`u` exponent step is
proved in Lean by `exp_neg_le_half_pow`, not by the grid.

## 10-11. Merge and documentation checks

`git merge-tree --write-tree origin/optimal-noisy HEAD` exits 0 with no
conflict. `python3 scripts/check-research-docs.py` prints "research
documentation integrity checks passed"; `python3 scripts/check-headlines.py`
also passes (98 manuscript results, 133 headlines, 52 MainResults
signatures).

## 12. Repair applied

The docstring of `U_reject_correct` (module line 1169 at `50c1a8f4`) said
"This is the reject side of the guard's `(U')` decision; the accept side
(item 4) is not formalized." The same module now contains `U_tail` and
`U_accept_correct`. I replaced the last clause by "the accept side (item 4)
is `U_tail` and `U_accept_correct` below." This is a comment-only change; the
module and root were rebuilt afterwards with the results in Sections 1-3.

Non-blocking observations (no repair):
- In the verifier, the first new check `Theta = 29L/300 + 2t` compares
  `29/300 + 2*(49/900)` with `29/300 + 49/450`, which checks only
  `2*(49/900) = 49/450`; the full identity is proved in Lean by `Theta_eq`.
- The module's `U_sound`/`U_reject_correct` block is pre-existing work
  reviewed in [lean-506-guard-random-review.md](lean-506-guard-random-review.md);
  this review covers the accept-side block and did not re-audit that block.

## Ledger

- **Question.** Independently review the new accept-side Lean work of #506
  milestone 3 (`Noisy5BLGuardRandomRepair.lean` block, its `#print axioms`
  wiring, note and verifier) at exactly `epsilon = 1/20` before merging into
  `optimal-noisy`: kernel evidence, statement fidelity to Lemma VE item 4 of
  the audited repair note, the `(3/2)L^3` to `4L^3` constant change, honesty,
  and repository checks.
- **Result.** PASS with one comment-only repair (applied). Module and root
  build with `--wfail`; all 48 new endpoints use only the three standard
  axioms; no forbidden construct; `U_tail` is exactly Lemma VE item 4 and
  `U_accept_correct` its decision form, on the repository's `noisy5Law`
  (`baseChannel (1/20)`, contiguous circular uniform-start windows); the
  `4L^3` replacement keeps the final `Theta`, threshold and `2^{-(u+2)}`
  tail; the note is honest about the unformalized guard, `h != L`,
  Proposition 1.3, Theorem SG-2L and Proposition SP; the merge into
  `origin/optimal-noisy` is clean; the verifier, proof-link and documentation
  checks pass.
- **Epistemic class.** Independent review: kernel-checked Lean evidence,
  exact finite arithmetic, and static comparison with the audited note. The
  reviewed proofs themselves are kernel-checked; the review is not a
  re-proof.
- **Assumptions.** The repository read model and 5% channel only
  (`noisy5Law`, `readChannel`, `baseChannel (1/20)`, `lam5 = 14/15`,
  contiguous circular uniform-start `window`), `L >= 2`, `u >= 3`; no new
  modelling assumption, no new axiom.
- **Evidence.** `lake build --wfail AssemblyP1.Noisy5BLGuardRandomRepair`
  (9156 jobs) and `lake build --wfail AssemblyP1` (10040 jobs); the 48
  `#print axioms` lines in `AssemblyP1.lean` 1630-1677 (all
  `[propext, Classical.choice, Quot.sound]`); the forbidden-token grep;
  `verify_506_lean_guard_random.py` (30 checks); exact `Fraction`
  computation of `2^29 A1` and `2^29 A2`; `paper/test-proof-links.py`
  (12 tests) and the generated 414-link Lean check (compiles);
  `git merge-tree --write-tree origin/optimal-noisy HEAD` (clean);
  `scripts/check-research-docs.py` and `scripts/check-headlines.py`.
- **Failed approaches.** None of the reviewed obligations failed. The note's
  original `(3/2)L^3` covariance route was not transcribed; the author's
  bounded-differences route was used instead, so the internal `Z` margin is
  smaller than the note's, which is why Section 6 checks the final constants
  rather than assuming them.
- **Recommended next packet.** Merge this branch into `optimal-noisy`; then
  formalize the remaining conjuncts of `Psi_U'` (or Proposition 1.3) before
  attempting Theorem SG-2L, and treat `h >= 2L` as a separate obligation.
- **Branch and commit.** Branch `research/506-s50-leanve4chk-20261213`,
  based on `origin/research/506-s50-leanve4-20261213` at `50c1a8f4`
  (merged with `origin/optimal-noisy` at `e10489f6`); signed commits
  recorded on the branch.
