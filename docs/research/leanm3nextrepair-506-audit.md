# Independent audit: Lean M3 next-step repair `research/506-s51-leanm3nextrepair-20261226` (#506)

Audit-first packet. Target branch: `origin/research/506-s51-leanm3nextrepair-20261226`
(commit `21ed0b3b8af1b6593c577772188802865cc08ce2`, one repair commit on top of
the original `038ded21daeffb0d4211db54aa53955e9be74ece`).
Base: `origin/optimal-noisy` (`f91c8183a09a98a5a29c6d327e6d98b84a8d8825` at audit time).
Prior FAIL audit: `docs/research/leanm3next-506-audit.md` (commit `7e97e4e7`, on branch `origin/research/506-s51-leanm3nextaudit-20261226`; not on `origin/optimal-noisy`) — FAIL with repairs.
Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## Verdict

**FAIL with repairs.** The repair fixes the cited `lr_markov_pi_subpmf` induction
problem (repair 1 is correct as stated). It does **not** fix the cited
`lop_second_half_finite` build failure: the added `variable [DecidableRel equiv]`
is ill-scoped (`equiv` is a theorem argument, not a section variable), and the
instance-sensitive filter/composition issue identified by the prior audit remains
(`classical` inside sub-proofs produces filter terms whose `DecidablePred`
instances can differ from those in the theorem statement / `error_le_sum` result;
the conclusion filter over existential `badSound`/`badComplete` also lacks a
decidable instance without `open Classical`). No `sorry`/`admit`/`axiom`
declaration appears in source text of either changed file. No new theorem/closure
claim beyond the stated Lean lemma. Scope lock intact.

## Target / diff

Repair commit `21ed0b3` changes only:

- `AssemblyP1/LikelihoodRatioMarkov.lean`
- `AssemblyP1/LeanM3LOPFinite506.lean`

No other files changed (the note `docs/research/leanm3lopfinite-506.md` is the
unchanged original from `038ded21` and still reports "build blocked by environment
disk I/O / not yet kernel-checked"). Total diff vs `origin/optimal-noisy` is the
same 3 files as the original packet.

## Static source checks

Scanned both changed Lean files (target-branch versions) for actual
`sorry`/`admit`/`axiom` tokens outside comments: **none**. The only matches are
inside the module doc comment stating "introduces no `axiom`/`sorry`/`admit`".

`#print axioms` commands present:
- `LikelihoodRatioMarkov.lean`: `lr_markov`, `lr_markov_pi`, `lr_markov_pi_subpmf`.
- `LeanM3LOPFinite506.lean`: `lop_second_half_finite`.

## Repair 1 — `lr_markov_pi_subpmf` (PASS)

Cited FAIL: broken induction -> type mismatch; `sorryAx` in `#print axioms`.

Repair applied:
- added `import Mathlib.Algebra.Order.GroupWithZero.Basic`;
- replaced the manual induction with
  `have hpow : (∑ ω, q ω) ^ n ≤ 1 := pow_le_one₀ hmass hq1`.

This directly addresses the cited cause. `pow_le_one₀ hmass hq1` matches the
available hypotheses (`hmass : 0 ≤ ∑ ω, q ω`, `hq1 : ∑ ω, q ω ≤ 1`) and is the
standard Mathlib lemma for this inequality. The prior audit already confirmed
that this exact one-line replacement makes the module build with
`[propext, Classical.choice, Quot.sound]` only (no `sorryAx`). The repaired
source keeps the same theorem signature and proof structure otherwise.

Residual note (not a FAIL): `_hp1` remains an unused hypothesis (kept for
signature stability; harmless).

## Repair 2 — `lop_second_half_finite` (FAIL)

Cited FAIL: Decidable synthesis, unknown `ring` tactic, type mismatch from
instance-sensitive filter composition; `sorryAx` in `#print axioms`.

Repairs applied:
- added `variable ... [DecidableRel equiv]`;
- replaced `by ring` with `rw [mul_one_div]` / `rw [mul_div_assoc]`.

Problems:

1. **Ill-scoped variable (compile error).** `variable {α Ω : Type*} [Fintype Ω]
   [DecidableRel equiv]` references `equiv`, but `equiv` is not a section
   variable — it is an explicit argument of `lop_second_half_finite`. This does
   not elaborate as intended; `equiv` is unknown at the `variable` line.

2. **Decidable synthesis for the conclusion/filters remains unresolved.** The
   theorem statement filters over `fun ω => badSound ... ∨ badComplete ...` and
   over `¬ equiv g S` inside `badComplete`/`F.filter`. `LengthOrderedErrorBound`
   avoids this by `open Classical` at file scope; the repaired module does not.
   Adding a correctly-scoped `[DecidableRel equiv]` argument would not by itself
   provide decidability for the existential `badSound`/`badComplete` predicates.

3. **Instance-sensitive filter composition remains.** The prior audit identified
   that `classical` inside the sub-proofs makes the locally-defined `sf`/`cf`
   filter terms use different `DecidablePred` instances than the theorem
   statement / `error_le_sum` result, causing the `le_trans (le_trans her htotal)
   hbudget` composition to fail to unify. The repair keeps `classical` inside the
   sub-proofs and keeps the same composition; it does not apply the audit's
   suggested structural fix (make decidability explicit / avoid instance-sensitive
   filter composition, e.g. by `open Classical` or by reusing statement terms
   without re-filtering under local `classical`).

4. **`ring` replacement is fine but insufficient.** `rw [mul_one_div]` and
   `rw [mul_div_assoc]` are valid for the two arithmetic goals and remove the
   `ring`-tactic dependency. This is a correct micro-fix, but it does not address
   the blocking errors.

## Build

`lake` is not available in this worktree's PATH (`which lake` not found; no
`~/.elan/bin`, no `.lake` build directory in this worktree). A targeted Lean
build (`lake build AssemblyP1.LeanM3LOPFinite506`) was **not feasible** here.
No full Lean check was started.

Build status is therefore reported from static inspection plus the prior audit's
kernel-build evidence:

- `lr_markov_pi_subpmf`: prior audit reproduced a clean build after the same
  one-line `pow_le_one₀` repair (standard axioms only). The repair matches.
- `lop_second_half_finite`: prior audit showed this module fails to build as
  submitted (and still failed after partial Decidable/ring repairs); the present
  repair does not address the decisive instance-scope/composition defects, so
  there is no evidence the cited failure is fixed.

## Scope lock / claims

- No new `sorry`/`admit`/`axiom` declarations in source.
- No theorem/closure claim beyond the stated Lean lemma.
- Scope lock respected (epsilon=1/20 only, no other rates, no milestone 2/3
  completion claim, no general lower bound claim).
- The note on the target branch remains stale (claims build blocked / not
  kernel-checked; does not record this repair).

## Recommended next packet

1. Fix `lop_second_half_finite` by matching the dependency style: `open Classical`
   at file scope (or pass explicit decidable args consistently), remove the
   ill-scoped `[DecidableRel equiv]` variable, and make the `error_le_sum` /
   sub-proof filter terms definitionally align (avoid redefining filters under a
   different `classical` instance; reuse the statement terms).
2. Run `lake build AssemblyP1.LeanM3LOPFinite506` and record `#print axioms` for
   both `lr_markov_pi_subpmf` and `lop_second_half_finite`.
3. Update `docs/research/leanm3lopfinite-506.md` to reflect the actual build/axiom
   status (or mark as unverified).

## Ledger

- Question: Independent audit of repair branch
  `origin/research/506-s51-leanm3nextrepair-20261226` (21ed0b3b) for #506 M3,
  following FAIL audit 7e97e4e7.
- Result: FAIL with repairs. Repair 1 (`lr_markov_pi_subpmf` induction ->
  `pow_le_one₀`) correctly fixes the cited issue. Repair 2 (`lop_second_half_finite`)
  does not fix the cited Decidable/instance-mismatch build failure; it introduces
  an ill-scoped `variable [DecidableRel equiv]` and leaves the filter-instance
  composition problem unresolved.
- Epistemic class: source-level audit + logical/type inspection against prior
  kernel-build evidence. No new Lean build executed here (lake unavailable).
- Assumptions: target `21ed0b3b`; original `038ded21`; prior FAIL audit
  `7e97e4e7` / `docs/research/leanm3next-506-audit.md`; base
  `origin/optimal-noisy` `f91c8183`; scope lock in
  `docs/research/joint-input-linear-goal-506.md`.
- Evidence: `git show` diffs/source for 038ded21 and 21ed0b3b; static token scan;
  `AssemblyP1/LengthOrderedErrorBound.lean` API (`open Classical`, `error_le_sum`
  signature); prior audit build evidence recorded in `leanm3next-506-audit.md`.
- Failed approaches: targeted Lean build not feasible (no `lake` / no `.lake`).
- Recommended next packet: apply the structural `open Classical` / explicit-instance
  fix to `lop_second_half_finite`, build, record axioms, update note.
- Branch/commit: `research/506-s51-leanm3nextrepairaudit-20261226` (this audit commit).
