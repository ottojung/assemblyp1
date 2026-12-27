# Independent audit: Lean M3 next-step repair2 `research/506-s51-leanm3nextrepair2-20261226` (#506)

Audit-first packet. Target branch: `origin/research/506-s51-leanm3nextrepair2-20261226`
(commit `2b572935613d7084214fb169d98274dc3ebb4246`, one repair2 commit on top of
`origin/optimal-noisy` `f91c8183a09a98a5a29c6d327e6d98b84a8d8825`).
Prior FAIL audit (repair1): `docs/research/leanm3nextrepair-506-audit.md`
(commit `60f1805c5187bb6d108574af5c3ede705d8ac1bf`, branch
`origin/research/506-s51-leanm3nextrepairaudit-20261226`).
Prior FAIL audit context (original): `docs/research/leanm3next-506-audit.md`
(commit `7e97e4e74f211a031219ac350c9db532f7f8b7c1`, branch
`origin/research/506-s51-leanm3nextaudit-20261226`).
Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
Requested `HANDOVER.md` was not present on `origin/optimal-noisy` / this worktree.

## Verdict

**PASS (source-level audit; targeted Lean build not feasible in this worktree).**
The repair addresses each cited `lop_second_half_finite` Decidable
scope/instance-mismatch blocker from the prior FAIL audit, keeps repair 1
(`lr_markov_pi_subpmf` via `pow_le_one₀`) intact, introduces no
`sorry`/`admit`/`axiom` declaration in Lean source, makes no new theorem/closure
claim, and keeps the scope lock intact. A kernel build was not completed here
(lake/Mathlib cache not available within this environment's tool timeout), so
this is not a kernel-checked PASS.

## Target / diff

`git show --name-only 2b572935`:

- `AssemblyP1/LeanM3LOPFinite506.lean` (new)
- `AssemblyP1/LikelihoodRatioMarkov.lean`
- `docs/research/leanm3lopfinite-506.md` (new)

Diff vs `origin/optimal-noisy` is the same 3 files. No other files changed.

## Repair 1 — `lr_markov_pi_subpmf` (PASS, preserved)

Target file (`git show 2b572935:AssemblyP1/LikelihoodRatioMarkov.lean`) keeps the
prior repaired form:

- `import Mathlib.Algebra.Order.GroupWithZero.Basic` present.
- `have hpow : (∑ ω, q ω) ^ n ≤ 1 := pow_le_one₀ hmass hq1` present.
- No manual induction / no `sorry`. The unused `_hp1` hypothesis remains harmless
  (signature-stability note from prior audit).

This matches the repair already confirmed by the prior FAIL audit as the correct
fix for the original `lr_markov_pi_subpmf` build failure.

## Repair 2 — `lop_second_half_finite` Decidable scope/instance mismatch (PASS, source-level)

Prior FAIL audit (`leanm3nextrepair-506-audit.md`, 60f1805c) cited four blockers:

1. **Ill-scoped `variable [DecidableRel equiv]`** (compile error: `equiv` is a
   theorem argument, not a section variable). **Fixed:** no `variable [DecidableRel
   equiv]` line exists in `LeanM3LOPFinite506.lean`; `equiv` appears only as a
   theorem argument.
2. **Decidable synthesis for conclusion/filters unresolved.** **Fixed (source):**
   module-level `open Classical` is present (matching
   `AssemblyP1/LengthOrderedErrorBound.lean`, which also uses `open Classical`).
   The theorem keeps `[∀ ω g g', Decidable (beats ω g g')]` as an explicit
   argument, the same pattern used by `LengthOrderedErrorBound.error_le_sum`.
3. **Instance-sensitive inner `classical` filter redefinitions / composition
   mismatch.** **Fixed (source):** no `classical` tactic appears inside the proof
   body. `sf` and `cf` are plain `let` bindings using the same filter expressions
   as the hypotheses/budget; `her := error_le_sum ...` is applied directly; the
   conclusion filter is definitionally the same shape as `error_le_sum`'s result.
   The final composition is `exact le_trans (le_trans her htotal) hbudget`.
4. **`ring` replacement.** **Fixed:** uses `rw [mul_one_div]` and
   `rw [mul_div_assoc]`; no `ring` tactic.

Source evidence (target commit):

- `AssemblyP1/LeanM3LOPFinite506.lean`: `open Classical` at module scope; no
  `classical` block in proof; no `[DecidableRel equiv]` variable; `error_le_sum`
  called directly; `mul_one_div` / `mul_div_assoc` used.
- `AssemblyP1/LengthOrderedErrorBound.lean` (dependency, unchanged on base):
  `open Classical` at module scope and `error_le_sum` takes
  `[∀ ω g g', Decidable (beats ω g g')]`.

## Static checks

Scanned target Lean files for actual `sorry`/`admit`/`axiom` declarations/tactics
outside comments/doc strings by token search:

- `AssemblyP1/LeanM3LOPFinite506.lean`: only the doc comment mentions
  `axiom`/`sorry`/`admit` as "introduces no ..."; `#print axioms
  AssemblyP1.LeanM3LOPFinite506.lop_second_half_finite` present. No declaration.
- `AssemblyP1/LikelihoodRatioMarkov.lean`: no `sorry`/`admit`/`axiom` tokens;
  `#print axioms` present for `lr_markov`, `lr_markov_pi`, `lr_markov_pi_subpmf`.

No new theorem/closure claim: note states "Not a milestone-2/3 completion claim"
and "Not kernel-checked here"; commit message states "No new theorem/closure
claim; no sorry/admit/axiom".

## Scope lock

Matches [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md):
epsilon=1/20 only; primitive circular singleton own-length L-spectrum fibre
truths of unknown length h>=L>=2; branching allowed; n iid uniform-start oriented
reads of common length L; estimator gets neither h nor B; target
`N_A <= C N*(B,L,delta)` uniformly in `B>=L` and `0<delta<=1/8`; worst-case
word-RAM `O(nL)`. No other noise rates, no fixed-L-only extension, no
heterogeneous read lengths, no practical engineering, no general lower bound or
milestone completion claim.

## Build

Targeted Lean build (`lake build AssemblyP1.LeanM3LOPFinite506`) was **not
feasible** in this worktree/environment:

- `lake`/`elan`/`lean` are not on PATH; a system copy exists at
  `/home-old/.elan/bin/lake` with toolchain `leanprover/lean4:v4.34.0` matching
  `lean-toolchain`.
- This worktree had no `.lake/` cache. `lake exe cache get` was attempted (one
  command at a time) but exceeded the 120s tool timeout repeatedly and was
  terminated; no Lean build was started after termination. No full Lean check was
  run.

`python3 scripts/check-research-docs.py` was attempted but also exceeded the
120s tool timeout in this environment (the script scans ~1559 markdown files on
the slow drive and prints only at completion); no pass/fail output was produced.

## Ledger

- Question: Independent audit of
  `origin/research/506-s51-leanm3nextrepair2-20261226` (2b572935), repairing the
  LO-P finite second-half Decidable scope/instance mismatch (FAIL audit 60f1805c).
- Result: **PASS (source-level).** Cited blockers addressed: ill-scoped
  `[DecidableRel equiv]` removed; module-level `open Classical` added (matching
  `LengthOrderedErrorBound`); inner `classical` filter redefinitions removed so
  filters align; `ring` replaced by `mul_one_div`/`mul_div_assoc`. Repair 1
  (`lr_markov_pi_subpmf` / `pow_le_one₀`) preserved.
- Epistemic class: source-level audit (diff + full target files + dependency API
  inspection + prior audit comparison). No kernel build / no `#print axioms`
  execution in this environment.
- Assumptions: target `2b572935`; base `origin/optimal-noisy` `f91c8183`; prior
  FAIL audits `60f1805c` (`leanm3nextrepair-506-audit.md`) and `7e97e4e7`
  (`leanm3next-506-audit.md`); scope lock in
  `docs/research/joint-input-linear-goal-506.md`.
- Evidence: `git show`/`git diff` for 2b572935; full target Lean files; unchanged
  dependency `AssemblyP1/LengthOrderedErrorBound.lean`; prior audit notes; token
  scans for `sorry`/`admit`/`axiom`/`classical`/`DecidableRel`.
- Failed approaches: `lake exe cache get` (3 attempts, each killed by 120s tool
  timeout; no Lean build started); `python3 scripts/check-research-docs.py`
  (timed out at 120s while scanning docs on slow drive; no output).
- Recommended next packet: run `lake exe cache get` then
  `lake build AssemblyP1.LeanM3LOPFinite506` in an environment with Lean cache
  access; record `#print axioms` for `lr_markov_pi_subpmf` and
  `lop_second_half_finite`; then instantiate with `tupleLikelihood`/`IsPmf` and
  the noisy read law (Lemma PC).
- Branch/commit: `research/506-s51-leanm3nextrepair2audit-20261226` (this audit commit).
