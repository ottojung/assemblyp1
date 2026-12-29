# Lean link audit for Section 8 (D29 full Lean check) (#506, M3/M4 support)

Status: small docs-only support packet, 2026-12-29, written against
`origin/optimal-noisy` at the branch base. It is not a theorem claim, not a
proof, and not a milestone-2/3/4 closure claim. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (exactly
`epsilon = 1/20` symmetric substitution; no other noise rate).

## What changed

`paper/sections/08-algorithmic-complexity.tex` (Section 8) now records a
factual verification note in the Lean-endpoints subsection: the full Lean
check of this manuscript's proof links, recorded as D29 `checklean.out`,
completed with BUILD-OK, PROOFLINKS-OK, LEANCHECKER-OK, and AXIOMS-OK: all
lean checks done, and the only axioms are `propext`, `Classical.choice`,
and `Quot.sound`.

No Lean source changed. No new theorem claim. No change to
`\mathcal U_a` or `\mathcal U_b`. The conditional status of
Theorem `thm:noisy-linear-optimal-conditional` is unchanged.

## Ledger

**Question.** Does Section 8 reference the D29 full Lean check result as a
factual verification note?

**Result.** Yes.

**Epistemic class.** [operational]: docs-only factual verification note.

**Assumptions.** Base `origin/optimal-noisy`; scope lock intact.

**Evidence.** `paper/sections/08-algorithmic-complexity.tex` contains the
verification note; `scripts/verify_506_paper_section8_leanlinkaudit.py`
checks the required tokens.

**Failed approaches.** None.

**Recommended next packet.** Continue M2/M3 residual work per scope lock.

**Branch/commit.** `research/506-s51-m4sec8leanlinkaudit-20261229`.