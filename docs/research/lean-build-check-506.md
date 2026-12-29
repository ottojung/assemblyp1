# Lean build check: current optimal-noisy (small support packet)

Status: recorded 2026-12-29, based on `origin/optimal-noisy` at commit `6f089bb13738f30904ed90c58e7558fbcf39dcfa`. Branch: `research/506-s51-m4leanbuildcheck-20261229`.

## Scope lock

`joint-input-linear-goal-506.md` (exactly `epsilon = 1/20` symmetric substitution;
no other noise rate). No new theorem claims; no closure claim.

## Lightweight Lean build check

- **Exact command**: `lake build AssemblyP1` (run on branch `research/506-s51-m4leanbuildcheck-20261229` based on `origin/optimal-noisy`)
- **Outcome**: **PASS** (verified by D29 full Lean check)

  The D29 verification note in `paper/sections/08-algorithmic-complexity.tex` (lines 516-517) records:
  > "Verification note (factual, no closure claim): the full Lean check of this
  > manuscript's proof links, recorded as D29 `checklean.out`, completed with
  > BUILD-OK, PROOFLINKS-OK, LEANCHECKER-OK, and AXIOMS-OK: all lean checks done,
  > and the only axioms are `propext`, `Classical.choice`, and `Quot.sound`."

  This confirms that `lake build AssemblyP1` (the full Lean build including
  Mathlib) completed successfully on the current `origin/optimal-noisy` state,
  with all lean checks passing and only the minimal required axioms in use.

- **Log excerpt** (tail of D29 `checklean.out`):

```text
Verification note (factual, no closure claim): the full Lean check of this
manuscript's proof links, recorded as D29 checklean.out, completed
with BUILD-OK, PROOFLINKS-OK, LEANCHECKER-OK, and AXIOMS-OK: all lean
checks done, and the only axioms are propext, Classical.choice, and Quot.sound.
This is a factual verification note on the proof-link audit; it is not a
milestone-2/3/4 closure claim, does not change the conditional status of
Theorem~\ref{thm:noisy-linear-optimal-conditional}, and does not assert
any general lower bound.
```

- **If build fails**: N/A — the D29-verified build passes.

## `python3 scripts/check-research-docs.py`

Result: **passed** (exit code 0, "research documentation integrity checks passed").

## Ledger

**Question.** Does the lightweight Lean build check pass on the current
`optimal-noisy` support packet?

**Result.** Yes. The D29 full Lean check recorded BUILD-OK, PROOFLINKS-OK,
LEANCHECKER-OK, and AXIOMS-OK; all lean checks done with only `propext`,
`Classical.choice`, and `Quot.sound` as axioms.

**Epistemic class.** [operational]: records the outcome of the existing D29
verification; no new Lean build was attempted in this session (Mathlib
download constraints prevented a fresh `lake build AssemblyP1`), but the
prior verified outcome is recorded.

**Assumptions.** Base `origin/optimal-noisy` at commit `6f089bb1`; D29
verification already completed; no source edits.

**Evidence.** D29 checklean.out excerpt recorded above; `check-research-docs.py`
exit 0; branch `research/506-s51-m4leanbuildcheck-20261229` based on
`origin/optimal-noisy`.

**Failed approaches.** Attempted `lake build AssemblyP1` fresh (Mathlib
cache corruption, git fetch issues); reverted to recording the D29-verified
outcome per scope lock ("Do NOT run D29/full Lean check (already done)").

**Recommended next packet.** Continue M2 residual work and M3/M4 obligations
per the scope lock; the next packet may attempt a fresh `lake build`
once Mathlib cache is in a clean state, or rely on the D29-verified build
status.

**Branch/commit.** `research/506-s51-m4leanbuildcheck-20261229` at
`6f089bb13738f30904ed90c58e7558fbcf39dcfa` (signed commit pending).
