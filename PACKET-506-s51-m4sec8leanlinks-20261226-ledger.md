# Packet ledger — 506-s51-m4sec8leanlinks-20261226

## Question
M4 (small exact step): identify or fix one concrete missing Lean-link/build issue, or add one checked link/note, for the Section 8 epsilon=1/20 result, without claiming M4 complete.

## Result
- Inspected Section 8 (`paper/sections/08-algorithmic-complexity.tex`), the proof-link generator/tests (`paper/generate-proof-links.py`, `paper/test-proof-links.py`, `paper/verify-proof-links.py`), and the appendix-B ledger.
- Found one concrete missing local Lean-link/note: Section 8.5 names the kernel-checked noisy B=L guard endpoints (`Noisy5BLGuardCapstone.e43_guardSampleSize_general`, `Noisy5BLGuardSampleSize.feasible5_sampleSize`, `Noisy5BLGuardSampleSize.exists_feasible5`, `Noisy5BLGuardSampleSize.sampleSize_le_const_mul_Nstar5`, `Noisy5BLGuardSampleSize.guardSample_le_const_mul_Nstar5`) in text, but the local Section 8.4 endpoint table omitted them.
- Fixed by adding those five rows to `paper/sections/08-algorithmic-complexity.tex` Table `tab:noisy-lean-endpoints` (kernel-checked, same declarations already linked in appendix B). No new theorem/closure claim.

## Epistemic class
Checked paper-source/link bookkeeping fix (documentation-level). Not a proof of milestone 2/3/4 closure.

## Assumptions
- Scope lock from `docs/research/joint-input-linear-goal-506.md` (issue #506, epsilon=1/20 only) applies.
- The cited Lean declarations remain those already present on `origin/optimal-noisy`; no Lean source changed.

## Evidence
- `python3 paper/generate-proof-links.py --output /tmp/opencode/lean-proof-links-test.tex` passes; 432 exact declaration locations (unchanged, confirming the added refs were already in appendix B).
- `python3 paper/test-proof-links.py` passes (12 tests).
- `python3 scripts/check-research-docs.py` passes.
- No Lean build run (no `.lean` changes).

## Failed approaches
- None; the missing local-table link was identified by inspection and confirmed by the existing proof-link generator/test.

## Recommended next packet
- A focused M4 pass to check whether Section 8.5's "linked in the ledger row for this theorem" pointer should name the appendix-B row/key explicitly (small paper note), or to run a full paper build in an environment with TeX/Guix to catch any remaining LaTeX/link issues; keep M2/M3 closure claims out of scope.

## Branch and commit
- Branch: `research/506-s51-m4sec8leanlinks-20261226`
- Commit: (see git log on this branch)
