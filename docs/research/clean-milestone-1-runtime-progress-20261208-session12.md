# Clean milestone 1 — session 12, 2026-12-08

Issue #506. Selection branch; no changes to statistical goal, noise work, paper,
or main. Remote date at session start: 22:09:18 UTC.

## Results

* CleanPipelineRuntime and CleanEndToEndVisits bound the composed original
  phase envelope by 20096(nL+L) for every input with canonical confidence bits.
* CleanChargedExecution.execute_val connects the actual shortcut, guard,
  fallback, and main control flow to exactly the materialized output.
  Its visits field is ghost accounting, not part of the production API.
* CleanLogTableActualCost accounts for bit scans, powers, series recursion,
  both ratio setups, and writes. The revised entry charge is at most three
  times the earlier per-entry estimate. CleanCorrectedCharge includes that
  correction and additional realization/guard overhead; totalCharge_linear
  proves the uniform bound 60288(nL+L).
* CleanCounterWidth, CleanScoreWidth, and CleanScoreWordBounds bound rejected
  vectors before validation, log-table lookups, sparse score sums, every
  prefix accumulator, and both signed subtractions. The latter arithmetic
  fits a fixed multiple of W=log2(nL+L+2)+8; this is not a claim of native
  machine-integer implementation.
* CleanFinalCertificate.certificate proves in one statement that the
  explicit array API returns at most n+L symbols, satisfies the corrected
  phase envelope on all inputs, and recovers the true rotation class with
  probability at least 1-delta whenever n >= 10^10 Nstar. The algorithm
  receives neither the ceiling B nor the true genome length. The final
  decodeOutput theorem identifies the statistical result with the actual
  returned array. The comparator is unrestricted randomized finite-output.

All nine new Lean modules passed targeted checks with autoImplicit=false
and warningAsError=true. Printed dependencies of the new theorems contain
only propext, Classical.choice, Quot.sound (or subsets); no sorryAx.

## Acceptance status and limits

This is a verified **source-level charge certificate**, not a machine-level
operational semantics. Bounded-record visits use the conventional word-RAM
interpretation (fixed alphabet, array access/update on owned buffers,
constant-word arithmetic including division); the numerical envelope is
not a native Lean instruction count. Do not report machine-verified
wall-clock complexity. The new arithmetic lemmas separate invalid input
from statistical correctness, but a fully explicit machine-cost bridge
for all phases has not been formalized. No noise-stage work was begun.

The full library build started in session 11 with --wfail terminated with
338 warnings across 65 modules (including pre-existing selection-branch
proofs); its only error line is the final build failure. The log contains
no sorryAx. Do not suppress warnings globally to claim strict CI.
The normal full build completed successfully at 22:38:18 UTC (9639 jobs,
exit code 0). This includes all nine new modules. The strict warning gate
remains outstanding.

Verified code checkpoint: 0ecbb51, pushed to
research/506-clean-formal-selection-20261208.
