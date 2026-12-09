# Clean operational RAM checkpoint — session 16

Start: 2026-12-09 02:23:44 UTC (1796783024), checked using server date.
Minimum requested stopping time: 02:53:44 UTC.

Scope: issue #506, same clean estimator, same statistical guarantee and
explicit output O(nL) objective. No noisy-stage work, manuscript changes,
estimator redesign or main merge.

## Integrated proofs

- d5b0398: CleanLogLoopRAM.seriesPairLoop_correct, exact 16M+1 steps for
  initialized ratio recurrence; initialization and table construction open.
- 827938d: CleanRAMSparseLoop.actual_loop, exact 24E+1 steps at actual
  width, source accumulator equality, memory and tape frame.
- 1ac6636: CleanRAMCopy.loop_runs, disjoint region copy, exact 12k+1.
- 160fecc: CleanRAMNearPlacement.placement_runs, full overlap/rejection
  and candidate materialization, preserving outside memory. Aggregate
  attempted-placement cost <= 1984 nL; outer enumeration still open.
- 4cb63f8: CleanRAMOutput, explicit genome copy, fallback zero writes,
  first-read shortcut output (decision itself still open).
- 8ffb4db: complete fixed-alphabet trie lookup with terminal record
  extraction; <= 13L+26 steps under recursive memory layout.
- ce336e3: terminal histogram increment, 15 steps with exact frame.
- a78c533: fresh eight-word trie row initialization, 83 steps;
  caller must establish allocation freshness and link ownership.
- 9acdc6b: exact flat-stack push block, seven charged steps, preserves
  all other cells; no claim of full Euler traversal refinement.
- 6dbbdb0: CleanRAMFinalScore.code_score, sign-magnitude exact score
  or rejection, 25 or 6 steps. Independently repaired worker snapshot.
- daed15d: CleanRAMScoreCompose.actual_score, scan plus signed score
  <= 24E+27, same source sparseScore and actual machine width. Caller
  supplies penalty-table entries and arithmetic bounds.
- d07ce56 and following self-loop commit: CleanRAMGraphBalance,
  exact unsigned endpoint memory effects (13 steps), all other cells
  preserved, and same-cell add/sub restoration. Signed-offset relation,
  full balance scan and driver still open. Signed magnitude bounds alone
  do not prove an unsigned encoding invariant.

## Verification and remaining work

Strict lake build --wfail passed 9670 jobs before the self-loop addition;
self-loop addition passes independent Lean check with standard axioms.
All nine compiled-sharing checks passed. No sorry or new axioms in
integrated theorems. Separate worker snapshots for log initialization,
AC row stepping and suffix RAM loop did not pass independent review and
are not integrated. Worker branches/worktrees retain the attempts.

Next: finish log initialization/table, dictionary insertion with ownership,
AC and suffix loops, signed graph balance and traversal, candidate driver,
global disjoint layouts and final operational certificate. Source-level
algorithm correctness and statistical theorem are unchanged. Do not equate
local certificates or source-level operation counts with a complete machine
program. Proceed to noisy milestone only after the clean operational gate.
