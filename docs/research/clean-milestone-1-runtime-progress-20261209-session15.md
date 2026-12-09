# Session 15: operational refinement of the clean estimator

Started at 2026-12-09 00:28:38 UTC on marceline-dev. This session continues
the outstanding operational gate of #506, not the statistical or
source-level cost gate already established at 820b784.

## Checked integration

- abe6349: finite-word registers, addressed memory, confidence tape, fixed
  structured instructions and exact charged big-step semantics.
- 67fe6a6: deterministic instruction dispatch; exact small-step realization
  of a Runs derivation; uniqueness of successful output and halting time.
  Capped confidence decoding preserves memory and consumes exactly the
  necessary bit prefix. Canonical inputs take at most
  18*(floor(log2 n)+2)+12 steps for n>0.
- 6df8c0d: direct row-major read addressing and overlap comparison.
  The initialized overlap block takes at most 18*(L-d)+21 steps, stops
  on the first mismatch and preserves input memory and the bit tape.
- 0f4ce2b: fixed arithmetic blocks for round, within, and length interval
  checks (13, 27 and 29 steps). The actual-width hypotheses cover failed
  candidates as well as successful ones.
- 83af6df: flat representative-count minimum scan including the empty
  case; at most 15*E+8 steps.
- 70cdf7d: actual initialized decoder/overlap runs in the deterministic
  interpreter at width 16W, W=floor(log2(nL+L+2))+8.
  The sum of overlap-call budgets over every attempted near placement is
  at most 928*n*L, including rejected placements. This does not count
  enumeration/dispatch/candidate evaluation as part of the overlap call.
- 55b7265: independently checked worker result d2d9542, one fixed
  unsigned sparse-score accumulation body over flat pairs and a shared
  log table. It takes 23 steps, updates mass and dot exactly, advances the
  pair address by two, decrements remaining count, preserves memory and
  tape. Actual score-fit hypotheses imply head-pair arithmetic fits.
- 03f09fc: fixed indexed read and write blocks, five steps each;
  checked exact read/write and frame for all other memory cells.

Strict lake build --wfail: 9654 jobs. All nine generated-code sharing/
placement checks pass. New operational proofs use only standard Lean
axioms, with no sorryAx. The previous statistical theorem and source-level
cost certificate are unchanged.

## Scope and open obligations

This is a structured abstract word RAM, with finite words, a separate
counted sequential bit tape, and random-access word memory. Row-major input
memory is the initial representation; it is not a free run-time copying
operation. The interpreter is an executable specification, not a claim
about native Lean's implementation of memory updates.

Local instruction-level certificates are not an end-to-end operational
certificate for the estimator. Still required: connect complete sparse
accumulation and signed score; full log-table setup; dictionary and suffix
automaton construction and traversal; graph and representative preparation;
weighted Euler realization; outer candidate scans; compose disjoint
regions, initialization, bounded allocation, and actual output. In
particular, do not count a source-language subroutine as a unit-cost
instruction. The other isolated worker worktrees contain partial proofs
which have not been accepted unless independently checked and integrated.

No noisy model work, estimator or objective changes, manuscript work,
or merge into main. Keep the clean operational gate open.

Final addition: CleanSuffixRAMWalk proves the encoded row read and exact
single-store refinement of setTransA, with unchanged other fields/rows.
The full suffix walk/redirect loop is still open. The strict build now
passes 9655 jobs with standard axioms only.
