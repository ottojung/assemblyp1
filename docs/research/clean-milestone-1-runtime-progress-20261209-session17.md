# Clean operational RAM refinement — session 17 (2026-12-09 UTC)

Scope: issue #506, clean operational gate only. Base 017cbd4. Source
estimator, statistical target, model, and manuscript unchanged. All
execution claims below concern the fixed word-RAM Code/Runs semantics.

## Integrated verified results

- 4705532: ratioFixed initialization and actual-width refinement;
  AC row load/store and suffix existing-transition stop fragment.
- 631f45e: fetch penalty words directly from shared table; actual
  dimensions imply product fits; score_from_table costs <= 24E+39.
- 85eec8f, 12c2382: signed winner comparison (including zero, ties,
  invalid candidates), exact first-winner policy; score_select
  costs <= 24E+61. No new statistical selection rule.
- ad2ce1a: conditional winner copy, 12h+12 charged steps when copied,
  2 otherwise, descriptor preserved.
- 3b7dd88, 51bdac9: fixed spill/restore sequences, frame conditions,
  fixed callee composition; costs 8k+1 each, and combined overhead
  16k+4. Register 31 is spill base. Nested height/displacement
  controller visits exactly nearPairList. Root suffix missing write
  branch has a checked Runs derivation.
- 19a08e9, 95f6e75: near placement and candidate evaluator interface,
  exact consecutive pair controller. Shifted natural encoding of
  signed balance updates, distinct and same endpoints, actual fits.
- 2863645, ff1636e: input_pairs reads actual row-major first block;
  nearList_fold identifies the exact existing source fold;
  near_source_runs composes the entire enabled pair/grid controller
  with budget <= (32*(67+c)+530)*n*L+1 if eval costs <= c*L.
  All evaluation contracts explicitly require Runs of fixed code
  and frame/representation preservation. No unit-cost callback.
  Fixed Euler pop block and nonroot missing suffix transition step.
  Trie ownership frame and fresh child pointer representation.

## Independent checks

Strict lake build --wfail: 9687 jobs passed.
All nine targeted compiled sharing/placement checks passed.
The checked new theorem dependencies are standard Lean axioms only;
no admitted proof or new axiom in the integrated diff.
git diff --check clean. 3098 Lean lines added across 18 files
(17 new modules, one extended). Eleven signed implementation commits.

## Remaining obligations, in scope order

1. Near guard/cap/register initialization: draft in
   /tmp/ram17-CleanRAMNearGuard.lean; arithmetic Safe proof exceeded
   initial heartbeat budget and is not integrated. The enabled
   controller theorem requires initialized registers and disjoint input
   and scratch regions; the evaluator contract remains open.
2. Dictionary insert/add and ownership-set update, actual AC build
   and whole scan. Trie link theorem assumes separation, not a proof
   of allocation or full insertion. Worker AC code skeleton at
   6845be5 is not a correctness theorem and is not integrated.
3. Actual log normalization and shared table build: worker
   05be87e is a partial scan skeleton (not full loop refinement);
   not integrated. Ratio computation itself is now checked.
4. Suffix walk loop induction, relocation/frame, redirect and clone,
   append/threshold/circular indexing. All three walk body branches
   now checked separately.
5. Full graph balance loop, remaining graph preprocessing,
   Euler traversal/spelling. Push and pop are checked separately;
   no traversal theorem is claimed.
6. Compose actual near evaluator and large driver, global memory
   ownership/layout and end-to-end fixed RAM code. Derive final
   O(nL) operational theorem before moving to noisy stage.

Worker commits remain on their respective ram17 branches. Do not
integrate partial sketches as completed operational refinements.
