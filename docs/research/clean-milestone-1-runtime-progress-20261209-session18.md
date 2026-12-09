# Clean operational milestone — session 18

Started 2026-12-09 05:47:34 UTC on marceline-dev. Scope remains issue
#506, clean-model fixed word-RAM refinement, with source estimator and
statistical objective unchanged. No noisy-model, manuscript, or main
branch changes.

## Integrated results

- 8e4529f: actual near guard and cap initialization, both branch paths.
  Guard program costs 42 steps; full guarded controller costs at most
  (32*(67+c)+530)*n*L+45, conditional on the fixed evaluator contract
  with per-candidate bound c*L.
- 6be9ff4: score replacement flag and actual score/copy composition,
  including pointer saves/restores and tie handling; cost <= 24E+12h+110.
  Full suffix walk execution from the encoded automaton and initialized
  registers. Euler emission block (subsequently improved).
- 4eeb648: representative-pair minimum, interval check and short-circuit
  flat-memory filter (<=68R+61). WinnerAt ties the actual persistent
  DNA buffer and descriptor to the full source winner, not just a length.
  Suffix walk bound <=26*(W+1)+1 where W is actual transition writes,
  rather than available fuel; preserves the bit tape. Euler emission
  now preserves separate stack and output pointers. Trie fresh-link
  ownership and parent/sibling separation lemmas; not a full insert loop.
  Exact log normalization doubling scan, conditional on initial scan
  registers and width bound, costs 12*Nat.log2(j)+1.
- 6a54034: 65-step read-only descriptor loading and initialization
  for score evaluation. Signed balance offset per-step invariant and
  prefix magnitude bound. Excluded worker 322edc7's input-dependent
  unrolled foldCode: it does not establish a fixed-program memory scan.

## Remaining gate

Actual candidate preparation (anchor, local index/cells, pair arrays,
descriptor generation), evaluator integration and scratch memory
ownership are still needed. Dictionary insertion/allocation and full
AC build/stream scan, shared log entry construction and table, suffix
relocation/redirect/clone/append/threshold queries, actual fixed graph
balance scan and graph preprocessing, Euler traversal and spelling,
global memory layout and driver composition remain open. No end-to-end
operational complexity theorem is claimed. The full clean gate must
close before the noisy phase.

## Checks

Strict build at the intermediate checkpoint completed 9695 jobs.
The nine compiled sharing/placement checks all passed. The final
combined check and any subsequent integrations are recorded below.

Final integration: CleanRAMPreparedEval.prepared_runs verifies actual
anchor-flag branch, pair filter, descriptor loads, sparse score and
persistent winner update in <=68R+24E+12h+240 steps. The theorem
preparedScore_eval identifies the prepared score with the unchanged
source evaluator when arrays and anchor flag represent its local data.
This is not the full evaluator: preparation, register spill protocol,
and scratch frame integration with the outer controller are open.

Final strict build passed all 9698 jobs; audited theorem dependencies
are standard Lean axioms. No sorry/admit/new axioms in the integrated
Lean diff. The AC worker 20c0b19 has a fixed body execution skeleton
but not the semantic step/loop proof; retained on its worker branch.
The input-dependent unrolled balance code is likewise not integrated.
