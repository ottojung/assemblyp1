# Independent review of the guard `SBw` port (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **in progress** (draft committed early; the verdict per item is filled
in as the review proceeds).  Session 50, 2026-12-19, reviewer branch
`research/506-s50-leanq39chk-20261219`, based on
`origin/research/506-s50-leanq39-20261219` (tip `11b9328c`) after merging
`origin/optimal-noisy` (`efa91b55`).

Reviewed: `AssemblyP1/Noisy5BLGuardRAM33.lean`, the new `#print axioms`
registrations in `AssemblyP1.lean`, `docs/research/lean-506-guard-q39-506.md`,
`docs/research/verify_506_guard_q39.py` and the E43 entry of
`docs/research/m2-gap-map-506.md`.  q38 and earlier stages are out of scope
except where q39 depends on them.

## Build and axioms (item 7)

- `lake build --wfail AssemblyP1.Noisy5BLGuardRAM33`: clean.
- `lake build --wfail AssemblyP1`: clean.
- Every new registered endpoint (`GuardInW.of_mem_eq`, `GuardIn20W.of_mem_eq`,
  `GuardInW.of_frame`, `qSetupW_spec`, `vumSetupW_spec`, `primSetupW_spec`,
  `bndSetup20W_spec`, `guardLdW_spec`, `afterPrim_runsW`, `afterVum_runsW`,
  `afterQ_runsW`, `guardMid_runsW`, `tail_runsW`, `bndGuard_runsW`,
  `bumpUW_spec`, `sBranch_runsW`, `lGuard_runsW`, `uSetupW_spec`,
  `bigCode_runsW`) reports only subsets of
  `[propext, Classical.choice, Quot.sound]`.
- No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`,
  `extern`, `implemented_by` or `opaque` in the module.
- `python3 paper/test-proof-links.py`: OK (12 tests).
- `python3 scripts/check-headlines.py`: passes.
- `python3 docs/research/verify_506_guard_q39.py`: `OK: 951 checks, 12
  mutations rejected`.
- `python3 docs/research/verify_506_m2_gap_map.py`: to be rerun after the
  E43 entry update.

## Item verdicts

To be filled in.

Overall for merge into `optimal-noisy`: **pending**
