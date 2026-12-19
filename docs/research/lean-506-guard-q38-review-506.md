# Independent review of q38: inhabiting the width-dependent guard bundle (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **in progress.**  Independent review of branch
`research/506-s50-leanq38-20261219` (tip `fcdbe8a7`) for packet item E43 of
milestone 3.  Exactly `epsilon = 1/20`; no other noise rate is considered.

Reviewer worktree: `research/506-s50-leanq38chk-20261219`, based on
`origin/research/506-s50-leanq38-20261219` after merging
`origin/optimal-noisy` (`d1d12619`).

## Progress so far

- Packet read: `AssemblyP1/Noisy5BLGuardRAM32.lean`, the ten new `#print
  axioms` registrations in `AssemblyP1.lean`,
  `docs/research/lean-506-guard-q38-506.md`,
  `docs/research/verify_506_guard_q38.py` and the E43 gap-map entry.
- `python3 docs/research/verify_506_guard_q38.py`: `OK: 1433 checks, 19
  mutations rejected`.
- `python3 docs/research/verify_506_m2_gap_map.py`: `OK: 1200 gap-map
  checks passed`.
- `python3 scripts/check-research-docs.py`: `research documentation
  integrity checks passed`.
- Lean build and the extended mutation suite are pending.

The per-item verdicts and repairs will replace this section.
