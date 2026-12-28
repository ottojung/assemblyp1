Question: Independent audit of two-block certificates in the band `L < h < 2L` plus three-block O3 certificates (`origin/optimal-noisy` at `1129d802`, #506 M2, audit-first).

Result: PASS with repairs R-TBC-1..R-TBC-3. The investigation is precise and correctly distinguishes proved/conjectured/open; no new theorem or closure claim; scope lock intact; verifier passes post-repair; merge-clean against `origin/optimal-noisy` (only new files added). Substantive repairs: R-TBC-1 end-pattern coverage convention (`s0 = 171/3136`); R-TBC-2 affordability arithmetic convention; R-TBC-3 verifier convention. Audit note: `docs/research/twoblockcertsband-506-audit.md`. Audited files: `docs/research/twoblockcertsband-506.md`, `docs/research/verify_506_twoblockcertsband.py`. Delegated checks: `verify_506_band_two_block.py`, `verify_506_three_block_o3.py`, `verify_506_three_block_next.py`.

Epistemic class: Audit note; no new mathematical claim; no Lean. Repairs are statement/convention-level, not changes to any proved result. Milestone 2 not claimed.

Assumptions: #506 scope lock; exactly epsilon = 1/20; band instance L=1000, h=1600; O3 instance L=1000, h=7000; the audited note's own assumptions.

Evidence: `verify_506_twoblockcertsband.py` prints `OK: 4 checks passed (A B C L)`; `--mutate` exits 1 after reporting caught mutations; `python3 scripts/check-research-docs.py` passed. Audit note Section 0 verdict table.

Failed approaches: None new; the audited note's own obstructions (end pattern alone on B2, full 3-block row cost, doubly-anchored 3-block on O3) accepted as stated.

Recommended next packet: Prove or refute completeness of the sliding family `EA_k` for band candidate heads; or construct an affordable 3-block family for O3-type candidate heads/windows (data-chosen anchors) with an `O(nL)` accounting proof or obstruction.

Branch/commit: `research/506-s51-twoblockcertsbandaudit-20261226` @ `dcc1cf0f7478fb2f009b0a2159577c0ed404e260`. Signed (Otto Jung key), pushed to origin, verified via ls-remote.