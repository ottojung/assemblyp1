Question: Repair the gap-map pending list per audit R-GM589-1/R-GM589-2 (#506 P5): restore 75a50ba0 (o2-dominant-next) to the pending list and refresh the pending list against current origin/optimal-noisy head (move 0f03741a, 55795575, 5d11b70f out as now merged; keep 87d92331 and 1fc2e688). No math changes, no closure claim.

Result: Edited `docs/research/list-completeness-map-506.md` pending block in the merges 586-593 record to restore `75a50ba0`, retain `87d92331`/`1fc2e688`, and note `0f03741a`, `55795575`, `5d11b70f` resolved by merges 590/592/594-595. No leaf label changed. Verifiers green: `verify_506_m2_gap_map.py` (1844 checks), `scripts/check-research-docs.py`, `verify_506_list_completeness_map.py` (1269385 checks).

Epistemic class: Source-fact bookkeeping repair (not a proof, not an audit, not a closure claim). No mathematical content changed.

Assumptions: Scope lock #506 M2 unchanged. Branch based on `origin/optimal-noisy` at `84fa07cd`. No new theorem or closure claim.

Evidence: `docs/research/list-completeness-map-506.md` diff (7 lines). Verifier outputs OK. Commit signed by Otto Jung key. Push verified via ls-remote.

Failed approaches: None (bookkeeping repair).

Recommended next packet: Continue #506 milestone-2 fronts (shared (P-sound) self-check / X10' remainder / near-full near-repeat bootstrap) per list-completeness map; no milestone completion claimed.

Branch/commit: `research/506-s51-gapmapupdate589repair-20261226` @ `54fb41d8f81551bffb7d7745686e3633df22bd9a`. Signed, pushed to origin, verified via ls-remote.
