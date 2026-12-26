# Independent audit: listmapv2-repair2-506-review.md repair (R-AUD-1/R-AUD-2) (#506, exactly `epsilon = 1/20`)

**Date:** 2026-12-26
**Audit target:** `origin/research/506-s51-listmapv2repair2fix-20261226` at `c2e4c581387ecf5babef0b8357ad72d80c4a27c4` ("research: repair listmapv2-repair2 review note per audit (#506)"), which modifies `docs/research/listmapv2-repair2-506-review.md`. Audited from scratch; this agent is not the author of the target.
**Prior audit:** `docs/research/listmapv2-repair2-506-audit.md` at `0f5607fa44dd6c148ed1ff1839d89797e2e0358e` (PASS with minor repairs R-AUD-1, R-AUD-2; that note is not on `origin/optimal-noisy` at this audit base).
**Audit base / working tree:** `origin/optimal-noisy` at `472819d83e90fb68518ce56d2e41c2f9c993ee10` in a clean worktree; audit note written on `research/506-s51-listmapv2repair2fixaudit-20261226` (based on `origin/optimal-noisy`).
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2 only; exactly `epsilon = 1/20`; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; `n` iid uniform-start oriented reads of common length `L`; estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L`, `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output). No milestone-2 closure claim.

## 0. Verdict

**PASS.** The prior audit's two minor documentation/traceability repairs (R-AUD-1, R-AUD-2) were applied in `c2e4c581` exactly as requested. The repaired claims match the actual files/commits checked. No milestone-2 closure claim is present. The target branch is merge-clean relative to current `origin/optimal-noisy` (1 ahead / 0 behind); this is a change from the prior audit's target branch state (cf44695c was 1 ahead / 14 behind). One residual traceability note is recorded (non-blocking, not requested by R-AUD-1/R-AUD-2).

## 1. Target commit / merge-cleanliness

| Check | Result |
|---|---|
| Target commit | `c2e4c581387ecf5babef0b8357ad72d80c4a27c4` = "research: repair listmapv2-repair2 review note per audit (#506)"; parent `472819d83e90fb68518ce56d2e41c2f9c993ee10` (`origin/optimal-noisy`). |
| Target branch | `origin/research/506-s51-listmapv2repair2fix-20261226` -> `c2e4c581387ecf5babef0b8357ad72d80c4a27c4` (`git ls-remote` confirmed). |
| Original audited branch/commit (context) | `origin/research/506-s51-listmapv2repair2-20261225` -> `cf44695c8214ebdee6ed9ea6a18aaac9ceac37b9` (`git ls-remote` confirmed). Prior audit target. |
| Files changed by c2e4c581 | `docs/research/listmapv2-repair2-506-review.md` only (2 insertions / 2 deletions). |
| Merge-cleanliness vs current `origin/optimal-noisy` (`472819d8`) | merge-base(`c2e4c581`, `origin/optimal-noisy`) = `472819d8`; ahead/behind = **1 ahead / 0 behind**. **Merge-clean**. |
| Contrast with prior audit target | Prior audit reported `cf44695c` as 1 ahead / 14 behind `origin/optimal-noisy` (merge-base `1fe7df28`), not merge-clean. The repaired commit `c2e4c581` is instead parented on current `472819d8`, so it is merge-clean. |
| Cited map/v2 files unchanged since `1fe7df28` on current optimal-noisy | `git diff --name-only 1fe7df28..origin/optimal-noisy -- docs/research/list-completeness-map-v2-506.md docs/research/verify_506_list_completeness_map_v2.py docs/research/verify_506_list_completeness_map_v2_audit.py docs/research/verify_506_list_completeness_map_audit.py docs/research/verify_506_m2_gap_map.py docs/research/list-completeness-map-v2-506-repair-audit.md docs/research/list-completeness-map-v2-506-review.md` => no output. PASS (consistent with prior audit). |

## 2. R-AUD-1 / R-AUD-2 repair checks

| Repair (prior audit) | Required | Evidence in c2e4c581 | Verdict |
|---|---|---|---|
| R-AUD-1 (minor, stale review citation) | Cite historical blob/commit path for the original R-V2 review, or cite `list-completeness-map-v2-506-repair-audit.md` / restate requirements so the evidence trail resolves on current optimal-noisy. | The old link `Each row states the repair as required by [list-completeness-map-v2-506-review.md](list-completeness-map-v2-506-review.md)...` was replaced by: "Each row states the repair as required by the original R-V2-1..R-V2-10 review (preserved in git history as `b0dd9a2b:docs/research/list-completeness-map-v2-506-review.md`; repair application summarized in [list-completeness-map-v2-506-repair-audit.md](list-completeness-map-v2-506-repair-audit.md)), ..." Verified: `b0dd9a2b` exists (`b0dd9a2b8a65467841f7d39b4d17e9b590bd28c7`, "Research handover (#506): list-completeness map v2...") and `b0dd9a2b:docs/research/list-completeness-map-v2-506-review.md` is the original R-V2-1..R-V2-10 review (title "Independent audit: list-completeness-map-v2-506.md ... G1–G14...", dated 2026-12-24). `docs/research/list-completeness-map-v2-506-repair-audit.md` exists on optimal-noisy and summarizes R-V2-1..R-V2-10. No other stale "required by [list-completeness-map-v2-506-review.md]" citation remains in the target note. | PASS |
| R-AUD-2 (minor, ledger placeholder) | Replace "Commit and push recorded after this note is committed" with actual branch/commit (`research/506-s51-listmapv2repair2-20261225`, `cf44695c8214ebdee6ed9ea6a18aaac9ceac37b9`) and push/ls-remote evidence. | Ledger now reads: "Branch and commit. `research/506-s51-listmapv2repair2-20261225`, based on `origin/optimal-noisy` at `1fe7df28`. Commit `cf44695c8214ebdee6ed9ea6a18aaac9ceac37b9`; `git ls-remote origin refs/heads/research/506-s51-listmapv2repair2-20261225` shows `cf44695c8214ebdee6ed9ea6a18aaac9ceac37b9`." This matches the requested values and the ls-remote evidence is confirmed. | PASS |

## 3. Scope / claim-boundary check

- "No closure or milestone-2 completion claim is made" appears in §4 of the target note; G13 text quoted as "milestone 2 not claimed"; Theorem M2-C is described as conditional on `U(a) ∪ U(b)(n, delta)` with `U(a)` proved nonempty. PASS.
- No other noise rates, no general lower bound, no known-length-only/heterogeneous-length claim, no Lean claim, no merge-into-main claim. PASS.
- The note does not claim the original repair or this repair is merged into main; it factually describes the earlier repair as "merged into `origin/optimal-noisy` at `8222bdab`" (historical statement, unchanged by c2e4c581). PASS.

## 4. Residual traceability note (non-blocking)

The target note's header/ledger still describe the original packet context (`Packet branch: research/506-s51-listmapv2repair2-20261225`, `based on origin/optimal-noisy at 1fe7df28`, ledger records `cf44695c`). This is accurate for the original review note and is exactly what R-AUD-2 requested for the ledger. However, the repaired file now lives on `origin/research/506-s51-listmapv2repair2fix-20261226` at `c2e4c581` (parent `472819d8`). A reader could be momentarily confused about which branch/commit contains this repaired text. This is not requested by R-AUD-1/R-AUD-2 and does not make any claim false; if desired, a future touch could add a one-line "Repair commit" note. No repair required for this audit's PASS.

## 5. Ledger

- **Question:** Independently audit the repaired listmapv2-repair2 verification note on `origin/research/506-s51-listmapv2repair2fix-20261226` at `c2e4c581` (#506, HANDOVER priority 1 audit-first): were prior audit R-AUD-1/R-AUD-2 applied; do claims match actual files/commits; is there any milestone-2 closure claim; and is the branch merge-clean (base cf44695c/472819d8 context)?
- **Result:** PASS. R-AUD-1 and R-AUD-2 are applied as requested and match actual files/commits. No milestone-2 closure claim. Target branch is merge-clean (1 ahead / 0 behind `origin/optimal-noisy` at `472819d8`; parent is `472819d8`), unlike the original `cf44695c` branch which was 14 behind.
- **Epistemic class:** [verified by checker] for commit/file identity, diff scope, merge-base/ahead-behind, ls-remote confirmation, and `scripts/check-research-docs.py` pass; [audited] for citation/ledger content and scope/claim-boundary assessment.
- **Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); target note and cited files as named; `origin/optimal-noisy` at `472819d8` at audit time; no rerun of the numerical verifiers (prior audit reran them and the repair touched only two traceability lines).
- **Evidence:** §1 commit/file/merge-cleanliness table; §2 R-AUD-1/R-AUD-2 checks with git/blob/ls-remote evidence; §3 scope check; target diff `cf44695c..c2e4c581`.
- **Failed approaches:** none.
- **Recommended next packet:** none required by this audit; the repaired note is merge-clean and traceable. If desired, add a one-line repair-commit traceability note in a future touch (non-blocking).
- **Target branch/commit:** `origin/research/506-s51-listmapv2repair2fix-20261226` at `c2e4c581387ecf5babef0b8357ad72d80c4a27c4` (ls-remote confirmed).
- **Audit branch/commit:** `research/506-s51-listmapv2repair2fixaudit-20261226`, commit recorded after push (ls-remote verified).
