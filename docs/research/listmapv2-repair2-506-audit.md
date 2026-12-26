# Independent audit: listmapv2-repair2-506-review.md (#506, exactly `epsilon = 1/20`)

**Date:** 2026-12-26
**Audit target:** `origin/research/506-s51-listmapv2repair2-20261225` at `cf44695c8214ebdee6ed9ea6a18aaac9ceac37b9` ("audit: list-completeness-map-v2 repair verification 2 (#506)"), which adds `docs/research/listmapv2-repair2-506-review.md`. Audited from scratch; this agent is not the author of the target.
**Audit base / working tree:** `origin/optimal-noisy` at `472819d83e90fb68518ce56d2e41c2f9c993ee10` (current) in a clean worktree; the target note's cited base is `1fe7df289af01c2c2b0d46d46eebb945dc9a5028`.
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2 only; exactly `epsilon = 1/20`; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; `n` iid uniform-start oriented reads of common length `L`; estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L`, `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output). No milestone-2 closure claim.

## 0. Verdict

**PASS with repairs (minor documentation/traceability repairs to the target note).** The target note's substantive verification is correct: the cited verifier commands pass with the reported outputs; the R-V2-1..R-V2-10 repair claims match the actual `docs/research/list-completeness-map-v2-506.md` on `origin/optimal-noisy` (unchanged from `1fe7df28` to current `472819d8` for the cited files); the R-V2-2 G3/G4/G14 handling is correct; the fast family of 46 (FMARK merged/counted at `9b85b6e`) and the reduced family of 39 are correctly documented; and the note makes no milestone-2 completion/closure claim. Two minor target-note defects require repair: a stale review citation (the cited filename no longer contains R-V2-1..R-V2-10 at the note's base) and a placeholder ledger commit field.

## 1. Commit / file-reference checks

| Claim in target note | Check | Result |
|---|---|---|
| Target commit is `cf44695c` on `origin/research/506-s51-listmapv2repair2-20261225` | `git log --oneline -1 cf44695c` = `cf44695c audit: list-completeness-map-v2 repair verification 2 (#506)`; `git ls-remote origin refs/heads/research/506-s51-listmapv2repair2-20261225` shows `cf44695c8214ebdee6ed9ea6a18aaac9ceac37b9`. | PASS |
| Commit adds `docs/research/listmapv2-repair2-506-review.md` | `git show --name-only cf44695c` lists only that file. | PASS |
| Repair pass merged into `origin/optimal-noisy` at `8222bdab` | `git log --oneline -1 8222bdab` = `8222bdab research: apply v2 list-completeness map audit repairs (#506)`; it is an ancestor of `origin/optimal-noisy`. | PASS |
| Current map-v2 note on `origin/optimal-noisy` at `1fe7df28` (HEAD of packet base) | `1fe7df28` = `Integrate contest residuals audit PASS`; merge-base of `cf44695c` and `origin/optimal-noisy` is `1fe7df289af01c2c2b0d46d46eebb945dc9a5028`. | PASS |
| `FMARK` merged at `9b85b6e` | `git log --oneline -1 9b85b6e` is the FMARK merge (`09b826f`). | PASS |
| Cited map-v2 note/verifiers unchanged since 1fe7df28 on current optimal-noisy | `git diff --name-only 1fe7df28..origin/optimal-noisy -- docs/research/list-completeness-map-v2-506.md docs/research/verify_506_list_completeness_map_v2.py docs/research/verify_506_list_completeness_map_v2_audit.py docs/research/verify_506_list_completeness_map_audit.py docs/research/verify_506_m2_gap_map.py docs/research/list-completeness-map-v2-506-review.md docs/research/list-completeness-map-v2-506-repair-audit.md` => no output. | PASS (confirms audit conclusions apply to current optimal-noisy for these files) |

## 2. Verifier commands rerun

All commands run foreground in `/mnt/slow-drive/workspace/assemblyp1-session51-20261223/listmapv2repair2audit` on branch `research/506-s51-listmapv2repair2audit-20261226` (based on `origin/optimal-noisy` at `472819d8`; cited files identical to `1fe7df28`).

| Command (from target note) | Observed result | Matches note? |
|---|---|---|
| `python3 -I scripts/check-research-docs.py` | `research documentation integrity checks passed` (exit 0) | YES |
| `python3 -I docs/research/verify_506_list_completeness_map_v2.py` | `OK: 644471 checks passed (9 blocks: F K W D C H L T G)`; includes `[G] ... patched gap map: OK: 1909 gap-map checks passed; map audit: OK: 814264 checks passed` (exit 0) | YES |
| `python3 -I docs/research/verify_506_list_completeness_map_v2.py --mutate` | `MUTATION: 9/9 blocks caught` (exit 1, expected) | YES |
| `python3 -I docs/research/verify_506_list_completeness_map_v2_audit.py --repo "$(pwd)/docs/research"` | `OK: 702195 checks passed` (exit 0) | YES |
| `python3 -I docs/research/verify_506_list_completeness_map_v2_audit.py --repo "$(pwd)/docs/research" --mutate` | `MUTATION: 10/10 blocks caught` (exit 1, expected) | YES |
| `python3 -I docs/research/verify_506_list_completeness_map_audit.py --repo "$(pwd)/docs/research"` | `OK: 814264 checks passed` (exit 0) | YES |
| `python3 -I docs/research/verify_506_list_completeness_map_audit.py --repo "$(pwd)/docs/research" --mutate` | `mutations caught: ABCDEFGHIJKLPQ (14/14)` then `FAIL: --mutate run (expected)` (exit 1, expected) | YES |
| `python3 -I docs/research/verify_506_m2_gap_map.py` | `OK: 1844 gap-map checks passed` (exit 0) | YES |

## 3. Substantive repair-claim spot checks (R-V2-1..R-V2-10)

Checked against `docs/research/list-completeness-map-v2-506.md` on current `origin/optimal-noisy` (identical to `1fe7df28`).

| Repair | Target-note claim | Spot check | Result |
|---|---|---|---|
| R-V2-1 | Reduced family / not-minimal / NPOW0 caveat / summary / §5 bullet | "reduced family of 39" appears in title/summary/status; "not minimal" / BRA_Q ⊆ H_NP0 caveat present; NPOW0 caveat present. | PASS |
| R-V2-2 | G3/G4 dropped; G14 old + Update; both checkers pass | No `gapmap-old/new G3` or `G4` blocks in map-v2 note; "G3 and G4 are dropped" present; G14 update ("head-to-head route") present; v2 verifier [G] ran both checkers on patched copy (1909 / 814264). | PASS |
| R-V2-3 | `U(b)=U(b)(n,delta)`; `4^L (|S| + 1) > n`; B=L threshold; quantifier order | `U(b)(n, delta)` and `4^L (|S| + 1) > n` present. | PASS |
| R-V2-4 | FMARK merged/counted at 9b85b6e; row 46 M; 46 merged; no pending | `9b85b6e` present; row 46 FMARK present; status says "merged and counted at `9b85b6e`". | PASS |
| R-V2-5 | row 29 in judgement list; `K_M > 2^4123` / `K_M <= 2^4123` caveat | row 29 referenced; `2^4123` present. | PASS |
| R-V2-6 | No existing leaf label changed; five new entries (E44–E48) proposed | Status/summary in map-v2 note states "No existing leaf label is changed; five new entries (E44–E48) are proposed". | PASS |
| R-V2-7 | RET-A(ii) bound `<= 8.7 sqrt(L ln L)`; no `5.6 sqrt(L ln L)` | `8.7 sqrt(L ln L)` present; `5.6 sqrt(L ln L)` absent. | PASS |
| R-V2-8 | SPREAD proved incl. H_ACAG^bal / a^k count | "SPREAD" and "proved" present; H_ACAG^bal text present; v2 audit verifier [G] passes. | PASS |
| R-V2-9 | HIGH-P `dmin = 149` | `dmin <= 149` / `dmin = 149` present; audit verifier [H] passes. | PASS |
| R-V2-10 | TR cites x10-decoder §6.3; step-1 cites map §2.1 conversions/TC/R-TC-3/R-TC-8; verifiers strengthened | Target note's claims are consistent with verifier [G]/[D]/[F]/[T]/[H]/[L] passing; no counterevidence found. | PASS |

## 4. Scope / claim-boundary check

- Target note states "No milestone-2 completion claim is made" and records Theorem M2-C as conditional on `U(a) ∪ U(b)(n,delta)` with `U(a)` proved nonempty. PASS.
- No other noise rates, no general lower bound, no known-length-only/heterogeneous-length claim, no Lean claim. PASS.
- The note does not claim the audit/repair is merged into main; it describes the audited repair as "merged into `origin/optimal-noisy` at `8222bdab`" (a factual statement about the earlier repair commit). PASS.

## 5. Merge-cleanliness

- Target branch: `origin/research/506-s51-listmapv2repair2-20261225` at `cf44695c8214ebdee6ed9ea6a18aaac9ceac37b9`.
- Merge-base with `origin/optimal-noisy`: `1fe7df289af01c2c2b0d46d46eebb945dc9a5028`.
- Current `origin/optimal-noisy`: `472819d83e90fb68518ce56d2e41c2f9c993ee10`.
- Ahead/behind (target vs current optimal-noisy): **1 ahead / 14 behind**. **Not merge-clean.**
- No merge performed. Because the cited map-v2 note and verifiers are identical between `1fe7df28` and `472819d8`, the file-level audit conclusions remain applicable to current `origin/optimal-noisy`; the branch itself still needs rebase/merge work before integration.

## 6. Findings / required repairs

1. **R-AUD-1 (minor, target-note traceability).** The target note cites `list-completeness-map-v2-506-review.md` as "the review" requiring R-V2-1..R-V2-10 (header "Each row states the repair as required by ..." and §0 text). At the target note's own base (`1fe7df28`) and on current `origin/optimal-noisy`, that filename contains the later R-MV2-1 audit (`PASS with repair R-MV2-1 (applied)`, dated 2026-12-25), not the original R-V2-1..R-V2-10 review. The original R-V2-1..R-V2-10 review content is preserved in git history at `b0dd9a2b:docs/research/list-completeness-map-v2-506-review.md` and is summarized by `docs/research/list-completeness-map-v2-506-repair-audit.md`. **Repair:** either cite the historical blob/commit path for the original R-V2 review, or cite `list-completeness-map-v2-506-repair-audit.md` / restate the R-V2 requirements explicitly so the evidence trail resolves on current optimal-noisy.
2. **R-AUD-2 (minor, target-note ledger).** The target note ledger ends with "Commit and push recorded after this note is committed" and does not record the actual commit hash. **Repair:** replace with the actual branch/commit (`research/506-s51-listmapv2repair2-20261225`, `cf44695c8214ebdee6ed9ea6a18aaac9ceac37b9`) and push/ls-remote evidence.

No substantive mathematical or verifier claim in the target note was found false. No repair to the map-v2 note or verifiers is required by this audit.

## 7. Ledger

- **Question:** Independently audit the list-completeness-map-v2 repair verification note on `origin/research/506-s51-listmapv2repair2-20261225` at `cf44695c` (#506, HANDOVER priority 1 / open part 1 audit-first): do its claims match the cited files/commits, do cited verifiers pass, does it avoid merge/closure claims, and is the branch merge-clean?
- **Result:** PASS with minor repairs R-AUD-1/R-AUD-2 to the target note (stale review citation; placeholder ledger commit). Substantive verification claims are correct; all cited verifiers reran with matching outputs; R-V2-1..R-V2-10 spot checks match the map-v2 note; no milestone-2 closure claim.
- **Epistemic class:** [verified by checker] for rerun verifier outputs and commit/file identity; [audited] for content-claim spot checks and scope/merge-cleanliness assessment.
- **Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); target note and cited files as named above; current optimal-noisy is `472819d8` at audit time.
- **Evidence:** §1 commit/file table; §2 rerun command table; §3 repair spot checks; §5 merge-cleanliness (1 ahead / 14 behind, merge-base `1fe7df28`); `git diff` showing cited files unchanged since `1fe7df28`.
- **Failed approaches:** none. An initial `grep` invocation hit a broken local `~/.local/bin/grep` (floating point exception); checks were completed with `python3`/`git`/`sed` instead (no effect on conclusions).
- **Recommended next packet:** apply R-AUD-1/R-AUD-2 on the target note (or supersede it) so the review citation resolves on current optimal-noisy and the ledger records the actual commit; then merge/rebase the target branch onto current `origin/optimal-noisy` (14 commits behind) before integration. No map-v2 content repair needed.
- **Target branch/commit:** `origin/research/506-s51-listmapv2repair2-20261225` at `cf44695c8214ebdee6ed9ea6a18aaac9ceac37b9`.
- **Audit branch/commit:** `research/506-s51-listmapv2repair2audit-20261226`, commit recorded below after commit/push.
