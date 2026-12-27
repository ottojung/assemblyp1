# Audit: gap-map update merges 586-589 (`a6e895a6`) (#506)

**Question.** Is the gap-map update on `origin/research/506-s51-gapmapupdate589-20261226` at `a6e895a6` ("research: record merges 586-589 in LC completeness map (#506)") a factual, scope-safe bookkeeping update to `docs/research/list-completeness-map-506.md`, merge-clean against current `origin/optimal-noisy`?

**Result.** PASS with repairs.

**Scope checked.** Target commit `a6e895a6` only; diff against its base `cfaf6662` (merge 589) is only `docs/research/list-completeness-map-506.md` (+20/-4 lines in the "Update: merge/pending record" section). No Lean files, no paper files, no verifier files, no other research notes changed by the target commit. Read: `docs/research/joint-input-linear-goal-506.md` (scope lock), target diff, target-branch and `origin/optimal-noisy` versions of `docs/research/list-completeness-map-506.md`, and the cited merge/branch commits. `HANDOVER.md` was requested by the packet but is not present on the target branch or current `origin/optimal-noisy`.

## Checks

1. **Merges 586-589 factual (PASS).** Verified against `origin/optimal-noisy` git history:
   - 586 `39b2a143` = "Integrate paper Section 8 part 5 three-block-next refs (`1cbf7ebb`)" (matches).
   - 587 `dd541aa7` = "Integrate paper Section 8 part 5 audit PASS (`98be11d5`)" (matches).
   - 588 `5fe0b30d` = "Integrate o2-dominant-next repair (`834e18a6`)" (matches).
   - 589 `cfaf6662` = "Integrate o2-dominant-next repair audit PASS (`a738abce`)" (matches).
   "Current `origin/optimal-noisy` head at time of this record" = 589 (`cfaf6662`) is correct for the target commit's base.

2. **Pending items (PASS with repairs).**
   - `87d92331` (`research/506-s51-row29const-20261226`, "docs: explicit constants for session-44/45/46 rows and K_M (#506)") is not an ancestor of `origin/optimal-noisy` (base or current); related row-constants merge-prep merged in 585 (`882b37a8`) as stated. Packet-reported status PASS with minor repairs; source note status remains `not audited; not Lean-checked`. OK.
   - `1fc2e688` (`research/506-s51-threeblocknext-20261226`, "research: 3-block row-inheritance Full_3 cost and DA obstruction (#506)") is not an ancestor of `origin/optimal-noisy`; related repair/audit merged in 583-584 (`d7f30c6d`, `e3580620`) as stated. Packet-reported status PASS with minor repairs; source note status remains `not independently audited; not Lean-checked`. OK.
   - `0f03741a` (`research/506-s51-gapmapupdate585-20261226`, "research: record merges 581-585 in LC completeness map (#506)") was not merged at the record's stated head (589) but is now merged into current `origin/optimal-noisy` (by merge 591, `b55971c0`). The record is explicitly scoped to head 589, so this is time-scope staleness, not a factual error in the target commit. OK as stated at record time.
   - `55795575` (`research/506-s51-primaryregimenext-20261226`, "Add primary-regime O2/dominant EA single-shadow narrowing (#506)") was not merged at head 589 but is now merged into current `origin/optimal-noisy` (by merge 592, `23bc84a5`). Time-scope staleness only. OK as stated at record time.
   - `5d11b70f` (`research/506-s51-paperrowconstref-20261226`, "paper: add row-constants/K_M hygiene reference in Section 8 (#506)") was not merged at head 589 but is now merged into current `origin/optimal-noisy` (by merge 594, `b6b253a9`). Time-scope staleness only. OK as stated at record time.
   - **Repair R-GM589-1 (omission).** `75a50ba0` (`origin/research/506-s51-o2dominantnext-20261226`, "Add order-2 pair meter narrowing for dominant-run truths (#506)") is not an ancestor of `origin/optimal-noisy` at base 589 or current; audit note `921051cd` ("Audit o2-dominant-next-506 pair-meter note (PASS with repairs) (#506)") exists and is not merged. It was listed as pending in the prior record (merges 577-585) but is dropped from the 586-589 pending list. This is a factual omission and must be restored in a repair.
   - **Repair R-GM589-2 (staleness vs current head).** Relative to current `origin/optimal-noisy` (merge 595, `c8e18872`), the pending entries `0f03741a`, `55795575`, and `5d11b70f` are now merged and should be moved out of "Pending", and `1cbf7ebb` (papersec8part5) is merged (merge 586) and already correctly absent. `75a50ba0` remains pending. A repair should refresh the pending list against current head while keeping the record's stated head accurate.

3. **No new theorem/closure claims (PASS).** The added text is labelled "Factual bookkeeping only (source-fact record; not a new proof, not an audit, not a closure claim). No leaf label is changed." No leaf status/label is changed; no theorem is claimed proved/closed. The closing sentence "These items ... do not by themselves close LC-O1..LC-O4/FC or milestone 2" is retained.

4. **Scope lock intact (PASS).** No change to the M2 scope lock; no other noise rates; no change to the goal. The note continues to cite `joint-input-linear-goal-506.md` and records later repository state only.

5. **Verifiers (PASS).**
   - `python3 docs/research/verify_506_m2_gap_map.py`: `OK: 1844 gap-map checks passed`.
   - `python3 scripts/check-research-docs.py`: `research documentation integrity checks passed` (on the clean tree; the target file itself has no conflict markers).
   - `python3 docs/research/verify_506_list_completeness_map.py` on the target's `list-completeness-map-506.md` content: `OK: 1269382 checks passed` (same count as current `origin/optimal-noisy`).

6. **Merge-clean vs `origin/optimal-noisy` (FAIL as-is; repairable).** Merge base is `cfaf6662` (merge 589). The target branch is 6 merges behind current `origin/optimal-noisy` (`c8e18872`, merge 595). A trial `git merge --no-commit --no-ff` of the target branch into a branch based on current `origin/optimal-noisy` produces a content conflict in `docs/research/list-completeness-map-506.md` (header "merges 577-585" vs "merges 577-589" and the pending-list block), because current `origin/optimal-noisy` already changed that section (merges 590-595, including the prior gap-map 585 audit integration). The underlying content changes (merges 586-589 record) are non-overlapping with merges 590-595, which do not touch the merge/pending record beyond what is already there; only the pending-list block conflicts. Resolving the conflict by keeping the 586-589 merged-record block, restoring `75a50ba0` (R-GM589-1), and refreshing pending entries against current head (R-GM589-2) yields a clean merge.

## Verdict

PASS with repairs. The update is a factual merge/pending bookkeeping record for merges 586-589 with no theorem/closure/scope changes. Two repairs are required before integration: restore the dropped pending item `75a50ba0` (R-GM589-1), and refresh the pending list against current `origin/optimal-noisy` head (R-GM589-2). The branch is not merge-clean as-is (content conflict in the pending block) but is repairable without changing any mathematical content.

**Evidence.** `git show --name-only a6e895a6`; `git diff --stat cfaf6662...a6e895a6`; `git log --oneline` for 586-589; ancestry checks for `75a50ba0`, `0f03741a`, `55795575`, `5d11b70f`, `1cbf7ebb`, `87d92331`, `1fc2e688` against `cfaf6662` and `c8e18872`; trial merge conflict reproduction; `python3 docs/research/verify_506_m2_gap_map.py`; `python3 scripts/check-research-docs.py`; `python3 docs/research/verify_506_list_completeness_map.py` on target map content.

**Epistemic class.** Source-fact bookkeeping audit (git history + file-content checks + verifier runs). No mathematical claim audited.

## Ledger

**Question.** Independent audit of gap-map update branch `origin/research/506-s51-gapmapupdate589-20261226` at `a6e895a6` (#506 P5): are the recorded merges 586-589 and pending items factual, is scope lock intact, are verifiers green, and is the update merge-clean against current `origin/optimal-noisy`?

**Result.** PASS with repairs. Merges 586-589 verified verbatim. Pending list has one factual omission (`75a50ba0`) and staleness relative to current head (595). No theorem/closure/scope changes. Verifiers green. Not merge-clean as-is (content conflict in pending block) but repairable.

**Epistemic class.** Source-fact bookkeeping audit (git history + file-content checks + verifier runs). No mathematical claim audited.

**Assumptions.** Target commit is the only change under audit; base is merge 589 (`cfaf6662`); current `origin/optimal-noisy` is merge 595 (`c8e18872`); `HANDOVER.md` is absent from the repository. Scope lock in `docs/research/joint-input-linear-goal-506.md` is authoritative and unchanged.

**Evidence.** Git log/ancestry checks listed above; trial merge conflict; `OK: 1844 gap-map checks passed`; `research documentation integrity checks passed`; `OK: 1269382 checks passed` (list-completeness map verifier).

**Failed approaches.** None (audit only). The trial merge is not a committed change; it was aborted to keep the tree clean.

**Recommended next packet.** A small repair packet on `origin/optimal-noisy` that (a) restores `75a50ba0` to the pending list, (b) moves `0f03741a`, `55795575`, `5d11b70f` out of pending (now merged) while retaining `87d92331` and `1fc2e688`, and (c) records merges 590-595 in the same bookkeeping section. Then re-run `verify_506_m2_gap_map.py` and `check-research-docs.py`.

**Branch and commit.** Branch `research/506-s51-gapmapupdate589audit-20261226`, commit to be recorded after push.
