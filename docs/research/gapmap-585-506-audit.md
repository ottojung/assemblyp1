# Audit: gap-map update merges 581-585 (`0f03741a`) (#506)

**Question.** Is the gap-map update on `origin/research/506-s51-gapmapupdate585-20261226` at `0f03741a` ("research: record merges 581-585 in LC completeness map (#506)") a factual, scope-safe bookkeeping update to `docs/research/list-completeness-map-506.md`, merge-clean against current `origin/optimal-noisy`?

**Result.** PASS (minor note).

**Scope checked.** Target commit `0f03741a` only; diff against its base `a80b2dad` (merge 585) is only `docs/research/list-completeness-map-506.md` (+18/-5 lines in the "Update: merge/pending record" section). No Lean files, no paper files, no verifier files, no other research notes changed by the target commit. Read: `docs/research/joint-input-linear-goal-506.md` (scope lock), target diff, target-branch and `origin/optimal-noisy` versions of `docs/research/list-completeness-map-506.md`, and the cited merge/branch commits. `HANDOVER.md` was requested by the packet but is not present on the target branch or current `origin/optimal-noisy`.

## Checks

1. **Merges 581-585 factual (PASS).** Verified against `origin/optimal-noisy` git history:
   - 581 `3f84ee47` = "Integrate gap-map update for merges 577-580 (`0262a5ff`)" (matches).
   - 582 `c5b8f14a` = "Integrate gap-map 577-580 update audit PASS (`ce38aaa2`)" (matches).
   - 583 `88e7fa3e` = "Integrate three-block-next repair (`d7f30c6d`)" (matches).
   - 584 `c134a5a5` = "Integrate three-block-next repair audit PASS (`e3580620`)" (matches).
   - 585 `a80b2dad` = "Integrate row-constants repair merge-prep (`882b37a8`)" (matches).
   "Current `origin/optimal-noisy` head at time of this record" = 585 (`a80b2dad`) is correct for the target commit's base.

2. **Pending items factual at record time (PASS, minor note).** `87d92331` (`research/506-s51-row29const-20261226`, "docs: explicit constants for session-44/45/46 rows and K_M (#506)", source note `row-constants-506.md` status `not audited; not Lean-checked`) is not an ancestor of `origin/optimal-noisy`; related row-constants merge-prep is merged in 585 (`882b37a8`) as stated. `1fc2e688` (`research/506-s51-threeblocknext-20261226`, "research: 3-block row-inheritance Full_3 cost and DA obstruction (#506)", source note `three-block-next-506.md` status `not independently audited; not Lean-checked`) is not an ancestor of `origin/optimal-noisy`; related repair/audit merged in 583-584 (`d7f30c6d`, `e3580620`) as stated. `75a50ba0` (`origin/research/506-s51-o2dominantnext-20261226`, "Add order-2 pair meter narrowing for dominant-run truths (#506)") is not merged; audit note `921051cd` ("Audit o2-dominant-next-506 pair-meter note (PASS with repairs) (#506)") exists and is not merged. `1cbf7ebb` (`origin/research/506-s51-papersec8part5-20261226`, "research: reference three-block-next O3 narrowing in Section 8 (#506)") was not merged at the record's stated head (585) but is now merged into current `origin/optimal-noisy` by merge 586 (`39b2a143`). The record is explicitly scoped to head 585, so this is a time-scope staleness, not a factual error in the target commit.

3. **No new theorem/closure claims (PASS).** The added text is labelled "Factual bookkeeping only (source-fact record; not a new proof, not an audit, not a closure claim). No leaf label is changed." No leaf status/label is changed; no theorem is claimed proved/closed.

4. **Scope lock intact (PASS).** No change to the M2 scope lock; no other noise rates; no change to the goal. The note continues to cite `joint-input-linear-goal-506.md` and states "This section records later repository state..." only.

5. **Verifiers (PASS).**
   - `python3 docs/research/verify_506_m2_gap_map.py`: `OK: 1844 gap-map checks passed`.
   - `python3 scripts/check-research-docs.py`: `research documentation integrity checks passed`.
   - Additional (target-content sanity): `python3 docs/research/verify_506_list_completeness_map.py` on the target's `list-completeness-map-506.md` content: `OK: 1269382 checks passed` (same count as current `origin/optimal-noisy`).

6. **Merge-clean vs `origin/optimal-noisy` (PASS with note).** Merge base is `a80b2dad` (merge 585). The target branch is not an ancestor of current `origin/optimal-noisy` (`dd541aa7`, merge 587), so it is not fast-forward merge-clean; it is 2 merges behind current head. However, the target commit touches only `docs/research/list-completeness-map-506.md`, while merges 586-587 touch paper/row-constants/papersec8part5 files and do not touch `list-completeness-map-506.md`; the content change is therefore non-overlapping.

## Verdict

PASS. The update is a factual merge/pending bookkeeping record for merges 581-585 with no theorem/closure/scope changes. Minor note: pending item `1cbf7ebb` (papersec8part5) was later merged by 586, so the pending list is stale relative to current `origin/optimal-noisy` but was correct at the record's stated head (585); the branch is also 2 commits behind current optimal-noisy (content non-overlapping).

**Evidence.** `git show --name-only 0f03741a`; `git diff --name-only origin/optimal-noisy..origin/research/506-s51-gapmapupdate585-20261226`; `git log --oneline --max-count=20 origin/optimal-noisy`; merge-base/ancestry checks; `git show 87d92331:docs/research/row-constants-506.md` / `git show 1fc2e688:docs/research/three-block-next-506.md` status lines; `python3 docs/research/verify_506_m2_gap_map.py`; `python3 scripts/check-research-docs.py`; `python3 docs/research/verify_506_list_completeness_map.py` on target map content.

**Epistemic class.** Source-fact bookkeeping audit (git history + file-content checks + verifier runs). No mathematical claim audited.
