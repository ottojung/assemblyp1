# Audit: gap-map update merges 600-605 (`42aab3c9`) (#506)

**Question.** Is the gap-map update on `origin/research/506-s51-gapmapupdate606-20261226` at `42aab3c9` ("docs: update list-completeness map for merges 600-605 (#506)") a factual, scope-safe bookkeeping update to `docs/research/list-completeness-map-506.md`, merge-clean against current `origin/optimal-noisy`?

**Result.** PASS with repairs (one factual pending-item line).

**Scope checked.** Target commits `42aab3c9` (map update) and `51f010ef` (packet ledger) only. Diff against base `70272eb1` (merge 605) touches only `docs/research/list-completeness-map-506.md` (+26 lines, "Update: merge/pending record (2026-12-26, merges 600-605)") plus the packet ledger file. No Lean files, paper files, verifier files, or other research notes changed by the target. Read: `docs/research/joint-input-linear-goal-506.md` (scope lock), target diff, target-branch and `origin/optimal-noisy` versions of `docs/research/list-completeness-map-506.md`, and the cited merge/branch commits. `HANDOVER.md` was requested by the packet but is not present on the target branch or current `origin/optimal-noisy`.

## Checks

1. **Merges 600-605 factual (PASS).** Verified against `origin/optimal-noisy` git history:
   - 600 `107e6e73` = "Integrate band-end-anchor next (`100d3aea`)" (matches).
   - 601 `bf465a4f` = "Integrate band-end-anchor next audit PASS (`c77b119b`)" (matches).
   - 602 `85eb0be5` = "Integrate gap-map 589 repair (`9f9097e3`)" (matches).
   - 603 `3527d346` = "Integrate gap-map 589 repair audit PASS (`0dd36260`)" (matches).
   - 604 `5cb8a6f4` = "Integrate paper Section 8 part 6 merge-prep (`c82eb2f8`)" (matches).
   - 605 `70272eb1` = "Integrate paper Section 8 part 6 merge-prep audit PASS (`59a7eeab`)" (matches).
   "Current `origin/optimal-noisy` head at time of this record" = 605 (`70272eb1`) is correct.

2. **Pending items (PASS with one repair).**
   - `75a50ba0` (`o2dominantnext`): original tip unmerged; audit note `921051cd` exists and is not merged into `origin/optimal-noisy`. True. Its repair/audit is merged (588-589). Recorded as pending. OK.
   - `87d92331` (`row29const`): original tip unmerged; related repaired/integrated row-constants work merged in 585 (`882b37a8`) and 594-595 (`b6b253a9`, `c8e18872`). True. OK.
   - `1fc2e688` (`threeblocknext`): original tip unmerged; related repair/audit merged in 583-584 (`d7f30c6d`, `e3580620`). True. OK.
   - `gapmapupdate593` audit: **repair needed.** The target records it as "packet `532ea78e` merged in 596; audit reported in progress (not merged into `origin/optimal-noisy`)". In fact the corresponding audit (`93231359`, "audit: gap-map 590-593 update audit PASS") was merged in 597 (`84fa07cd`), and the later audit branch `origin/research/506-s51-gapmapupdate593audit-20261226` (`b8f69df3`) is an ancestor of `origin/optimal-noisy`. The pending line is stale at the record's own stated head (merge 605) and should be removed/adjusted. No other pending item is affected.
   - Final resolution lines ("`o2dominantnext`/`1cbf7ebb` ... resolved by merges 586-589", "`gapmapupdate589` ... resolved by merges 602-603", "`5d11b70f`/`paperrowconstref` ... resolved by merges 594-595") are accurate.

3. **No new theorem/closure claims (PASS).** The added text is labelled "Factual bookkeeping only (source-fact record; not a new proof, not an audit, not a closure claim). No leaf label is changed." No leaf status/label is changed; no theorem is claimed proved/closed; milestone 2 is not claimed.

4. **Scope lock intact (PASS).** No change to the M2 scope lock; no other noise rates; no change to the goal. The note continues to cite `joint-input-linear-goal-506.md` and states that the record does not close LC-O1..LC-O4/FC or milestone 2.

5. **Verifiers (PASS).**
   - `python3 docs/research/verify_506_m2_gap_map.py`: `OK: 1844 gap-map checks passed` (base and target content).
   - `python3 scripts/check-research-docs.py`: `research documentation integrity checks passed` (base and target content).
   - `python3 docs/research/verify_506_list_completeness_map.py` on target map content: `OK: 1269392 checks passed` (matches the target ledger's stated count; base content gives 1269385).

6. **Merge-clean vs `origin/optimal-noisy` (PASS).** The target branch is a fast-forward on top of `70272eb1` (merge 605): its two commits sit directly on the current head, touching only `docs/research/list-completeness-map-506.md` and the packet ledger. No overlap with other files; `git apply --check` of the target diff against the current file succeeds.

## Verdict

PASS with repairs. The update is a factual merge/pending bookkeeping record for merges 600-605 with no theorem/closure/scope changes, and the two required verifiers pass. One repair is required: the `gapmapupdate593` audit pending line is stale (that audit is already merged in 597, `84fa07cd`), so it should be removed or rewritten as resolved. This is a bookkeeping correction, not a mathematical issue.

**Evidence.** `git show --name-only 42aab3c9 51f010ef`; `git diff 70272eb1 42aab3c9 -- docs/research/list-completeness-map-506.md`; `git log --oneline --merges origin/optimal-noisy` (600-605); merge-base/ancestry checks for `75a50ba0`, `921051cd`, `87d92331`, `1fc2e688`, `532ea78e`, `93231359`, `b8f69df3`; `git apply --check` of the target diff; `python3 docs/research/verify_506_m2_gap_map.py`; `python3 scripts/check-research-docs.py`; `python3 docs/research/verify_506_list_completeness_map.py` on target map content.

**Epistemic class.** Source-fact bookkeeping audit (git history + file-content checks + verifier runs). No mathematical claim audited.

## Ledger

- **Question.** Is the gap-map update for merges 600-605 a factual, scope-safe bookkeeping update to `list-completeness-map-506.md`, merge-clean against current `origin/optimal-noisy`?
- **Result.** PASS with repairs. All six merge SHAs match; pending items are factual except the `gapmapupdate593` audit line, which is already merged (597) and must be corrected; no new theorem/closure/scope claims; verifiers pass (1844 gap-map checks, research-docs pass, 1269392 list-completeness checks on target content); target diff applies cleanly (fast-forward).
- **Epistemic class.** Source-fact bookkeeping audit (git history + file-content checks + verifier runs). No mathematical claim audited.
- **Assumptions.** Audit scoped to target commits `42aab3c9` and `51f010ef` against base `70272eb1` (merge 605) and current `origin/optimal-noisy` at `70272eb1`; `HANDOVER.md` absent and not required for the audit outcome; pending-item checks rely on branch/ancestry state; the repair is a documentation correction only.
- **Evidence.** Git history and merge-base/ancestry checks; target diff and `git apply --check`; `verify_506_m2_gap_map.py` (1844 checks); `scripts/check-research-docs.py` (pass); `verify_506_list_completeness_map.py` on target content (1269392 checks).
- **Failed approaches.** None (audit packet).
- **Recommended next packet.** Apply the pending-item repair to the gap-map record (remove/adjust the `gapmapupdate593` audit line), or continue the gap-map audit chain for any later gap-map update; no change to the #506 scope lock.
- **Branch and commit.** `research/506-s51-gapmapupdate606audit-20261226` (commit adding this note).