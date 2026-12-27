# Audit: gap-map repair branch `origin/research/506-s51-gapmapupdate589repair-20261226` at `9f9097e3` (#506)

**Question.** Does the repair branch `origin/research/506-s51-gapmapupdate589repair-20261226` at `9f9097e3` ("Add ledger for gapmapupdate589repair packet (#506)") correctly apply repairs R-GM589-1 (restore `75a50ba0` to the pending list) and R-GM589-2 (refresh the pending list against current `origin/optimal-noisy`), without math regression or closure claim, and is it merge-clean against current `origin/optimal-noisy`?

**Result.** PASS. Both repairs are applied correctly. The change is a source-fact bookkeeping repair to `docs/research/list-completeness-map-506.md` (+4/-3 lines in the pending block of the "Update: merge/pending record (2026-12-26, merges 586-593)" section) plus the packet ledger file. No Lean, paper, verifier, or other research-note files are changed. No theorem is claimed proved or closed; milestone 2 is not claimed. The branch is merge-clean against current `origin/optimal-noisy` (`192813b5`, merge 599) and all required verifiers pass on the merged tree.

**Scope checked.** Target commit `9f9097e3` only; diff against its base `84fa07cd` (merge 597) is only `docs/research/list-completeness-map-506.md` and `PACKET-506-s51-gapmapupdate589repair-20261226-ledger.md`. Read: `docs/research/joint-input-linear-goal-506.md` (scope lock), target diff, target-branch and `origin/optimal-noisy` versions of `docs/research/list-completeness-map-506.md`, cited merge/branch commits, and the prior audit `0f196b2a` ("audit: gap-map merges 586-589 record PASS with repairs (#506)"). `HANDOVER.md` was requested by the packet but is not present on the target branch or current `origin/optimal-noisy`.

## Checks

1. **Repairs applied (PASS).**
   - R-GM589-1: `75a50ba0` (`o2dominantnext`, "Add order-2 pair meter narrowing for dominant-run truths (#506)") is restored to the pending list in the 586-593 record, with the note that audit note `921051cd` exists but is not merged. Ancestry check: `75a50ba0` is **not** an ancestor of `origin/optimal-noisy` (verified); `921051cd` is also not an ancestor. Consistent with "pending repair".
   - R-GM589-2: the pending list is refreshed against current head: `0f03741a`, `55795575`, and `5d11b70f` are moved out of "Pending" (verified merged into `origin/optimal-noisy` by merges 590, 592, and 594-595 respectively); `87d92331` and `1fc2e688` are retained as unmerged original branch tips; `1cbf7ebb` is noted resolved by merges 586-587 (verified merged). `gapmapupdate589` is noted subsumed by the merged 586-593 record.
   - The old stale pending lines (`5d11b70f` "Audit in progress"; `gapmapupdate589` "in progress") are removed.

2. **Pending ancestry verified against current head (PASS).** Against `origin/optimal-noisy` at `192813b5`:
   - Not ancestors (correctly pending): `75a50ba0`, `87d92331`, `1fc2e688`, `921051cd`.
   - Ancestors (correctly resolved): `0f03741a`, `55795575`, `5d11b70f`, `1cbf7ebb`, `bc1df503` (merge 598's integrated paper Section 8 part 7 commit).
   - No new unmerged branch tips introduced by merges 594-599; those merges are audits/fixes of `bc1df503` and do not add pending items.

3. **No math regression (PASS).** The target diff touches no Lean files, no paper files, no verifier files, and no other research notes. Only `docs/research/list-completeness-map-506.md` and the packet ledger change. Leaf labels, theorem statements, and the scope lock are untouched.

4. **No closure claim (PASS).** The repaired pending block retains: "This record does not close LC-O1..LC-O4/FC or milestone 2." No leaf label is changed; no theorem is claimed proved or closed; milestone 2 is not claimed.

5. **Scope lock intact (PASS).** No change to `docs/research/joint-input-linear-goal-506.md`; no other noise rates; no change to the goal; the #506 M2 scope (epsilon = 1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre truths of unknown length, n iid uniform-start oriented reads of common length L, length-blind estimator, N_A <= C N* uniformly, worst-case word-RAM O(nL)) is untouched.

6. **Verifiers (PASS).** On the merged tree (trial merge of `9f9097e3` into a branch based on `origin/optimal-noisy`, aborted after testing):
   - `python3 docs/research/verify_506_m2_gap_map.py`: `OK: 1844 gap-map checks passed`.
   - `python3 scripts/check-research-docs.py`: `research documentation integrity checks passed`.
   - `python3 docs/research/verify_506_list_completeness_map.py`: `OK: 1269385 checks passed`.

7. **Merge-clean vs `origin/optimal-noisy` (PASS).** Merge base is `84fa07cd` (merge 597). A trial `git merge --no-commit --no-ff 9f9097e3` into a branch based on current `origin/optimal-noisy` (`192813b5`) completed automatically with no conflicts (only `docs/research/list-completeness-map-506.md` and the packet ledger file changed). The trial merge was aborted to keep the working tree clean; no committed change resulted from the test.

8. **Push verified (PASS).** `git ls-remote origin refs/heads/research/506-s51-gapmapupdate589repair-20261226` returns `9f9097e3d46642174c6b4058290f54d2d049a07c`, matching the audited commit.

## Minor note (time scope, not a defect)

The repaired record's stated head remains "merge 593 (`44be0e00`)" because that section is scoped to the 586-593 record; this is time-scope, not a factual error, and matches the convention of the prior gap-map records. The pending-list content itself is accurate against current head (`192813b5`). No further repair is required for this audit.

## Verdict

PASS. Repairs R-GM589-1 and R-GM589-2 are applied correctly; no math regression; no closure claim; scope lock intact; verifiers green; branch is merge-clean against current `origin/optimal-noisy`; push verified. No further repairs required.

**Evidence.** `git show --name-only 9f9097e3`; `git diff --stat 84fa07cd..9f9097e3`; ancestry checks for `75a50ba0`, `87d92331`, `1fc2e688`, `0f03741a`, `55795575`, `5d11b70f`, `1cbf7ebb`, `921051cd`, `bc1df503` against `origin/optimal-noisy`; trial merge (clean, aborted); `OK: 1844 gap-map checks passed`; `research documentation integrity checks passed`; `OK: 1269385 checks passed`; `git ls-remote origin refs/heads/research/506-s51-gapmapupdate589repair-20261226`.

**Epistemic class.** Source-fact bookkeeping audit (git history + file-content checks + verifier runs). No mathematical claim audited.

## Ledger

**Question.** Independent audit of gap-map repair branch `origin/research/506-s51-gapmapupdate589repair-20261226` at `9f9097e3` (#506 P5): are repairs R-GM589-1/R-GM589-2 applied, is there any math regression or closure claim, are verifiers green, and is the branch merge-clean against current `origin/optimal-noisy`?

**Result.** PASS. Both repairs applied correctly; pending list accurate against current head; no math regression; no closure claim; scope lock intact; verifiers green (1844 gap-map, check-research-docs, 1269385 list-completeness); trial merge clean (aborted); push verified. No further repairs required.

**Epistemic class.** Source-fact bookkeeping audit (git history + file-content checks + verifier runs). No mathematical claim audited.

**Assumptions.** Target commit is the only change under audit; base is merge 597 (`84fa07cd`); current `origin/optimal-noisy` is merge 599 (`192813b5`); `HANDOVER.md` is absent from the repository. Scope lock in `docs/research/joint-input-linear-goal-506.md` is authoritative and unchanged. Repairs R-GM589-1/R-GM589-2 are as defined in audit `0f196b2a`.

**Evidence.** Git log/ancestry checks listed above; trial merge (clean, aborted); `OK: 1844 gap-map checks passed`; `research documentation integrity checks passed`; `OK: 1269385 checks passed`; `git ls-remote` confirms `9f9097e3`.

**Failed approaches.** None (audit only). The trial merge is not a committed change; it was aborted to keep the tree clean.

**Recommended next packet.** Continue #506 milestone-2 fronts (shared (P-sound) self-check / X10' remainder / near-full near-repeat bootstrap) per the list-completeness map; no milestone completion claimed. Optionally a future hygiene packet may refresh the 586-593 record's stated head wording, but this is not required.

**Branch and commit.** Branch `research/506-s51-gapmapupdate589repairaudit-20261226`, commit to be recorded after push.
