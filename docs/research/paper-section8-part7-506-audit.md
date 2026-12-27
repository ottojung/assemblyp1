# Audit: paper Section 8 part 7 gap-map merge/pending + row-constants hygiene reference (#506, M4)

Status: independent audit note. 2026-12-27, audited against `origin/research/506-s51-papersec8part7-20261226` at `bc1df5031350ccfbcd4824708783c135c1a9a735` (single commit `research: reference merged gap-map updates and row-constants hygiene in Section 8 (#506)` over `c8e188724c47458b78337624165696b9b15b2ce4`). Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). This audit does not change the goal, does not consider other noise rates, and does not claim general lower bounds or milestone completion.

## Audited artifact

- `paper/sections/08-algorithmic-complexity.tex` (Section 8, "Merged M2 support notes" block; appended paragraph on the list-completeness map's merge/pending record)
- `paper/sections/b-epistemic-ledger.tex` (ledger row `gap-map-merge-pending-bookkeeping`)
- `scripts/verify_506_paper_section8_part7.py`

Cited merged artifacts checked for factual/merged status:

- `docs/research/list-completeness-map-506.md` (present on `origin/optimal-noisy`; contains `## Update: merge/pending record (2026-12-26, merges 577-585)`)
- `docs/research/row-constants-506.md` (present on `origin/optimal-noisy`, merged note)
- `docs/research/verify_506_row_constants.py` (present on `origin/optimal-noisy`)

## Verdict

**PASS.**

The paper/ledger reference is factual and points to merged artifacts. It makes no new theorem or closure claim, keeps the scope lock intact, and the target branch is merge-clean against current `origin/optimal-noisy`. The finite verifier and research-doc integrity checks pass on the merged state.

## Checks performed

| Check | Result |
|---|---|
| Target branch / commit | `origin/research/506-s51-papersec8part7-20261226` at `bc1df503` (single commit over `c8e18872`). Commit message states documentation-only follow-up, no new theorem claim, no closure claim, scope lock intact. |
| Merged/factual reference (map) | `docs/research/list-completeness-map-506.md` exists on `origin/optimal-noisy` and contains the exact heading `## Update: merge/pending record (2026-12-26, merges 577-585)`, which records merged gap-map updates (merges 577--580 and 581--585) and pending branches on `origin/optimal-noisy`. Paper/ledger text ("merges 577--580 and 581--585") matches. |
| Merged/factual reference (row-constants) | `docs/research/row-constants-506.md` and `docs/research/verify_506_row_constants.py` exist on `origin/optimal-noisy`. Paper/ledger paths match actual locations. |
| Merge-clean vs `origin/optimal-noisy` | `git merge-tree` (base `c8e18872`, ours `origin/optimal-noisy` `84fa07cd`, theirs `bc1df503`) reported a clean automatic merge with no conflicts; resulting files `paper/sections/08-algorithmic-complexity.tex` (`748630c7`), `paper/sections/b-epistemic-ledger.tex` (`3dad9bed`), and new `scripts/verify_506_paper_section8_part7.py` (`7ddae3c1`). An actual `git merge --no-edit` in a temporary worktree of `origin/optimal-noisy` also reported `Automatic merge went well`. Files added on `origin/optimal-noisy` after the branch point (gap-map 586--593 audit, list-completeness map) are retained by the merge. |
| Scope lock (`epsilon=1/20`) | Intact. The cited map note and row-constants note are explicitly scoped to exactly `epsilon = 1/20`. The new Section 8 paragraph is inside the existing noisy M2 support-notes block and introduces no other noise rate, no fixed-L extension, no known-length-only algorithm, no heterogeneous read lengths, no practical/benchmark claim, no exact-leading-constant claim, and no general lower bound. |
| No new theorem/closure claim | Intact. Section 8 says "factual bookkeeping only", "states no new proof, changes no leaf label, and makes no milestone-2 closure claim", "documentation-only (proof-hygiene) reference, not a theorem claim". Ledger says `\LedgerStatus{gap-map-merge-pending-bookkeeping}{partial}`, "factual bookkeeping only", "not a new proof, not an audit, changes no leaf label, makes no milestone-2 closure claim and no lower-bound claim". No theorem/leaf label changed. |
| Cross-reference validity | `Section~\ref{subsec:noisy-m2-support-notes}` resolves: the label is defined in `paper/sections/08-algorithmic-complexity.tex` at the subsection "Merged M2 support notes and Lean support modules", and the appended paragraph lies within that subsection. |
| New verifier (merged state) | `python3 scripts/verify_506_paper_section8_part7.py` on merged worktree -> `paper Section 8 part 7 gap-map merge/pending + row-constants hygiene reference verification: OK`. |
| Section 8 regression verifiers (merged state) | `verify_506_paper_section8.py` OK; `verify_506_paper_section8_part2.py` OK; `verify_506_paper_section8_part3.py` OK; `verify_506_paper_section8_part4.py` OK; `verify_506_paper_section8_part5.py` OK; `verify_506_paper_section8_row_constants.py` OK. |
| Cited note verifier (merged state) | `python3 -I docs/research/verify_506_row_constants.py` -> `OK: 768168 checks passed` (A separated, B bounded-ambiguity, C markers, D K_M/Lemma-M, E sanity). |
| Research-doc integrity (merged state) | `python3 scripts/check-research-docs.py` on merged worktree -> `research documentation integrity checks passed`. |

## Scope-lock confirmation

- Exactly `epsilon = 1/20` only: yes (inherited; reference adds no other rate).
- Primitive circular singleton own-length L-spectrum fibre truths, unknown `h>=L>=2`: unchanged.
- Branching allowed; `n` iid uniform-start oriented reads of common length `L`: unchanged.
- Estimator gets neither `h` nor `B`: unchanged.
- Target `N_A <= C N^*(B,L,delta)` uniformly in `B>=L`, `0<delta<=1/8`, sufficiently large sample sizes: unchanged.
- Worst-case word-RAM `O(nL)`: unchanged.
- No other noise rates / fixed-L extension / known-length-only / heterogeneous lengths / practical-benchmark / exact-leading-constant / general-lower-bound / completion claim: yes.
- No closure / no milestone completion claim: explicit.

## Observations (not required repairs)

- The packet spec named commit `992e3df0` ("reference primary-regime O2/dominant EA narrowing"), but that commit contains the Section 8 part 6 (`verify_506_paper_section8_part6.py`) content and is an ancestor of the branch tip. The Section 8 part 7 verifier (`verify_506_paper_section8_part7.py`) and the audited diff exist only at the branch tip `bc1df503`. This audit therefore targets `bc1df503`, which is the commit whose diff matches the named target files.
- `scripts/verify_506_paper_section8_part7.py` has no trailing newline (git reports `\ No newline at end of file`). Cosmetic; does not affect execution. Optional cleanup.
- The branch is based on `c8e18872` (older than current `origin/optimal-noisy` head `84fa07cd`), so the raw diff against `origin/optimal-noisy` shows file deletions that are actually additions made after the branch point; the merge is clean and preserves them.

## Evidence

Commands run on a temporary detached worktree of `origin/optimal-noisy` merged with `origin/research/506-s51-papersec8part7-20261226` (cleaned up after):

- `python3 scripts/verify_506_paper_section8_part7.py` -> OK.
- `python3 scripts/verify_506_paper_section8.py` -> OK.
- `python3 scripts/verify_506_paper_section8_part2.py` -> OK.
- `python3 scripts/verify_506_paper_section8_part3.py` -> OK.
- `python3 scripts/verify_506_paper_section8_part4.py` -> OK.
- `python3 scripts/verify_506_paper_section8_part5.py` -> OK.
- `python3 scripts/verify_506_paper_section8_row_constants.py` -> OK.
- `python3 -I docs/research/verify_506_row_constants.py` -> OK (768168 checks).
- `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`.
- `git merge-tree` and an actual `git merge --no-edit` both reported automatic merge success.

## Ledger

**Question.** Is the `origin/research/506-s51-papersec8part7-20261226` branch (commit `bc1df503`) a factual, merge-clean, scope-locked documentation-only reference to the merged list-completeness map merge/pending record and row-constants/K_M hygiene, with no new theorem or milestone-2 closure claim?

**Result.** Yes. Verdict: PASS. The Section 8 paragraph and ledger row `gap-map-merge-pending-bookkeeping` correctly cite `docs/research/list-completeness-map-506.md` (heading "Update: merge/pending record (2026-12-26, merges 577-585)") and `docs/research/row-constants-506.md`, whose cited artifacts exist on `origin/optimal-noisy`. The reference is explicitly bookkeeping/documentation-only, changes no leaf label, makes no milestone-2 closure claim and no lower-bound claim. The branch merges cleanly into current `origin/optimal-noisy`. All Section 8 verifiers, the row-constants verifier, and `check-research-docs.py` pass on the merged state.

**Epistemic class.** [proved/verified by finite checks]: merge-clean (git merge-tree + actual merge), verifier execution, research-doc integrity. [source-fact]: the cited map heading and row-constants note exist on `origin/optimal-noisy` with the recorded merge numbers. No new theorem, computation, or proof is claimed by this audit; no Lean checked. The audited artifact itself is [judgement/source-fact] documentation.

**Assumptions.** Scope lock from `docs/research/joint-input-linear-goal-506.md` applies (exactly `epsilon = 1/20`, primitive circular singleton own-length L-spectrum fibre truths, unknown length `h>=L>=2`, branching, common variable read length `L`, `n` iid uniform-start oriented reads, estimator gets neither `h` nor `B`, target `N_A <= C N^*(B,L,delta)` uniformly, worst-case word-RAM `O(nL)`). The audit treats the merged list-completeness map and row-constants note as authoritative source facts for their recorded merge numbers and constants.

**Evidence.** `git merge-tree` clean result; temporary worktree actual merge `Automatic merge went well`; `scripts/verify_506_paper_section8_part7.py` -> OK; `scripts/verify_506_paper_section8*.py` (parts 1-5, row-constants) -> OK; `docs/research/verify_506_row_constants.py` -> `OK: 768168 checks passed`; `scripts/check-research-docs.py` -> `research documentation integrity checks passed`. Inspected merged `list-completeness-map-506.md` heading and `row-constants-506.md`.

**Failed approaches.** None. No repair required to the paper, ledger, or verifier. Optional cosmetic items noted (missing trailing newline in the verifier; packet-spec commit-hash discrepancy) do not affect correctness.

**Recommended next packet.** No further repair needed for this part. Continue the M4 publication-readiness sequence: audit any subsequent Section 8 part (e.g., part 6 primary-regime reference at `992e3df0`) independently, keeping the merged-state verification pattern. Preserve the five-agent pool and scope lock.

**Branch and commit.** Branch: `research/506-s51-papersec8part7audit-20261226` (based on `origin/optimal-noisy`). Commit: `6d8c8bf94a3f72cf1e530d5d034a29943a5792f6` (tip; prior audit commit `b992b94fccb0068aac9010e9277d66f816177353`). Push target: `origin/research/506-s51-papersec8part7audit-20261226` (verified via `git ls-remote`).
