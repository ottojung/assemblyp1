# Audit: paper Section 8 row-constants/K_M hygiene reference (#506, M4)

Status: independent audit note. 2026-12-26, audited against `origin/research/506-s51-paperrowconstref-20261226` at `5d11b70f1a388a874ee46c6d3199975e9d8fe283` (single commit over `dd541aa78b5ce8eb5ba6a81595c03361feff27c3`). Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). This audit does not change the goal, does not consider other noise rates, and does not claim general lower bounds or milestone completion.

## Audited artifact

- `paper/sections/08-algorithmic-complexity.tex` (Section 8 M2-support-notes paragraph)
- `paper/sections/b-epistemic-ledger.tex` (ledger row `row-constants-km-hygiene`)
- `scripts/verify_506_paper_section8_row_constants.py`

Cited merged artifacts checked for factual/merged status:

- `docs/research/row-constants-506.md` (present on `origin/optimal-noisy`, merged note)
- `docs/research/verify_506_row_constants.py` (present on `origin/optimal-noisy`, referenced by the note and by the paper)

## Verdict

**PASS.**

The paper/ledger reference is factual and points to merged artifacts. It makes no new theorem or closure claim, keeps the row-constants note's own caveats (arithmetic extracted from cited audited notes, not an independent audit of those notes, not Lean-checked; `h>20000` extension cited as tournament-bgl asymptotic shape, not a standalone new proof), and preserves the `epsilon = 1/20` scope lock. The target branch is merge-clean against current `origin/optimal-noisy`.

## Checks performed

| Check | Result |
|---|---|
| Target branch / commit | `origin/research/506-s51-paperrowconstref-20261226` at `5d11b70f`; single commit over `dd541aa7` ("Integrate paper Section 8 part 5 audit PASS (98be11d5) (merge 587)"). |
| Merged/factual reference | `docs/research/row-constants-506.md` exists on `origin/optimal-noisy` (152 lines) and is the cited merged note. `docs/research/verify_506_row_constants.py` exists on `origin/optimal-noisy`. Paper/ledger paths match actual locations. |
| Merge-clean vs `origin/optimal-noisy` | `dd541aa7` is an ancestor of current `origin/optimal-noisy` (`44be0e00` at audit time); `git merge --no-commit --no-ff 5d11b70f` on `origin/optimal-noisy` reported `Automatic merge went well` (merge aborted after check). The reference is not already present on current `origin/optimal-noisy`. |
| Scope lock (`epsilon=1/20`) | Intact. The cited note is explicitly scoped to exactly `epsilon = 1/20` (header/scope lock). The new Section 8 paragraph is inside the existing noisy M2 support-notes block and introduces no other noise rate, no fixed-L extension, no known-length-only algorithm, no heterogeneous read lengths, no practical/benchmark claim, no exact-leading-constant claim, and no general lower bound. |
| No new theorem/closure claim | Intact. Section 8 says "proof-hygiene constants note", "arithmetic extracted from the cited audited notes, not an independent audit of those notes, not Lean-checked", "changes no theorem or leaf label and makes no milestone-2 closure claim". Ledger says `\LedgerStatus{row-constants-km-hygiene}{partial}`, "proof-hygiene constant extraction from cited audited notes, not an independent audit of those notes and not Lean-checked", "No theorem or leaf label changed; no milestone-2 closure and no lower-bound claim". No theorem/leaf label changed. |
| Claim match to merged note | Section 8 claims match `row-constants-506.md`: explicit algorithmic/read-conversion constants for session-44/45/46 rows (note §§2-4), quantified Lemma M modular-operation bound `<= 33 h^4` modular operations finite-checked to `h=20000` with `h>20000` extension cited as tournament-bgl asymptotic shape (not a standalone new proof), hence `K_M <= 33 C_{word}(c_0)` conservative coefficient name (note §5). The paper preserves the note's caveats. |
| New verifier (target) | `python3 scripts/verify_506_paper_section8_row_constants.py` on target worktree (`5d11b70f`) -> `paper Section 8 row-constants/K_M hygiene reference verification: OK`. |
| Section 8 regression verifiers (target) | `verify_506_paper_section8.py` OK; `verify_506_paper_section8_part2.py` OK; `verify_506_paper_section8_part3.py` OK; `verify_506_paper_section8_part4.py` OK; `verify_506_paper_section8_part5.py` OK. |
| Cited note verifier (target/base context) | `python3 -I docs/research/verify_506_row_constants.py` -> `OK: 768168 checks passed (A separated  B bounded-ambiguity  C markers  D K_M/Lemma-M  E sanity)`. |
| Research-doc integrity | `python3 scripts/check-research-docs.py` on target worktree -> `research documentation integrity checks passed`. |

## Scope-lock confirmation

- Exactly `epsilon = 1/20` only: yes (inherited; reference adds no other rate).
- Primitive circular singleton own-length L-spectrum fibre truths, unknown `h>=L>=2`: unchanged.
- Branching allowed; `n` iid uniform-start oriented reads of common length `L`: unchanged.
- Estimator gets neither `h` nor `B`: unchanged.
- Target `N_A <= C N^*(B,L,delta)` uniformly in `B>=L`, `0<delta<=1/8`, sufficiently large sample sizes: unchanged.
- Worst-case word-RAM `O(nL)`: unchanged.
- No other noise rates / fixed-L extension / known-length-only / heterogeneous lengths / practical-benchmark / exact-leading-constant / general-lower-bound / completion claim: yes.
- No closure / no milestone completion claim: explicit.

## Evidence

Commands run on a temporary detached worktree of `5d11b70f` (cleaned up after):

- `python3 scripts/verify_506_paper_section8_row_constants.py` -> OK.
- `python3 scripts/verify_506_paper_section8.py` -> OK.
- `python3 scripts/verify_506_paper_section8_part2.py` -> OK.
- `python3 scripts/verify_506_paper_section8_part3.py` -> OK.
- `python3 scripts/verify_506_paper_section8_part4.py` -> OK.
- `python3 scripts/verify_506_paper_section8_part5.py` -> OK.
- `python3 -I docs/research/verify_506_row_constants.py` -> OK (768168 checks).
- `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`.

## Residual risk / notes

- The paper reference is only as strong as the merged note it cites. The note is itself marked "not audited; not Lean-checked" and the paper/ledger correctly propagate that caveat; this audit checks the reference/hygiene/claim-scope, not the underlying row-constants derivations.
- The target branch is based on old `origin/optimal-noisy` (`dd541aa7`) but merges cleanly into current `origin/optimal-noisy` (`44be0e00` at audit time).

## Ledger

- **Question:** Is the paper Section 8 / epistemic-ledger row-constants reference on `origin/research/506-s51-paperrowconstref-20261226` (`5d11b70f`) factual, merge-clean, and within the #506 M2 scope lock?
- **Result:** PASS. The reference cites the merged `row-constants-506.md` note and its existing verifier at the correct paths, preserves the note's caveats (arithmetic from cited audited notes, not an independent audit of those notes, not Lean-checked; `h>20000` asymptotic extension cited, not a standalone new proof), adds no theorem/closure/lower-bound claim, keeps `epsilon=1/20` scope intact, and merges cleanly into current `origin/optimal-noisy`.
- **Epistemic class:** audit/check of a paper-reference diff (not a proof; not an audit of the underlying row-constants note).
- **Assumptions:** scope lock in `joint-input-linear-goal-506.md`; cited merged note/verifier are the intended artifacts; current `origin/optimal-noisy` at audit time was `44be0e00`.
- **Evidence:** commands listed above on target worktree `5d11b70f`; merge test against `origin/optimal-noisy`; direct file/path checks.
- **Failed approaches:** none needed (no repairs required).
- **Recommended next packet:** merge this reference after normal review; separately, if desired, independently audit `docs/research/row-constants-506.md` (the note itself is marked not audited) before relying on its constants as more than proof-hygiene references.
- **Branch and commit:** `research/506-s51-paperrowconstrefaudit-20261226` / (this commit), based on `origin/optimal-noisy` (`44be0e00` at audit time).
