# Audit: m4paper Section 8 build-repair packet (506 M4)

Packet: `origin/research/506-s51-m4paper-20261226` at `b05d2bdd9c46175903fde36ad85035b98e07e21b` ("Repair paper Section 8 build: unformalized research-note ledger statuses (#506 M4)").
Base: `origin/optimal-noisy` at `0ce10c34` (commit parent; stated in note/ledger).
Audit branch: `research/506-s51-m4paperaudit-20261226` (this note).
Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (exactly `epsilon = 1/20` symmetric substitution; M4 presentation only, no M2/M3 closure).

## Verdict

**PASS** (no repairs).

The repair is precisely stated, makes no new theorem/closure claim, keeps the scope lock intact, and the claimed build/verifier checks pass on the target commit. One minor integration-hygiene note is recorded below; it does not affect the packet's correctness.

## Checks performed

- Read `HANDOVER.md` (absent in this worktree; not required by packet content), `docs/research/joint-input-linear-goal-506.md`, target commit `b05d2bdd` (note, ledger, diff, full changed files), and base `origin/optimal-noisy:paper/sections/b-epistemic-ledger.tex` / `paper/generate-proof-links.py`.
- Confirmed target commit identity: author/committer `Otto Jung <otto.jung@vauplace.com>`, GPG-signed (`08AF2726387BD4A4C87DF1821BEDDF96D7B1BA2B`, good signature), co-author trailer present (`Antonina Agent ixQvxI7oX2ZfJBmbKFBtO9-whew`).
- Diff review (`git diff --name-only origin/optimal-noisy...b05d2bdd`): exactly 8 files — `PACKET-506-s51-m4paper-20261226-ledger.md`, `docs/research/paper-build-repair-506.md`, `paper/generate-proof-links.py`, `paper/sections/b-epistemic-ledger.tex`, `paper/test-proof-links.py`, `scripts/verify_506_paper_section8_part7.py`, `scripts/verify_506_paper_section8_part8.py`, `scripts/verify_506_paper_section8_row_constants.py`. No Lean source, no Section 8 theorem text, no model/rate/parameter file changed.
- Ledger content diff: normalizing the 6 status tokens (`partial` -> `note`) and the Appendix B intro sentence makes base and target `b-epistemic-ledger.tex` identical. No other row text changed.
- Base had 12 `partial` rows; target has 6. The 6 removed from `partial` are exactly the named rows: `bal-two-meters-synthesis`, `three-block-next-o3-narrowing`, `primary-regime-next-o2-dominant-ea`, `band-end-anchor-next-o2-multi-shadow-ea`, `row-constants-km-hygiene`, `gap-map-merge-pending-bookkeeping`. The remaining 6 partial rows (`thm-algorithmic-hardness`, `cor-algorithmic-bayes`, `thm-linear-clean-recovery`, `thm-linear-noisy-recovery`, `thm-linear-clean-minimax`, `thm-clean-linear-baseline`) are unchanged and are the kernel-linked partial rows.
- Generator change is minimal and correct: adds `note` -> `Research note (not Lean-checked)` to `STATUS_LABELS`. Existing enforcement (`linked != (kind in {"kernel","conditional","partial"})`) accepts unlinked `note` and rejects linked `note`; the added test covers both cases.
- No stale `\LedgerStatus{<key>}{partial}` for the 6 keys remains in the tree. Verifiers part4/5/6 mention the other three keys but do not assert `partial` status; only part7/part8/row_constants needed the status-token update, as the note states.
- Regenerated `paper/lean-proof-links.tex` (from build) contains the 6 keys with label `Research note (not Lean-checked)`.
- Ran verifiers/tests on target commit:
  - `python3 paper/test-proof-links.py` — 12 tests OK.
  - `python3 scripts/check-research-docs.py` — pass.
  - `python3 scripts/verify_tex_reference_tokens.py` — PASS.
  - `python3 -I scripts/verify_506_paper_section8.py` and parts 2--8 and `scripts/verify_506_paper_section8_row_constants.py` — all OK.
  - `python3 scripts/check-headlines.py` — OK (100 numbered results covered; 133 explicit Headlines statements; 52 MainResults signatures match).
  - `sh paper/build.sh` — exit 0, `Output written on main.pdf (128 pages)`, no undefined references/citations in `paper/main.log` (overfull/underfull hbox warnings only).
- `python3 paper/verify-proof-links.py paper/lean-proof-links.tex paper/main.pdf` could not be run here (`ModuleNotFoundError: No module named 'pymupdf'`); the build regenerated the links file and the generator/test enforcement already covers the claimed link/status invariant. This is an environment limitation, not a packet defect.

## Findings

1. **No theorem/closure escalation.** The change is a status-label downgrade (`Partially kernel-checked` -> `Research note (not Lean-checked)`) for six unformalized support-note rows, plus one Appendix B definition sentence. It does not add a theorem, does not close M2/M3/M4, does not change `U_a`/`U_b`, and does not change `thm:noisy-linear-optimal-conditional`.
2. **Scope lock intact.** Only `epsilon = 1/20` / M4 presentation artifacts touched; no other noise rate, fixed-L extension, known-length-only/heterogeneous model, benchmark, exact-constant, or lower-bound claim introduced.
3. **Merge-cleanliness (minor).** `b05d2bdd` is based on `0ce10c34`, but `origin/optimal-noisy` has since advanced to `4aa09e1d` (merge 612). The repair's 8 files have no overlap with merge 612 (`git diff --name-only 0ce10c34..origin/optimal-noisy -- <repair files>` is empty). Content is merge-clean; the branch is one commit behind current `origin/optimal-noisy` tip and should be rebased/merged forward before integration.

## Non-claims

- Milestones 2, 3, 4 are not claimed complete.
- `U_a` and `U_b` remain open; the `epsilon = 1/20` Section 8 result remains conditional.
- No new mathematical claim or evidence upgrade is introduced by this repair.

## Ledger

Question: Is the m4paper Section 8 build-repair packet (`origin/research/506-s51-m4paper-20261226`, `b05d2bdd`) precisely stated, scope-safe, and supported by its claimed checks, and is it merge-clean against `origin/optimal-noisy`?

Result: **PASS**. The six named support-note rows were the only `partial` rows lacking Lean links on base; the commit relabels exactly those rows to the new non-Lean `note` status, updates the three status-asserting verifiers, adds a proof-link regression test, and leaves all other ledger/theorem content unchanged. Build/tests/verifiers pass as claimed.

Epistemic class: [operational] command output and file/commit inspection recorded here. No new mathematical claim.

Assumptions: Local worktree at `/mnt/slow-drive/workspace/assemblyp1-session51-20261223/m4paperaudit`; target commit fetched as `b05d2bdd`; `origin/optimal-noisy` observed at `4aa09e1d` during audit; available Guix/TeX toolchain for paper build; no `pymupdf` for `verify-proof-links.py`.

Evidence: `git show --name-only b05d2bdd`; diff/content comparison against `origin/optimal-noisy:paper/sections/b-epistemic-ledger.tex`; `git log --show-signature -1 b05d2bdd`; `python3 paper/test-proof-links.py`; `python3 scripts/check-research-docs.py`; `python3 scripts/verify_tex_reference_tokens.py`; `python3 -I scripts/verify_506_paper_section8.py` and parts 2--8 + `row_constants`; `python3 scripts/check-headlines.py`; `sh paper/build.sh` (128 pages, no undefined refs/citations); `git diff --name-only 0ce10c34..origin/optimal-noisy -- <repair files>`.

Failed approaches: `python3 paper/verify-proof-links.py paper/lean-proof-links.tex paper/main.pdf` failed with missing `pymupdf` (environment limitation; not a packet defect). `grep` in this shell produced spurious binary/pipe errors for some patterns; Python inspection was used instead.

Recommended next packet: Rebase/refresh the repair branch onto current `origin/optimal-noisy` (`4aa09e1d`) before integration (no content conflict expected). Then continue M2 residual work / M3 Lean assembly; do not relabel M4 conditional rows as closed.

Branch: `research/506-s51-m4paperaudit-20261226`
Commit: (this commit)
