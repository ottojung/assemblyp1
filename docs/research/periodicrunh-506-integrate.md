# Integration prep: periodicrunh-506 repair chain (#506, M2)

**Date.** 2026-12-26
**Integrator packet.** `research/506-s51-periodicrunhchainintegrate-20261226` (clean integration prep).
**Base.** `origin/optimal-noisy` = `7e79ee4f` ("Integrate BAL/TWO meters integration prep (02ce2a24) (merge 577)").
**Scope lock (unchanged).** `docs/research/joint-input-linear-goal-506.md`: exactly epsilon = 1/20, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of common length L, estimator gets neither h nor B, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1`. No other noise rates, no general lower bound, no milestone-2 completion claim.

## Integrated content

This branch carries the final repaired+metadata-fixed periodicrunh-506 note and verifiers on top of current `origin/optimal-noisy` (content from `faa45ddc`, cherry-picked as a signed commit preserving author/committer and co-author trailer):

- `faa45ddc` (content, cherry-picked): `docs/research/periodicrunh-506.md`, `scripts/verify_506_periodicrunh.py`, `scripts/verify_506_periodicrunh_audit.py` — periodic-run-H (q-decomposition) SNR obstruction note, repaired (R-PH-1..R-PH-5) and metadata-fixed (R1-R3). No M2 closure claim.

Source/audit chain (as named by packet, all behind optimal-noisy):
- repair: `92b019a7` (`origin/research/506-s51-periodicrunhrepair-20261226`, R-PH-1..R-PH-5).
- repair audit: `e83df342` (`origin/research/506-s51-periodicrunhrepairaudit-20261226`, `docs/research/periodicrunh-506-repair-audit.md`, PASS with minor repairs R1-R3).
- metadata fix: `faa45ddc` (`origin/research/506-s51-periodicrunhrepairmeta-20261226`, R1-R3 applied) — final content.
- metadata audit: `ff466934` (`origin/research/506-s51-periodicrunhrepairmetaaudit-20261226`, `docs/research/periodicrunh-506-meta-audit.md`, PASS).
- merge-readiness audit: `bf01667a` (`origin/research/506-s51-periodicrunhchainmergeaudit-20261226`, `docs/research/periodicrunh-506-merge-audit.md`, PASS/merge-ready; confirms `faa45ddc` is final content, diff vs `92b019a7` metadata-only, verifiers byte-identical).

`HANDOVER.md` was requested by the packet but is not present in this repository state; scope/chain context was taken from `docs/research/joint-input-linear-goal-506.md` and the named target commits/notes.

## Repairs included (carried via faa45ddc)

- **R-PH-1..R-PH-5** (applied in `92b019a7`, carried): exact ALV grouped-variance formula/bounds, mean-collision correction (UD does not force zero off-target means), explicit O(L) strided sliding-window cost algorithm, VAR SNR/threshold stated with correct variance scale and standard max-Gaussian caveat, verifier+audit checks with `--mutate`.
- **R1-R3** (applied in `faa45ddc`): stale ledger branch/commit provenance fixed, dangling review-file reference replaced by commit/branch identifiers, audit verifier named in note.

## Verifier runs (this integration prep)

Run in this worktree on the integration branch (base `7e79ee4f` + cherry-picked `faa45ddc` content):

- `python3 scripts/verify_506_periodicrunh.py` -> PASS (all checks passed, exit 0).
- `python3 scripts/verify_506_periodicrunh_audit.py` -> PASS (`all periodicrunh audit checks passed`, exit 0).
- `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed` (exit 0).

## Ledger

**Question.** Clean integration prep for the periodicrunh-506 repair chain (#506 M2): carry the final repaired+metadata-fixed note and verifiers (faa45ddc content) on a clean branch based on current `origin/optimal-noisy`, run the named verifiers/docs check, and publish the integration note/branch.

**Result.** Clean integration branch prepared on `origin/optimal-noisy` 7e79ee4f carrying `faa45ddc` content (repair R-PH-1..R-PH-5 + metadata R1-R3) as a cherry-picked signed commit preserving co-author trailer. Both named verifiers and `check-research-docs.py` pass. No merge into main/optimal-noisy performed.

**Epistemic class.** [operational/numerical]: git cherry-pick/ancestry and verifier/doc-check runs recorded above. [judgement]: integration-readiness packaging only; no M2 closure claim.

**Assumptions.** Scope lock in `docs/research/joint-input-linear-goal-506.md` (exactly epsilon=1/20, primitive circular singleton own-length L-spectrum fibre, unknown `h >= L >= 2`, branching allowed, n iid uniform-start oriented reads of common length L, estimator receives neither h nor B, target `N_A <= C N*(B,L,delta)`, worst-case word-RAM `O(nL)`). Source/audit artifacts as named above; cherry-pick preserves the audited content and co-author attribution.

**Evidence.** Cherry-picked `faa45ddc` onto `7e79ee4f`; verifier/doc-check outputs listed above; merge-readiness audit `bf01667a` confirming final content/lineage; repair audit `e83df342` and metadata audit `ff466934`.

**Failed approaches.** None (integration prep only; no new mathematical claim).

**Recommended next packet.** Owner/integrator merges this clean integration branch (or equivalent audited content) into `origin/optimal-noisy`; then continue #506 M2 per the merge-readiness audit's recommendation (no content changes needed). The periodicrunh leaf remains a variance/SNR obstruction/cost tradeoff note (no M2 closure, no lower bound).

**Branch and commit.** Branch `research/506-s51-periodicrunhchainintegrate-20261226` (this note commit on top of cherry-picked audited content `fcb1d569`), based on `origin/optimal-noisy` (`7e79ee4f`).
