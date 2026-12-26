# Audit: periodicrunh-506 integration-prep chain (#506 M2)

**Date.** 2026-12-26
**Audit packet.** `research/506-s51-periodicrunhchainintegrateaudit-20261226` (audit-first, no merge).
**Target audited.** `origin/research/506-s51-periodicrunhchainintegrate-20261226` at `89270bb7` ("Integrate periodicrunh-506 repair chain (faa45ddc) (#506)").
**Base / merge target.** `origin/optimal-noisy` = `7e79ee4f4cf6416077e2e722b8aa84bdb057524f` ("Integrate BAL/TWO meters integration prep (02ce2a24) (merge 577)").
**Scope lock (unchanged).** `docs/research/joint-input-linear-goal-506.md` (issue #506, milestone 2): exactly `epsilon = 1/20`, primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, `n` iid uniform-start oriented reads of common length `L`, estimator receives neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1`. No other noise rates, no general lower bound, no milestone-2 completion claim.

This audit does **not** claim milestone 2 completion. Source facts, proofs, finite computations, and judgements are kept distinct.

## Verdict

**PASS (merge-ready).** The target integration-prep branch carries the final repaired+metadata-fixed periodicrunh note and verifiers (content identical to `faa45ddc`), with no math/scope drift observed, the named verifiers pass (and `--mutate` fails), `python3 scripts/check-research-docs.py` passes on the target branch content, and the branch is merge-clean (fast-forward) onto current `origin/optimal-noisy`.

## Checked items

1. **Branch / lineage / merge-cleanliness — PASS.**
   - `git merge-base origin/optimal-noisy origin/research/506-s51-periodicrunhchainintegrate-20261226` = `7e79ee4f4cf6416077e2e722b8aa84bdb057524f` = `origin/optimal-noisy`. The target branch is exactly 2 commits ahead of current `origin/optimal-noisy` (fast-forward / merge-clean; no rebase needed).
   - Commit chain on target: `fcb1d569 Repair periodicrunh-506 metadata (R1-R3) (#506)` (cherry-picked content) on top of `7e79ee4f`, then `89270bb7 Integrate periodicrunh-506 repair chain (faa45ddc) (#506)` adding only the integration note.
   - `git diff --name-only origin/optimal-noisy...origin/research/506-s51-periodicrunhchainintegrate-20261226` lists only: `docs/research/periodicrunh-506-integrate.md`, `docs/research/periodicrunh-506.md`, `scripts/verify_506_periodicrunh.py`, `scripts/verify_506_periodicrunh_audit.py`.

2. **Content is final repaired+metadata-fixed periodicrunh note/verifiers — PASS.**
   - `git diff --name-only faa45ddc origin/research/506-s51-periodicrunhchainintegrate-20261226 -- docs/research/periodicrunh-506.md scripts/verify_506_periodicrunh.py scripts/verify_506_periodicrunh_audit.py` is empty: the three content files are byte-identical to `faa45ddc` (`origin/research/506-s51-periodicrunhrepairmeta-20261226`), the metadata-fixed final content named by the chain.
   - The note carries R-PH-1..R-PH-5 repair content (exact ALV grouped-variance formula/bounds, mean-collision correction with explicit UD counterexample, explicit `O(L)` strided sliding-window cost algorithm, VAR SNR/threshold stated with correct variance scale and standard max-Gaussian caveat, verifier+audit checks with `--mutate`) and R1-R3 metadata fixes (ledger provenance names repair/meta branches+commits, no dangling local review-file path, audit verifier named). This matches the repaired/meta-audited chain recorded by `e83df342` (repair audit, PASS with minor repairs R1-R3) and `ff466934` (metadata audit, PASS).

3. **No math/scope drift, no completion claim, epsilon=1/20 scope lock intact — PASS (inspection).**
   - `docs/research/periodicrunh-506.md`: status is "research note; not audited; not Lean-checked"; scope lock references `joint-input-linear-goal-506.md`; states exactly `epsilon = 1/20` / `X5(3)` / `h = L` setup; explicitly says "No leaf label is changed and milestone 2 is not claimed", "Neither item is a lower bound...", "No change to ... milestone 2 status", and ledger repeats "no impossibility theorem; no milestone 2 completion claim". No other noise rate is introduced.
   - `docs/research/periodicrunh-506-integrate.md`: states scope lock (epsilon=1/20, primitive circular singleton own-length L-spectrum fibre, unknown `h >= L >= 2`, branching allowed, n iid uniform-start oriented reads of common length L, estimator receives neither h nor B, target `N_A <= C N*(B,L,delta)`, worst-case word-RAM `O(nL)`) and "No M2 closure claim" / "no milestone-2 completion claim".
   - No lower-bound or completion claim was found in the carried note/verifiers/integration note.

4. **Named verifiers / docs check — PASS.**
   - `python3 scripts/verify_506_periodicrunh.py` (script extracted from target branch): PASS (`OK: all checks passed`, exit 0). `--mutate`: FAIL (exit 1), as expected.
   - `python3 scripts/verify_506_periodicrunh_audit.py` (script extracted from target branch): PASS (`OK: all periodicrunh audit checks passed`, exit 0). `--mutate`: FAIL (`FAIL: (10, 3, 0, (3, 0, 1), (3, 0, 0))`, exit 1), as expected.
   - `python3 scripts/check-research-docs.py` run in a detached worktree at `89270bb7`: PASS (`research documentation integrity checks passed`, exit 0).

## Prior chain context (read)

Read as context (not re-audited as new claims here): `docs/research/joint-input-linear-goal-506.md` (scope lock); `docs/research/periodicrunh-506.md` and `docs/research/periodicrunh-506-integrate.md` on target; repair commit `92b019a7`; repair audit `e83df342` (`docs/research/periodicrunh-506-repair-audit.md`, PASS with minor repairs R1-R3); metadata fix `faa45ddc`; metadata audit `ff466934` (`docs/research/periodicrunh-506-meta-audit.md`, PASS); merge-readiness audit `bf01667a` (`docs/research/periodicrunh-506-merge-audit.md`, PASS/merge-ready). `HANDOVER.md` was requested by the packet but is not present in this repository state; scope/chain context was taken from the scope-lock note and named commits/notes.

## Evidence (exact commands)

    $ git merge-base origin/optimal-noisy origin/research/506-s51-periodicrunhchainintegrate-20261226
    7e79ee4f4cf6416077e2e722b8aa84bdb057524f
    $ git rev-parse origin/optimal-noisy
    7e79ee4f4cf6416077e2e722b8aa84bdb057524f
    $ git diff --name-only origin/optimal-noisy...origin/research/506-s51-periodicrunhchainintegrate-20261226
    docs/research/periodicrunh-506-integrate.md
    docs/research/periodicrunh-506.md
    scripts/verify_506_periodicrunh.py
    scripts/verify_506_periodicrunh_audit.py
    $ git diff --name-only faa45ddc origin/research/506-s51-periodicrunhchainintegrate-20261226 -- docs/research/periodicrunh-506.md scripts/verify_506_periodicrunh.py scripts/verify_506_periodicrunh_audit.py
    (empty)
    $ python3 -I /tmp/opencode/prh-audit/verify_506_periodicrunh.py
    OK: constants S0 = 0.0545280612244898 S0^2 = 0.002973309460901708
    OK: ALV grouped-variance formula exact on small cases
    OK: old L^2*s0^2/q bounds counterexamples (lower 10,3,0; upper 5,3,1); ALV bounds hold
    OK: UD mean-collision counterexample P={0,1,3},L=11,q=3 gives class sums 2,2,2
    OK: L=400 primes=[2, 3, 5, 7, 11] product=2310 sum=28
    OK: L=401 primes=[2, 3, 5, 7, 11] product=2310 sum=28
    OK: L=262147 primes=[2, 3, 5, 7, 11, 13, 17] product=510510 sum=58
    OK: L=400 required q/lnq>= 0.26 gives min q=2
    OK: L=401 required q/lnq>= 0.27 gives min q=2
    OK: L=262147 required q/lnq>= 100.73 gives min q=653
    OK: thresholds 2*ln(q) for q in {2,3,5,10}
    OK: grouped cost q*L < L^2 for small q
    OK: all checks passed
    EXIT:0
    $ python3 -I /tmp/opencode/prh-audit/verify_506_periodicrunh.py --mutate
    FAIL:
    EXIT:1
    $ python3 -I /tmp/opencode/prh-audit/verify_506_periodicrunh_audit.py
    OK: ALV grouped-variance formula exact on small cases
    OK: old L^2*s0^2/q bounds violated (lower 10,3,0; upper 5,3,1)
    OK: UD does not imply only d0/-d0 have c_P(d)=1; grouped means can collide
    OK: CRT prime-product arithmetic
    OK: VAR SNR arithmetic
    OK: all periodicrunh audit checks passed
    EXIT:0
    $ python3 -I /tmp/opencode/prh-audit/verify_506_periodicrunh_audit.py --mutate
    FAIL: (10, 3, 0, (3, 0, 1), (3, 0, 0))
    EXIT:1
    $ (detached worktree at 89270bb7) python3 scripts/check-research-docs.py
    research documentation integrity checks passed
    EXIT:0

## Ledger

**Question.** Is `origin/research/506-s51-periodicrunhchainintegrate-20261226` at `89270bb7` a merge-clean, content-final integration-prep branch carrying the repaired+metadata-fixed periodicrunh-506 note/verifiers (faa45ddc content) with no math/scope drift and passing verifiers/docs check?

**Result.** PASS (merge-ready). The target branch is fast-forward/merge-clean on current `origin/optimal-noisy` (`7e79ee4f`), carries only the four expected files, and its three content files are byte-identical to `faa45ddc` (final repaired+metadata-fixed content). The note/integration note preserve the #506 M2 scope lock (exactly `epsilon=1/20`, unknown `h >= L >= 2`, singleton own-length L-spectrum fibre, branching allowed, common length `L`, neither `h` nor `B` given, `N_A <= C N*(B,L,delta)`, worst-case word-RAM `O(nL)`) and contain no milestone-2 completion/lower-bound claim. Both named verifiers pass and fail under `--mutate`; `python3 scripts/check-research-docs.py` passes.

**Epistemic class.** Audit judgement supported by source/lineage inspection, content diff against `faa45ddc`, scope/claim inspection, and exact command execution of both verifiers (`--mutate` included) plus `check-research-docs.py` on the target-branch content. No Lean check. No milestone-2 completion claim.

**Assumptions.** Scope lock per `docs/research/joint-input-linear-goal-506.md` (exactly `epsilon=1/20`, primitive circular singleton own-length `L`-spectrum fibre, unknown length `h >= L >= 2`, branching permitted, `n` iid uniform-start oriented reads of common length `L`, estimator receives neither `h` nor `B`, target `N_A <= C N*(B,L,delta)`, worst-case word-RAM `O(nL)`). No other noise rates and no milestone closure claimed.

**Evidence.** Commands above; target branch `89270bb7` / `fcb1d569` on `7e79ee4f`; content identity vs `faa45ddc`; prior chain audits `e83df342`, `ff466934`, `bf01667a` and repair `92b019a7` read for context.

**Failed approaches.** None (audit packet).

**Recommended next packet.** Integration-facing: merge/cherry-pick the audited integration-prep branch (`origin/research/506-s51-periodicrunhchainintegrate-20261226`, `89270bb7`) into `origin/optimal-noisy` via the repository's Otto-signed, co-author-preserving integration workflow; no content changes needed. The periodicrunh leaf remains a variance/SNR obstruction/cost tradeoff note (no M2 closure, no lower bound).

**Branch and commit.** `research/506-s51-periodicrunhchainintegrateaudit-20261226` (this audit note), based on `origin/optimal-noisy` (`7e79ee4f`).
