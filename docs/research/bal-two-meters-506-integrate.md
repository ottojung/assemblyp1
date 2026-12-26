# Integration prep: BAL pair meter + TWO weighted multi-run meter synthesis (#506, M2)

**Date.** 2026-12-26
**Integrator packet.** `research/506-s51-baltwometersintegrate-20261226` (clean integration prep).
**Base.** `origin/optimal-noisy` = `96b0e97d` ("Integrate listmapv2 repair2 fix audit PASS (756a0313) (merge 576)").
**Scope lock (unchanged).** `docs/research/joint-input-linear-goal-506.md`: exactly epsilon = 1/20, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of common length L, estimator gets neither h nor B, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1`. No other noise rates, no general lower bound, no milestone-2 completion claim.

## Integrated content

This branch carries the audited BAL/TWO-meters synthesis content on top of current `origin/optimal-noisy` (cherry-picked as signed commits preserving original author/committer and co-author trailers):

- `d91357c8` (synthesis): `docs/research/bal-two-meters-506.md`, `docs/research/verify_506_bal_two_meters.py` — BAL pair meter + TWO weighted multi-run meter synthesis (exact meter/obstruction + HIGH-P case + residual decomposition). No M2 closure claim.
- `fb3d52a1` (audit repairs): `docs/research/bal-two-meters-506-review.md`, plus repairs R-BT-1/R-BT-2 and a small consistent wording edit in `docs/research/two-meter-506.md` (R-2M-1-related coefficient wording; noted as minor accounting item in merge-readiness audit).
- `bc0dcfd5` (independent re-audit): updated `docs/research/bal-two-meters-506-review.md` — PASS with repairs R-BT-1..R-BT-2 applied.

Source/audit targets (as named by packet): synthesis `d91357c8` (`origin/research/506-s51-baltwometers-20261225`), audit `bc0dcfd5` (`origin/research/506-s51-baltwometersaudit-20261225`, PASS). Merge-readiness audit `c8426503` (`origin/research/506-s51-baltwometersmergeaudit-20261226`) confirmed merge-cleanliness into `96b0e97d` (disjoint delta, test merge clean) and that the audit branch contains the target content.

## Repairs included

- **R-BT-1 (applied, `bal-two-meters-506.md`)**: qualifies Lemma WM as a generic affine-statistic statement (`q0, K-q0`); the #506 5% inverse-channel instantiation (`q0=0, K-q0=1` under Lemma S) and its variance/range constants are not derived there; winding-invariant identities / `D_v` / `lcm`/`Nbad` / WM(5) spatial condition remain model-independent. Epistemic-scope qualification only.
- **R-BT-2 (applied, `bal-meter-506.md`)**: stale BAL ledger Bernstein number corrected to `2,025,514,118,961` (~`2.03 x 10^12`), matching bal-meter body/verifier and synthesis note.

Minor accounting note (from merge-readiness audit, not a blocker): `fb3d52a1` also edits `docs/research/two-meter-506.md` coefficient wording consistently with inherited R-2M-1; the edit is small and consistent but was not listed as a named R-BT repair in the audit note.

## Verifier runs (this integration prep)

Run in this worktree on the integration branch (base `96b0e97d` + cherry-picked audited content):

- `python3 docs/research/verify_506_bal_two_meters.py` -> `OK: 347 checks passed (blocks A B C H L)` (exit 0).
- `python3 docs/research/verify_506_bal_two_meters.py --mutate` -> `MUTATE: 5/5 mutations caught` (exit 0 as observed in this environment).
- `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed` (exit 0).

## Ledger

**Question.** Clean integration prep for the audited BAL pair meter + TWO weighted multi-run meter synthesis (#506 M2): carry the audited synthesis+audit content (including R-BT-1/R-BT-2) on a clean branch based on current `origin/optimal-noisy`, run the named verifier and docs check, and publish the integration note/branch.

**Result.** Clean integration branch prepared on `origin/optimal-noisy` 96b0e97d carrying the synthesis (`d91357c8`), audit repairs/review (`fb3d52a1`), and independent re-audit (`bc0dcfd5`) as cherry-picked signed commits preserving co-author trailers. R-BT-1/R-BT-2 are present. Named verifiers/checks pass. No merge into main/optimal-noisy performed.

**Epistemic class.** [operational/numerical]: git cherry-pick/ancestry and verifier/doc-check runs recorded above. [judgement]: integration-readiness packaging only; no M2 closure claim.

**Assumptions.** Scope lock in `docs/research/joint-input-linear-goal-506.md`; source/audit/merge-readiness artifacts as named above; cherry-pick preserves the audited content and co-author attribution.

**Evidence.** Cherry-picked commits `d91357c8`, `fb3d52a1`, `bc0dcfd5` onto `96b0e97d`; verifier outputs listed above; merge-readiness audit `c8426503` for merge-cleanliness/repair confirmation.

**Failed approaches.** None (integration prep only; no new mathematical claim).

**Recommended next packet.** Owner/integrator merges this clean integration branch (or equivalent audited content) into `origin/optimal-noisy`; then continue #506 M2 per HANDOVER/merge-readiness: R-2M-1 5%-model instantiation, budget-feasible BAL statistic, certifiable `D_v`+`Nbad` for TWO, and the remaining (R5)/(R6+)/`h==L`/high-period gaps remain open.

**Branch and commit.** Branch `research/506-s51-baltwometersintegrate-20261226` (this note commit on top of cherry-picked audited content), based on `origin/optimal-noisy` (`96b0e97d`).
