# Independent merge-readiness audit: BAL pair meter + TWO weighted multi-run meter synthesis (#506, M2)

**Date.** 2026-12-26
**Auditor.** Independent merge-readiness pass (packet `research/506-s51-baltwometersmergeaudit-20261226`, based on `origin/optimal-noisy` 96b0e97d).
**Targets.**
- Synthesis: `origin/research/506-s51-baltwometers-20261225` = `d91357c82c77be8d81b5956304a447ecb07eb6d9` ("research: BAL pair meter and TWO weighted multi-run meter synthesis note (#506 M2)").
- Audit: `origin/research/506-s51-baltwometersaudit-20261225` = `bc0dcfd5219ef14f50af16313e6f3cc9a5174556` ("audit: independent re-audit of BAL pair meter + TWO weighted multi-run meter synthesis (#506) PASS with repairs R-BT-1..2"), tip of a two-commit audit chain (`fb3d52a1`, `bc0dcfd5`) whose ancestor is the synthesis commit.
**Scope lock (read, not changed).** `docs/research/joint-input-linear-goal-506.md`: exactly epsilon = 1/20, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of common length L, estimator gets neither h nor B, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1`. No other noise rates, no general lower bound, no milestone completion claim.

## 1. What the branches contain

Synthesis commit `d91357c8` (only content commit on the synthesis branch, directly on top of `1fe7df28`):
- `docs/research/bal-two-meters-506.md`
- `docs/research/verify_506_bal_two_meters.py`

Audit branch is stacked on the synthesis commit (`git merge-base` of target and audit = `d91357c8`; audit contains target content). Full audit-branch delta vs `origin/optimal-noisy`:
- `docs/research/bal-two-meters-506.md` (from target, then repaired by `fb3d52a1`)
- `docs/research/verify_506_bal_two_meters.py` (from target, unchanged by audit commits)
- `docs/research/bal-two-meters-506-review.md` (added by `fb3d52a1`, updated by `bc0dcfd5`)
- `docs/research/bal-meter-506.md` (existing source note, modified by `fb3d52a1`)
- `docs/research/two-meter-506.md` (existing source note, modified by `fb3d52a1`)

The audit branch therefore contains the synthesis content. The synthesis branch alone does not contain the audit review or the repairs.

## 2. Merge-cleanliness against origin/optimal-noisy

- `origin/optimal-noisy` at audit time: `96b0e97d` ("Integrate listmapv2 repair2 fix audit PASS (756a0313) (merge 576)").
- Both target and audit are based on old `origin/optimal-noisy` base `1fe7df289af01c2c2b0d46d46eebb945dc9a5028` (10 commits behind current optimal-noisy).
- No overlapping file changes: `git diff --name-only 1fe7df28..origin/optimal-noisy` and `git diff --name-only 1fe7df28..origin/research/506-s51-baltwometersaudit-20261225` are disjoint.
- Test merge (non-committing) of `origin/research/506-s51-baltwometersaudit-20261225` into `origin/optimal-noisy` in a throwaway worktree: `Automatic merge went well; stopped before committing as requested` (exit 0, then aborted). **Merge-clean.**

## 3. Audit-verdict and repair verification

Audit note `docs/research/bal-two-meters-506-review.md` (present on audit branch) records **PASS with repairs R-BT-1 and R-BT-2 (applied)**. I verified the repairs are present in the audit-branch content (not only claimed):

- **R-BT-1 (applied, in `bal-two-meters-506.md`)**: adds an explicit qualification that Lemma WM is stated for a generic affine statistic with coefficients `q0, K-q0`; the #506 5% inverse-channel instantiation (`q0 = 0, K-q0 = 1` under Lemma S) and corresponding variance/range constants are not derived there; winding-invariant identities / `D_v` / lcm/Nbad / WM(5) spatial condition are model-independent. This is an epistemic-scope qualification, not a mathematical-content change to the verified finite checks. Consistent with the review note.
- **R-BT-2 (applied, in `bal-meter-506.md`)**: stale BAL ledger Bernstein number corrected from `688,763,581,569` (~`6.89 x 10^11`) to `2,025,514,118,961` (~`2.03 x 10^12`), matching the bal-meter body/verifier and the synthesis note. Factual ledger correction.

Accounting note (non-blocking): `fb3d52a1` also modified `docs/research/two-meter-506.md` (coefficient wording: "same coefficients as Lemma LM: `q0=7/48`, `K-q0=29/48`" -> "coefficients as defined in Notation: `q0=19/144`, `K-q0=17/36`, `K=29/48`"). The review note discusses R-2M-1 as inherited/non-blocking but does not list this two-meter wording edit as an applied R-BT repair; the edit is consistent with the R-2M-1 qualification and is small, but it is an undocumented side repair in the audit commit.

## 4. Verifier / key-claim checks (this audit)

Run on the **audit branch** content (`bc0dcfd5`, throwaway worktree):

- `python3 -I docs/research/verify_506_bal_two_meters.py` -> `OK: 347 checks passed (blocks A B C H L)` (exit 0).
- `python3 -I docs/research/verify_506_bal_two_meters.py --mutate` -> `MUTATE: 5/5 mutations caught` (exit 1, expected).
- `python3 -I docs/research/verify_506_bal_meter.py` -> `OK: 1214 checks passed (5 blocks: A B C D E)`, `Bpair(AA,BAL)=2025514118961` (exit 0). Confirms R-BT-2 number.
- `python3 -I docs/research/verify_506_two_meter.py` -> `OK: 1571 checks passed (blocks A-F,L)` (exit 0).

Run on the **synthesis branch** content (`d91357c8`, throwaway worktree):

- `python3 -I docs/research/verify_506_bal_two_meters.py` -> `OK: 347 checks passed (blocks A B C H L)` (exit 0).
- `python3 -I docs/research/verify_506_bal_two_meters.py --mutate` -> `MUTATE: 5/5 mutations caught` (exit 1).

Key claims spot-checked against verifier-covered arithmetic (no independent recomputation beyond reading verifier + running it): BAL `h=5000, f_A=f_C=2500, delta_A=delta_C=0`, pair counts `AA=CC=13, AC=CA=2487`, `delta_AA=26`, `Omega>23`, `Bpair(AA)=2,025,514,118,961`; TWO `h=6000`, counts `(4561,471,491,477)`, `D_{C-G}=-20, D_{C-T}=-6, D_A=8`, `L'=999`, `Nbad=2296` of 6000, WM(5) passes for `v^(C-G)` and `v^(A)`, `lcm(101,103)=10403`; HIGH-P `h=5100, |P|=300` primitive, `p_R=249, p_high=499`, `dmin=149` at shift 300, low threshold `J=0` with (R1) fail, high threshold `H_RR+` member with `r7`, `J=1`, one class period 300. These match the audit note's stated values.

## 5. Scope / non-overclaim check

The synthesis note states "Exact synthesis note (meter + high-period case). No closure claim for milestone 2." It explicitly does not claim closure of BAL/TWO/SHADOW/SAMECTX/(R5)/(R6+)/`h==L`/high-period instances, does not add a proposer/family-size/count/c_RM change, does not claim BAL pair meter closes BAL at budget, does not claim Lemma WM closes any `J>=2` case beyond witness arithmetic, and does not claim Lean proof or milestone-2 completion. The audit note agrees. Consistent with the #506 scope lock.

## 6. Merge-readiness verdict

**PASS (merge-ready), with one minor accounting note.**

- Audit verdict is PASS with R-BT-1/R-BT-2 applied: confirmed.
- Audit branch contains target content: confirmed (`d91357c8` is ancestor of `bc0dcfd5`).
- Merge into `origin/optimal-noisy` (96b0e97d): clean (no conflicts, no overlapping files since base).
- Verifiers pass on the audited (audit-branch) content; synthesis verifier also passes on the target branch.
- No scope/overclaim issue found.

Minor accounting note (does not block merge): `fb3d52a1` also edits `docs/research/two-meter-506.md` (coefficient wording) besides the two repairs named in the audit note; the change is consistent with inherited R-2M-1 but should be treated as an audit-side repair when reviewing the commit.

## 7. Merge instructions

1. Integrate **`origin/research/506-s51-baltwometersaudit-20261225`** (tip `bc0dcfd5`, includes `fb3d52a1` and target `d91357c8`) into `origin/optimal-noisy`. Do **not** merge the synthesis branch alone (it lacks the audit note and the R-BT-1/R-BT-2 repairs).
2. No content conflicts expected (disjoint file delta vs current optimal-noisy; test merge clean).
3. After integration, run `python3 scripts/check-research-docs.py` and (optionally) the three verifiers named above on the integrated result.
4. Do not claim M2 closure; this is a synthesis+audit note packet only.

## Ledger

**Question.** Independent merge-readiness audit for BAL/TWO meters synthesis + audit (#506, HANDOVER priority 4): confirm audit PASS with repairs applied, verify key claims/verifiers on audited content, confirm merge-cleanliness against `origin/optimal-noisy` and whether audit branch contains target content. Do not merge.

**Result.** PASS (merge-ready, minor accounting note). Audit branch (`bc0dcfd5`) contains target (`d91357c8`) and applies R-BT-1/R-BT-2; verifiers pass (bal-two-meters 347/5-mutate, bal-meter 1214, two-meter 1571) on audit content; merge into `origin/optimal-noisy` 96b0e97d is clean (no file overlap, test merge succeeded). Minor note: audit commit also touched `two-meter-506.md` wording beyond the two named repairs.

**Epistemic class.** [numerical/operational]: verifier runs and git merge/ancestry checks recorded above. [judgement]: merge-readiness conclusion (no milestone-2 closure claim).

**Assumptions.** Scope lock in `docs/research/joint-input-linear-goal-506.md`; audit claims evaluated against the named branch tips and current `origin/optimal-noisy`.

**Evidence.** `git merge-base`/`git diff --name-only`/`git log`/`git show` as recorded; test merge on throwaway worktree; verifier commands and outputs listed in §4.

**Failed approaches.** None (audit only).

**Recommended next packet.** Integration of `origin/research/506-s51-baltwometersaudit-20261225` into `origin/optimal-noisy` (owner/integrator action), then continue #506 M2 per HANDOVER priorities (R-2M-1 model fix / budget-feasible BAL statistic / certifiable D_v+Nbad for TWO remain open).

**Branch and commit.** `research/506-s51-baltwometersmergeaudit-20261226`, based on `origin/optimal-noisy` (96b0e97d).
