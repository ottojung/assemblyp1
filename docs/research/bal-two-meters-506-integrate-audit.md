# Independent audit: BAL/TWO meters integration-prep branch (#506 M2)

**Date.** 2026-12-26
**Audit type.** Independent integration-prep audit (no merge).
**Target branch.** `origin/research/506-s51-baltwometersintegrate-20261226`
**Target tip.** `02ce2a24` ("research: integration prep for BAL/TWO meters synthesis + audit (#506 M2)")
**Base.** `origin/optimal-noisy` = `96b0e97d` ("Integrate listmapv2 repair2 fix audit PASS (756a0313) (merge 576)"), ancestor of target tip (confirmed).
**Scope lock (unchanged).** `docs/research/joint-input-linear-goal-506.md`: exactly epsilon = 1/20, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of common length L, estimator gets neither h nor B, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1`. No other noise rates, no general lower bound, no milestone-2 completion claim.

## 0. Verdict

**PASS.** The audited BAL/TWO-meters synthesis/audit content and repairs R-BT-1/R-BT-2 are preserved byte-identically on the integration-prep branch; the named verifiers/docs check pass; the branch is merge-clean against `origin/optimal-noisy`; no M2 closure claim is made; no merge performed.

## 1. Inputs read

- `docs/research/joint-input-linear-goal-506.md` (scope lock; present on base/target).
- `HANDOVER.md` — **not present** on the target branch or on `origin/optimal-noisy` (and not present in this worktree). No HANDOVER content to audit; recorded as absent.
- Target branch files (tip `02ce2a24`): `docs/research/bal-two-meters-506.md`, `docs/research/bal-two-meters-506-review.md`, `docs/research/bal-two-meters-506-integrate.md`, `docs/research/bal-meter-506.md`, `docs/research/two-meter-506.md`, `docs/research/verify_506_bal_two_meters.py`.
- Source synthesis commit `d91357c82c77be8d81b5956304a447ecb07eb6d9` (`bal-two-meters-506.md`, `verify_506_bal_two_meters.py`).
- Source audit/repair commit `fb3d52a136f04bcaa9fac3a0f3c9427444bd96ca` (R-BT-1/R-BT-2 repairs; touched `bal-meter-506.md`, `bal-two-meters-506-review.md`, `bal-two-meters-506.md`, `two-meter-506.md`).
- Source independent re-audit commit `bc0dcfd5219ef14f50af16313e6f3cc9a5174556` (`bal-two-meters-506-review.md`, PASS with R-BT-1/R-BT-2 applied).
- Merge-readiness commit `c84265035ccfd7502cc7623ae8a0a0511048a058` (`bal-two-meters-506-merge-readiness.md`, not on target branch; read for context).

## 2. Branch structure / merge-cleanliness

Target branch history on top of `96b0e97d`: `91e724cb` (synthesis), `92879b3e` (audit+repairs R-BT-1..2), `43ca37b8` (independent re-audit), `02ce2a24` (integration note). These are cherry-picked copies of the source commits named in the packet/integrate note (`d91357c8`, `fb3d52a1`, `bc0dcfd5`) with identical messages/authors/co-author trailers and identical content (see §3).

- `git merge-base --is-ancestor origin/optimal-noisy origin/research/506-s51-baltwometersintegrate-20261226` => ancestor YES.
- `git merge-tree $(git merge-base origin/optimal-noisy origin/research/506-s51-baltwometersintegrate-20261226) origin/optimal-noisy origin/research/506-s51-baltwometersintegrate-20261226` => clean textual merge (only the intended bal-meter R-BT-2 ledger correction and the new synthesis/review/integrate/verifier files). No conflicts.

Merge-clean vs `origin/optimal-noisy`: **PASS**.

## 3. Audited content / repairs preserved

Byte-identity check (SHA-256 of file contents on target tip vs the cited source commit):

| target file | source commit | identical |
|---|---|---|
| `docs/research/bal-two-meters-506.md` | `bc0dcfd5` (post-repair/re-audit source) | yes |
| `docs/research/bal-two-meters-506-review.md` | `bc0dcfd5` | yes |
| `docs/research/verify_506_bal_two_meters.py` | `d91357c8` | yes |
| `docs/research/two-meter-506.md` | `fb3d52a1` | yes |
| `docs/research/bal-meter-506.md` | `fb3d52a1` | yes |

Repairs:
- **R-BT-1 preserved** (`bal-two-meters-506.md` §6 / non-claims): Lemma WM is explicitly qualified as a generic affine statistic with coefficients `q0, K-q0`; the #506 5% inverse-channel instantiation (`q0 = 0, K-q0 = 1` under Lemma S) and corresponding variance/range constants are stated as not derived here; winding-invariant identities / `D_v` / `lcm`/`Nbad` / WM(5) spatial condition are marked model-independent. Present on target tip.
- **R-BT-2 preserved** (`bal-meter-506.md` Ledger Result): stale Bernstein number is not present; corrected value `2,025,514,118,961` (~`2.03 x 10^{12}`) is present, matching body/verifier and synthesis note. Present on target tip.
- **Minor disclosed two-meter wording edit preserved** (`two-meter-506.md`, R-2M-1-related coefficient wording, disclosed in integrate note as accounting note, not a named R-BT repair): present and byte-identical to `fb3d52a1`.

The integrate note (`bal-two-meters-506-integrate.md`) accurately discloses scope, source commits, repairs, and the minor two-meter wording accounting note. It names source commit hashes `d91357c8/fb3d52a1/bc0dcfd5` while the branch carries cherry-picked copies `91e724cb/92879b3e/43ca37b8`; this is a minor naming ambiguity in prose but the content is identical and the note does say "cherry-picked". Non-blocking.

Audited content/repairs preserved: **PASS**.

## 4. Verifier / docs-check runs

Run in a detached worktree at target tip `02ce2a24` (`/tmp/opencode/bt-audit-target`, removed after the run):

- `python3 docs/research/verify_506_bal_two_meters.py` -> `OK: 347 checks passed (blocks A B C H L)` (exit 0). **PASS**.
- `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed` (exit 0). **PASS**.

Additional confidence checks (same target tip, not required by packet but consistent with merge-readiness c8426503):
- `python3 docs/research/verify_506_bal_meter.py` -> `OK: 1214 checks passed (5 blocks: A B C D E)`, `Bpair(AA,BAL)=2025514118961` (exit 0).
- `python3 docs/research/verify_506_two_meter.py` -> `OK: 1571 checks passed (blocks A-F,L)` (exit 0).

## 5. Scope / non-claims

- No merge into `main` / `origin/optimal-noisy` performed.
- No GitHub posting.
- No scope broadening: note remains exactly at epsilon=1/20 M2 residual (BAL pair meter / TWO weighted multi-run meter / HIGH-P), no other noise rates, no general lower bound, no M2 completion claim.
- Source facts / conjectures / finite computations / proofs remain separated in the audited notes; this audit does not promote them.

## 6. Findings

- **No blocking findings.**
- **Non-blocking note N1:** `HANDOVER.md` is absent on target/base; packet asked to read it but it does not exist in the repository state audited.
- **Non-blocking note N2:** integrate note names source hashes (`d91357c8`, `fb3d52a1`, `bc0dcfd5`) as the carried commits while the branch actually contains cherry-picked copies (`91e724cb`, `92879b3e`, `43ca37b8`) with identical content. Minor prose ambiguity; content/repairs are preserved.
- **Non-blocking note N3:** as already disclosed by merge-readiness/integrate note, `fb3d52a1/92879b3e` includes a small consistent `two-meter-506.md` R-2M-1-related wording edit beyond the named R-BT-1/R-BT-2 labels; edit is consistent and preserved.

## Ledger

**Question.** Independent audit of BAL/TWO meters integration-prep branch `origin/research/506-s51-baltwometersintegrate-20261226` at `02ce2a24` (#506 M2, audit-first): are audited content/repairs preserved, do the named verifier and docs check pass, and is the branch merge-clean vs `origin/optimal-noisy`?

**Result.** PASS. Audited content is byte-identical to the cited post-repair source commits (`d91357c8`/`fb3d52a1`/`bc0dcfd5` equivalents), R-BT-1 and R-BT-2 are preserved, `python3 docs/research/verify_506_bal_two_meters.py` passes (347 checks), `python3 scripts/check-research-docs.py` passes, and the branch is merge-clean against `origin/optimal-noisy` (`96b0e97d`). No merge performed.

**Epistemic class.** [operational/numerical]: commit ancestry/byte-identity comparisons, merge-base/merge-tree cleanliness check, and verifier/docs-check command outputs recorded above. No new mathematical claim.

**Assumptions.** Scope lock in `docs/research/joint-input-linear-goal-506.md`; source commits named by packet (`d91357c8`, `bc0dcfd5`, `c8426503`) and the repair commit `fb3d52a1` referenced by integrate note/c8426503; target branch tip `02ce2a24`.

**Evidence.** `git merge-base --is-ancestor origin/optimal-noisy origin/research/506-s51-baltwometersintegrate-20261226` (yes); `git merge-tree ...` clean; SHA-256 byte-identity table in §3; `python3 docs/research/verify_506_bal_two_meters.py` => `OK: 347 checks passed (blocks A B C H L)`; `python3 scripts/check-research-docs.py` => `research documentation integrity checks passed`; additional `verify_506_bal_meter.py` => `OK: 1214 checks passed (5 blocks: A B C D E)`; `verify_506_two_meter.py` => `OK: 1571 checks passed (blocks A-F,L)`.

**Failed approaches.** None (audit-only packet).

**Recommended next packet.** Owner/integrator may treat this integration-prep branch as audit-clean for merge into `origin/optimal-noisy` (content/repairs preserved, verifiers/docs clean, merge-clean). Continue #506 M2 per HANDOVER/merge-readiness: R-2M-1 5%-model instantiation, budget-feasible BAL statistic, certifiable `D_v`+`Nbad` for TWO; (R5)/(R6+)/`h==L`/high-period gaps remain open.

**Branch and commit.** Audit note on `research/506-s51-baltwometersintegrateaudit-20261226` (this commit), based on `origin/optimal-noisy` (`96b0e97d`).
