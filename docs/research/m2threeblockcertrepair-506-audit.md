# Audit: O3 variant-column coverage constraint repair (#506 M2)

**Target:** `origin/research/506-s51-m2threeblockcertrepair-20261226` @ `f83af78e68db82e9c74ad3e1b379bc00d6c7f59d` ("Repair O3 variant-column coverage note (#506 M2)"), which repairs `799c3c66` audited in `docs/research/m2threeblockcert-506-audit.md` on branch `origin/research/506-s51-m2threeblockcertaudit-20261226` (PASS with repairs R1-R2, `3be9fc5b`).
**Audited against:** `origin/optimal-noisy` @ `43f383a0` (merge-base of target branch: `5e923b13`).
**Date:** 2026-12-27.
**Verdict:** PASS.

## Scope

Audit of the repair commit `f83af78e` (diff over `799c3c66`) and the resulting two files:
- `docs/research/o3-variant-column-coverage-constraint-506.md`
- `docs/research/verify_506_o3_variant_column_coverage.py`

No merged note was edited. No code outside `docs/research/` was changed. `HANDOVER.md` was requested by the packet but is not present in this repository/worktree (same as prior audit); no handover claims were audited.

## R1-R2 repair check

- **R1 applied.** Section 3 boundary arithmetic now reads `lambda-a_3-1=198>=36` (was `199>=36`). Confirmed: `lambda=999`, `a_3=800`, so `lambda-a_3-1 = 999-800-1 = 198 >= 36`; equivalently `lambda-a_3=199>=37`. The boundary condition is satisfied and the proof/conclusion is unchanged.
- **R2 applied.** Section 5 block [C] now reads "a deterministic corner/center sample of one-per-column placements excludes the named near-copies (general exclusion by Lemma 1(2); `covering_checked` reported by the verifier)..." (was "all one-per-column placements..."). This matches the verifier, which checks a deterministic corner/center sample per split (`covering_checked=18981`) and reports it; the general exclusion is proved in Lemma 1(2).

## Checks performed

- Read `docs/research/joint-input-linear-goal-506.md` (scope lock), target note/verifier at `f83af78e`, prior audit `docs/research/m2threeblockcert-506-audit.md` (from `origin/research/506-s51-m2threeblockcertaudit-20261226` @ `3be9fc5b`), and merged context notes on `origin/optimal-noisy`: `docs/research/o3-three-block-affordable-obstruction-506.md`, `docs/research/three-block-o3-506.md`, `docs/research/three-block-next-506.md`.
- Verified the repair diff is exactly the two R1-R2 text edits (one line each in Section 3 and Section 5 block [C]); no other files or claims changed.
- Verifier run (target commit version, executed with symlinked merged dependencies in `/tmp/opencode/506-repair-audit` so block [L] resolves as in `docs/research/`): `python3 -I verify_506_o3_variant_column_coverage.py` -> `OK` (all blocks A,B,C,D,L pass, exit 0).
- Mutation check: `python3 -I verify_506_o3_variant_column_coverage.py --mutate` -> `FAIL`, exit 1 (all blocks fail).
- `python3 scripts/check-research-docs.py`: `research documentation integrity checks passed`.
- Merge-clean check: `git merge-base origin/optimal-noisy f83af78e` = `5e923b13`; `git rev-list --left-right --count origin/optimal-noisy...origin/research/506-s51-m2threeblockcertrepair-20261226` = `9 2`; `git merge-tree` shows no conflict markers (419 lines output).

## Claim/epistemic audit

- **Scope lock intact.** Note cites #506 M2 scope lock (`epsilon=1/20` only, primitive circular singleton own-length `L`-spectrum fibre, unknown `h>=L>=2`, common `L`, `n` iid uniform-start oriented reads, estimator gets neither `h` nor `B`, target `N_A <= C N^*(B,L,\delta)`, worst-case `O(nL)`). No other noise rate, no closure claim, no lower bound claim, no milestone-2 completion claim.
- **Epistemic labels clear.** Lemma 1 and Corollary 2 marked [proved]; Section 3 [proved + numerical]; Section 4 [proved] and [judgement] boundaries; ledger separates [proved], [numerical], [imported]. Status remains "not independently audited; not Lean-checked" in the source note (minor residual metadata; this audit note records the independent audit result).
- **No new theorem/closure claim.** Result is a necessary placement constraint / normal form and finite count. The note explicitly disclaims affordability, variant-column identifiability in `O(nL)`, complete O3-type affordable 3-block family, and milestone-2 completion.
- **Mathematical content (spot-checked).** Lemma 1(1)-(3) follows imported O3 definition: a named near-copy differs from `F` only at its variant column, so a subpattern missing that column is matched at that near-copy anchor (count >=2), while covering the column excludes that near-copy; for O3-type (`r=2`) three contiguous blocks of total length `<=beta` cannot cover two variant columns separated by `>=beta`, forcing one-per-column order. Corollary 2 count is `b1*b2*b3` under the boundary condition and the composition identity `sum_{b1+b2+b3=k} b1*b2*b3 = C(k+2,5)`, exhaustively checked by the verifier over the relevant split range. O3 witness numbers match imported/verified O3 construction (`L=1000, h=7000, k_S=39, lambda=999, (a1,a2,a3)=(100,450,800), beta=350, c(F)=1, c(P_3)=1`).
- **Verifier audit.** Stdlib-only, deterministic (fixed RNG seeds). Block [A] reconstructs deterministic O3 witness and checks primitivity, `k_S`, variant-column single-difference windows, `c(F)=1`, `c(P_3)=1`. Block [B] exhaustively checks one-per-column normal-form/count over all 703 positive splits of 39 and `C(41,5)`. Block [C] confirms named near-copies differ only at variant columns, excludes named near-copies on `P_3` and on sampled covering placements, and checks sampled non-covering placements are matched by a corresponding named near-copy (direct anchor match). Block [D] checks cited combinatorial counts and identity for `k=3..49`. Block [L] checks relative links. `--mutate` makes every block fail.

## Residual notes (non-blocking)

- The source note status line still says "not independently audited; not Lean-checked" after this audit; harmless metadata, not a claim error.
- The source note ledger keeps the original `Branch/commit` (`research/506-s51-m2threeblockcert-20261226`); historical note metadata.
- Verifier block [C] has a comment "exhaustively check the one-per-column property..." but the code performs a deterministic corner/center sample (as now accurately described in the note); the code and note are correct.

## Recommended next packet

No repair needed. Substantive next research remains the open packet named by the note: a data-dependent `O(L)` candidate-generation rule for one-per-column 3-block placements with a fixed-family/sample-union event, or a precise obstruction under the `O(nL)` accounting constraints.
