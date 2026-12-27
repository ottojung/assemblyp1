# Audit: O3 variant-column coverage constraint note (#506 M2)

**Target:** `origin/research/506-s51-m2threeblockcert-20261226` @ `799c3c66e6de7aae7b4fd24a628ce33bc922a7ca` ("Add #506 M2 O3 variant-column coverage constraint").
**Audited against:** `origin/optimal-noisy` @ `ac0fa28d` (merge-base `5e923b13`).
**Date:** 2026-12-27.
**Verdict:** PASS with repairs (two small note-level repairs; no mathematical/signing/scope failure).

## Scope

Audit of the two added files only:
- `docs/research/o3-variant-column-coverage-constraint-506.md`
- `docs/research/verify_506_o3_variant_column_coverage.py`

No merged note was edited. No code outside `docs/research/` was changed.

## Checks performed

- Read `docs/research/joint-input-linear-goal-506.md` (scope lock), the target note/verifier, and merged context notes on `origin/optimal-noisy`: `docs/research/o3-three-block-affordable-obstruction-506.md`, `docs/research/three-block-o3-506.md`, `docs/research/three-block-next-506.md`.
- `HANDOVER.md` was requested by the packet but is not present in this repository/worktree; no handover claims were audited.
- Verifier run (target commit version, executed with symlinked merged dependencies in `/tmp/opencode/506audit` so block [L] resolves as in `docs/research/`): `python3 -I .../verify_506_o3_variant_column_coverage.py` -> `OK` (all blocks A,B,C,D,L pass, exit 0).
- Mutation check: `python3 -I .../verify_506_o3_variant_column_coverage.py --mutate` -> `FAIL`, exit 1 (all blocks fail).
- `python3 scripts/check-research-docs.py` on this audit branch: `research documentation integrity checks passed`.
- Merge-clean check: `git merge-base origin/optimal-noisy 799c3c66` = `5e923b13`; `git merge-tree` shows no conflict; diff adds only the two files; branch is one commit ahead of merge-base and three commits behind `origin/optimal-noisy`.

## Claim/epistemic audit

- **Scope lock intact.** The note cites the #506 M2 scope lock (`epsilon=1/20` only, primitive circular singleton own-length `L`-spectrum fibre, unknown `h>=L>=2`, common `L`, `n` iid uniform-start oriented reads, estimator gets neither `h` nor `B`, target `N_A <= C N^*(B,L,\delta)`, worst-case `O(nL)`). No other noise rate, no closure claim, no lower bound claim, no milestone-2 completion claim.
- **Epistemic labels clear.** Lemma 1 and Corollary 2 are marked [proved]; Section 3 is [proved + numerical]; Section 4 gives [proved] and [judgement] boundaries; ledger separates [proved], [numerical], [imported]. Status states "not independently audited; not Lean-checked" (accurate before this audit).
- **No new theorem/closure claim.** The result is a necessary placement constraint / normal form and a finite count. The note explicitly disclaims affordability, variant-column identifiability in `O(nL)`, complete O3-type affordable 3-block family, and milestone 2 completion.
- **Mathematical content checked.** Lemma 1(1)-(3) follows the imported O3 definition: a named near-copy differs from `F` only at its variant column, so a subpattern missing that column is matched at that near-copy anchor (count >=2), while covering the column excludes that near-copy; for O3-type (`r=2`) three contiguous blocks of total length `<=beta` cannot cover two variant columns separated by `>=beta`, forcing one-per-column order. Corollary 2 counting is the gap/interval count `b1*b2*b3` under the boundary condition and the standard composition identity `sum_{b1+b2+b3=k} b1*b2*b3 = C(k+2,5)`, which the verifier checks exhaustively over the relevant split range. The O3 witness numbers match the imported/verified O3 construction (`L=1000, h=7000, k_S=39, lambda=999, (a1,a2,a3)=(100,450,800), beta=350, c(F)=1, c(P_3)=1`).
- **Verifier audit.** Block [A] reconstructs the deterministic O3 witness and checks primitivity, `k_S`, variant-column single-difference windows, `c(F)=1`, and `c(P_3)=1`. Block [B] exhaustively checks the one-per-column normal-form/count over all 703 positive splits of 39 and the `C(41,5)` identity. Block [C] confirms named near-copies differ only at variant columns, excludes named near-copies on `P_3` and on sampled covering placements, and checks sampled non-covering placements are matched by a corresponding named near-copy (direct anchor match). Block [D] checks the cited combinatorial counts and the identity for `k=3..49`. Block [L] checks relative links. The verifier is stdlib-only and uses the note's stated O3 parameters.

## Repairs

1. **R1 (small arithmetic typo, note).** Corollary 2(2) boundary parenthesis reads `lambda-a_3-1=199>=36`; it should be `lambda-a_3-1=198>=36` (equivalently `lambda-a_3=199>=37`, i.e. the right edge is 198 indices away, which is >=36). The boundary condition is satisfied and the proof/conclusion is unchanged.
2. **R2 (verifier-description precision, note).** Section 5 block [C] says "all one-per-column placements exclude the named near-copies..." but the verifier checks a deterministic corner/center sample of one-per-column placements per split (`covering_checked=18981`), plus exhaustive split logic in [B] and the general proof in Lemma 1(2). The code/report should say "sampled one-per-column placements..." or make the exhaustive claim explicitly by proof reference. This does not weaken Lemma 1(2), which is proved generally.

No code repair required; the verifier's checked claims are true and its mutation mode fails as documented.

## Recommended next packet

Apply R1-R2 as note-only wording/typo repairs on the source branch (or in a follow-up repair commit), then re-run the verifier and `python3 scripts/check-research-docs.py`. Substantive next research remains the open packet named by the note: a data-dependent `O(L)` candidate-generation rule for one-per-column 3-block placements with a fixed-family/sample-union event, or a precise obstruction under the `O(nL)` accounting constraints.
