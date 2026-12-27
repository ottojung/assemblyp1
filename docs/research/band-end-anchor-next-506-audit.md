# Audit: band-end-anchor-next-506 (BEA-OBS multi-shadow EA obstruction)

Status: independent audit note (PASS). 2026-12-27.
Auditor packet: `research/506-s51-bandendanchornextaudit-20261226` (this branch), based on `origin/optimal-noisy`.

## Target

- Branch: `origin/research/506-s51-bandendanchornext-20261226`
- Commit: `100d3aeaee9acd20ef12824e57c00add22de24ba` ("Add band-end-anchor next obstruction note and verifier (BEA-OBS)")
- Base: `192813b58f623789af0b5f3c386837e927d711b3` (merge-base with `origin/optimal-noisy`)
- Current `origin/optimal-noisy`: `192813b58f623789af0b5f3c386837e927d711b3` (target is content-clean; adds only two new files)

## Files audited

- `docs/research/band-end-anchor-next-506.md`
- `docs/research/verify_506_band_end_anchor_next.py`

Related notes reviewed: `docs/research/band-end-anchor-506.md`, `docs/research/primary-regime-next-506.md`, `docs/research/band-two-block-506.md`, `docs/research/two-block-certificates-506.md`, `docs/research/medium-and-dominant-runs-506.md`, `docs/research/joint-input-linear-goal-506.md`.

## Scope-lock check

PASS. The note is scoped to #506 milestone 2: exactly `epsilon = 1/20`, primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`, branching allowed, `n` iid uniform-start oriented reads of common length `L`, estimator gets neither `h` nor `B`, target `N_A <= C N^*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. It states no closure claim, no lower bound, no milestone-2 completion claim, no other noise rate, and no claim that the witness lies in `C_506(L)`. `epsilon = 1/20` appears explicitly in title/body/scope text.

## Claim/step audit

1. Witness parameters [numerical]: `L = 1000`, `h = 1503`, `lambda = 999`, `k = klog(2000) = 34`, `b_1 = b_2 = 17`, band `1000 < 1503 < 2000`. `klog` definition and arithmetic verified independently (`klog(2000)=34`); `b_1 = ceil(34/2) = 17`, `b_2 = floor(34/2) = 17`. Correct.
2. Primitivity of `S = A^{1000} C A^{300} C A^{200} C` [numerical]: `h = 1503 = 3^2 * 167`; no divisor period divides `S` (C positions `1000, 1301, 1502` are not congruent modulo any nontrivial divisor). Verifier block [B] confirms.
3. `c(U) = 1` for `U = A^{998} C` [numerical]: `U` occurs only at cyclic position `2` (the 998 `A`s ending at index `999` followed by `C` at index `1000`). The other two `C`s are preceded by runs of length `300` and `200`, and the cyclic boundary does not create a second occurrence. Verifier block [B] confirms.
4. `c(R(U)) = 3` for `R(U) = A^{16} C` [numerical]: one occurrence at the end of each of the three `A`-runs (window starts `2, 303, 504` relative to the pattern's anchored right block). Verifier block [B] confirms.
5. Proposition BEA-OBS (no EA certificate) [proved by finite exhaustive check]: for all `s in {0,...,965}` (966 offsets), `P_s(U)` has right block `R(U)`, which occurs only in the three shadow windows; the exhaustive check (verifier block [C]) shows at least two of those windows match on the left block `A^{17}` for every `s`. Hence `c(P_s(U)) >= 2` for all `s`. The logical step from "zero offsets with count 1" to "no EA certificate" is Lemma EA-select of `band-end-anchor-506.md`. Correct.
6. Corollary (narrowing) [proved + judgement]: Lemma PR1 of `primary-regime-next-506.md` eliminates `c(R(U)) <= 2`; the witness has `c(R(U)) = 3` and is not excluded by that argument. No completeness theorem, band closure, lower bound, or milestone-2 completion is claimed. Correctly scoped.
7. Run-exit / candidate-head status: `U = A^{998} C` is a run-exit head of the long `A`-run (phase window `A^{999}`, breaking letter `C`). Its two-block existence pattern has count `3` at `k = 32, 33, 34` (independently checked), with true arrow count `c(A^{999} C) = 1`, so the XREP-2 existence test passes; the witness is therefore an actual XREP-2 candidate head, and the remaining obstruction is specifically EA certification. The note's recommended-next-packet wording ("whether such a cover can occur for an XREP-2 candidate head that also satisfies ... existence ... hypotheses") is consequently slightly conservative but not incorrect.
8. Non-claims: no claim that the witness lies in `C_506(L)` beyond primitivity and the band condition; no other noise rate; no Lean check. Consistent with `band-two-block-506.md` Witness B2's status.

No proof-step error found. No overclaim found. The note's finite claims match the independent replay below.

## Verifier audit

Commands run on the audited files in this branch:

- `python3 -I docs/research/verify_506_band_end_anchor_next.py` -> `OK` (exit 0). Reported: `[A] OK`, `[B] OK`, `[C] OK`, `[L] OK`.
- `python3 -I docs/research/verify_506_band_end_anchor_next.py --mutate` -> `MUTATE: FAIL` (exit 1). All blocks [A]-[C] and [L] fail under mutation, as designed.
- `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed` (exit 0).

Block review:
- [A] band/regime arithmetic (`L=1000`, `h=1503`, `k=34`, `b_1=b_2=17`, `lambda=999`, `U`/`R` lengths).
- [B] witness core: primitivity, `c(U)=1`, `c(R)=3`, three `R`-windows, EA certificate count `0`.
- [C] shadow cover: all 966 offsets have at least two matching shadow windows.
- [L] relative links resolve from `docs/research/`.

Minor verifier notes (non-blocking):
- `--mutate` flips every checked claim in every block in one run, so it does not isolate a single block; detection is nevertheless present in all blocks.
- [B]/[C] print only `OK`/`FAIL` (no progress lines), which is clean.

## Merge-cleanliness

Content-clean relative to `origin/optimal-noisy` (`192813b5`): the target branch adds only `docs/research/band-end-anchor-next-506.md` and `docs/research/verify_506_band_end_anchor_next.py`. No overlapping edits; merge/rebase would be mechanical. This audit branch retains those two files alongside the audit note so that the note's relative links resolve.

## Required checks

- `python3 -I docs/research/verify_506_band_end_anchor_next.py`: PASS (`OK`, exit 0).
- `python3 -I docs/research/verify_506_band_end_anchor_next.py --mutate`: expected FAIL (`MUTATE: FAIL`, exit 1).
- `python3 scripts/check-research-docs.py`: PASS (`research documentation integrity checks passed`, exit 0).

## Non-blocking notes

1. The phrase "The three windows have A-runs of lengths 1000, 300 and 200" refers to the three underlying `A`-runs of `S`; the effective `A`-run lengths measured from the shadow-window starts are `998`, `697` and `496` respectively. The exhaustive verifier uses the latter, so the claim and check agree; only the prose could be more explicit. No repair required.
2. The note's recommended next packet asks whether a multi-shadow cover can occur for an XREP-2 candidate head satisfying existence hypotheses. Since the witness's existence test passes (`c(B)=3 >= 1`, `c(A^{999} C)=1`), that part is already answered affirmatively; the genuinely open part is EA certification (and `C_506(L)` membership). No repair required.

## Verdict

PASS. Mathematical claims and proof steps are precise, the finite verifier reproduces all stated counts, scope lock and non-claims are intact, and there is no closure or milestone-completion claim.

## Ledger

- Question: Independent audit of `origin/research/506-s51-bandendanchornext-20261226` (100d3aea), band-end-anchor next obstruction (BEA-OBS).
- Result: PASS. Witness `S = A^{1000} C A^{300} C A^{200} C` (`L=1000`, `h=1503`) has unique run-exit candidate head `U = A^{998} C` with `c(U)=1`, `c(R(U))=3`, and `EA_k(U)` has zero certificates (all 966 offsets occur at least twice). Single-shadow obstruction remains eliminated; multi-shadow covers are possible.
- Epistemic class: [numerical] finite exhaustive check of counts and primitivity; [proved] logical step via Lemma EA-select; [judgement] narrowing interpretation. No closure or milestone claim.
- Assumptions: #506 milestone-2 scope lock (`epsilon=1/20`, primitive circular singleton own-length spectrum fibre, unknown `h >= L >= 2`, common `L`, `n` iid uniform-start oriented reads, estimator gets neither `h` nor `B`, `N_A <= C N^*(B,L,delta)`, worst-case `O(nL)`); band `L < h < 2L`; candidate heads/run-exit form as in XREP-2/R3X.
- Evidence: target note + verifier inspected; verifier `OK` and `--mutate` fail; `python3 scripts/check-research-docs.py` PASS; merge-base/content check against `origin/optimal-noisy`.
- Failed approaches: none (audit packet).
- Recommended next packet: prove or refute that an alternative affordable test (or a different proposer row) handles the multi-shadow cover for XREP-2 candidate heads in the band, or exhibit such a handling; keep as a small audited note with a finite verifier. Also settle `C_506(L)` membership for BEA-OBS.
- Branch/commit: `research/506-s51-bandendanchornextaudit-20261226` (this commit).
