# Audit: sepgen per-comparison constant table hygiene (proofhygiene4, #506 M2)

Status: independent audit note (no theorem/closure claim). 2026-12-27.
Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(milestone 2 only, exactly `epsilon = 1/20`, primitive circular singleton
own-length `L`-spectrum fibre, unknown `h >= L >= 2`, common read length `L`,
`n` iid uniform-start oriented reads, estimator gets neither `h` nor `B`,
target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1`).

## Target

- Branch: `origin/research/506-s51-proofhygiene4-20261226`
- Commit: `c7206c38b6238d404abca3bfbbf2fe41fba6294a` ("Add sepgen per-comparison constant table hygiene note (#506 M2)")
- Files changed vs `origin/optimal-noisy` (`f91c8183`): only
  - `docs/research/506-proof-hygiene-sepgen-constants-506.md`
  - `docs/research/verify_506_proof_hygiene_sepgen_constants.py`
- Merge base check: `git merge-base --is-ancestor origin/optimal-noisy origin/research/506-s51-proofhygiene4-20261226` => ancestor (merge-clean, no divergence).

## Inputs read

- `docs/research/joint-input-linear-goal-506.md` (scope lock).
- `HANDOVER.md` requested by packet: **not present** in working tree, not present on target branch, and no `docs/research/HANDOVER*` file found on `origin/optimal-noisy`/target branch. Audit proceeded from the packet text and the scope lock.
- Target note and verifier (from target branch).
- Source note: `docs/research/separated-alignment-506.md` (the sepgen source being transcribed).
- Merged row-constants/proof-hygiene context on `origin/optimal-noisy`: `docs/research/row-constants-506.md`, `docs/research/row-constants-506-audit.md`, `docs/research/row-constants-506-repair-audit.md`, `docs/research/row-constants-506-merge-prep.md`, `docs/research/paper-section8-row-constants-506-audit.md`.

## Checklist

1. **Hygiene gap stated precisely.** PASS. The note states the gap as prose-stated per-comparison/per-group constants in `separated-alignment-506.md` §1/§2 and supplies a row-by-row table + finite arithmetic verifier. It explicitly says "No mathematical claim is changed by this note" and "does not change any bound, proof, or scope."
2. **Constants/tables checkable.** PASS. Rows F1-F13 (§1 full-length) and N1-N9 (§2 near-full) give formulas/values and usage. Spot-check against `separated-alignment-506.md` confirms transcription fidelity: channel/`p0`/`lambda` (F1-F3), mean gap and Hoeffding exponent `exp(-lambda^4*D(S)^2/(2L))` (F4-F6), margin `32*(14/15)^4 = 1229312/50625 >= 24` (F7), under (1) exponent `>=24*b` and per-comparison `<= L*2^(-24*b)` (F8), group alignment `<=32*L^(-22)` (F9), consensus `exp(-(81/200)*m)<=2^(-12*b)` / union `<=L^(-11)` (F10-F11), total `<=1/(16*L^2)` (F12), amplification (F13); near-full overlap `V>=h-2k>2h/3` (N1), wrong-placement mean gap with `V<=h` denominator caveat (N2), Hoeffding `<=exp(-lambda^4*(D-2k)^2/(3h))` (N3), under (A) `<=h*2^(-24*b_h)` (N4), group/alignment/consensus/total/guard (N5-N9) all match the source's stated formulas.
3. **No new theorem/closure claim.** PASS. Note states "No closure claim for milestone 2" (header and non-claims), "No new theorem, no new lower bound, no selector claim", and classifies only the arithmetic identities/inequalities as [proved] by the verifier while keeping probabilistic statements as those of the audited source note. No algorithm/selector/lower-bound/closure language added.
4. **Scope lock intact.** PASS. Note repeats the full #506 M2 scope lock (epsilon=1/20, primitive circular singleton own-length `L`-spectrum fibre, unknown `h>=L>=2`, common `L`, `n` iid uniform-start oriented reads, estimator gets neither `h` nor `B`, `N_A <= C N*(B,L,delta)` uniformly in `B>=L`, `0<delta<=1/8`, worst-case word-RAM `O(nL)`, no closure claim). No other noise rates, no fixed-L-only claim, no relaxation.
5. **Verifiers pass.** PASS (run in isolated temp copy containing the target note/verifier + required deps `separated-alignment-506.md`, `joint-input-linear-goal-506.md`).
   - `python3 -I docs/research/verify_506_proof_hygiene_sepgen_constants.py` => `OK: sepgen per-comparison constant table checks passed` (exit 0).
   - `python3 -I docs/research/verify_506_proof_hygiene_sepgen_constants.py --mutate` => `MUTATION FAIL: wrong sepgen constant/margin rejected` (exit 1), as documented.
   - `python3 scripts/check-research-docs.py` (run in a detached worktree at `c7206c38`) => `research documentation integrity checks passed` (exit 0).
6. **Merge-clean vs `origin/optimal-noisy`.** PASS. Target commit is based on `origin/optimal-noisy` (`f91c8183` ancestor); diff is exactly the two new files.

## Verifier coverage note (non-blocking)

The verifier checks the cited channel identities, Hoeffding algebra identities, exponent margin (including the integer certificate), F1-F13/F8-F13 inequalities over `L,h in 2..256` and selected `t`, near-full overlap/guard arithmetic, and three mutation cases (wrong margin `>=25`, true margin `24`, absurdly tight near-full bound). It does not mechanically parse the markdown table rows; it re-derives the arithmetic constraints named by the note and confirms required source strings exist. This is adequate for the stated "arithmetic only (no probabilistic simulation, no closure claim)" hygiene purpose. No blocking gap found.

## Verdict

**PASS/PASS** (no repairs needed).

- Hygiene gap precisely stated: yes.
- Constants/tables checkable and source-faithful: yes.
- No new theorem/closure claim: yes.
- Scope lock intact: yes.
- Verifiers pass (`--mutate` supported and fails as expected): yes.
- Merge-clean vs `origin/optimal-noisy`: yes.

## Ledger

- Question: Is `c7206c38` (sepgen per-comparison constant table hygiene, #506 M2) a precise, checkable, scope-locked hygiene note with no new theorem/closure claim, and do its verifiers pass?
- Result: PASS/PASS. The note is a faithful row-table transcription of `separated-alignment-506.md` §1/§2 constants with a passing arithmetic verifier and mutation check; merge-clean on `origin/optimal-noisy`.
- Epistemic class: audit record. [proved] only for the verifier-checked arithmetic identities/inequalities named by the note/verifier; [audited] for source-transcription fidelity by spot-check. No new mathematical theorem and no closure claim.
- Assumptions: #506 M2 scope lock; correctness of the source `separated-alignment-506.md` statements as already-audited upstream (this audit checks transcription/hygiene, not the probabilistic proof).
- Evidence: commands above (`verify_506_proof_hygiene_sepgen_constants.py`, `--mutate`, `check-research-docs.py` on detached worktree at target commit, merge-base ancestor check, diff name-only, source/note spot-check).
- Failed approaches: none (audit-only packet).
- Recommended next packet: substantive #506 M2 frontier per HANDOVER/scope (BAL/TWO meter closure attempts or spread-case obstruction), or another sepgen-adjacent hygiene row-table only if a concrete implicit constant cluster remains.
- Branch and commit: `research/506-s51-proofhygiene4audit-20261226`, based on `origin/optimal-noisy` (audit commit recorded by git after commit).
