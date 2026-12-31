# Audit: min-gap obstruction for exact `h=L` spread near-periodic reads (#506, milestone 2)

**Date:** 2026-12-31
**Audit target:** commit `0bb81c0f4` (`Add min-gap obstruction note+verifier for h=L spread near-periodic (#506 M2)`) in `/mnt/slow-drive/workspace/assemblyp1-session51-20261223/spread_nearperiodic_followup4_506`, files `docs/research/spreadnearperiodic5-mingap-obstruction-506.md` and `docs/research/verify_506_spreadnearperiodic5_mingap.py`.
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2 only; exactly `epsilon = 1/20`; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; estimator receives neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)`). No closure claim, no leaf-label change, no theorem, no lower bound, no `O(L)` all-lag algorithm.

## 0. Verdict

**PASS with non-blocking caveats R-MINGAP-A1,A2 (defensible; no M2 closure).** The core claims MG-1..MG-4 are mathematically defensible in the intended regime: the min-gap/first-nonzero-lag identity is correct, the pigeonhole cap is correct, and the deterministic noise-saturation implication is correct once the trivial `Z>=2` precondition (already explicit in MG-2) is carried into MG-3 (for all relevant `L>20`, `Z>=L/20` implies `Z>=2`; the literal MG-3 text omits `Z>=2` and is false only at the tiny edge case `L=20,Z=1`, which is outside the `d0>20` obstruction regime). The note keeps Chernoff typicality as [judgement] rather than a proved probabilistic claim. Scope hygiene is good (no closure/lower-bound/all-lag algorithm claim; ALL-C left open).

## 1. Checks performed

- Confirmed target commit identity/content in the source worktree: `0bb81c0f4`, two added files only.
- Read the full note and full verifier.
- Re-derived MG-1: consecutive circular gap of size `d` implies `N(d)>0`; conversely `N(d)>0` gives a pair at distance `d` and a non-larger consecutive gap, hence `g_min = d_first` when `Z>=2`. One-pass scan is O(L). Correct.
- Re-derived MG-2: positive integer gaps sum to `L`, so minimum <= `L/Z`. Correct.
- Re-derived MG-3 formula: `E[Z] = (L-f)*1/20 + f*19/20 = L/20 + 9f/10 >= L/20`. Correct. Deterministic cap: for integer `Z >= L/20`, `g_min <= floor(L/Z) <= floor(L/ceil(L/20)) <= 20`. Correct.
- Checked MG-4 scope: answers smallest present lag, not whether a prescribed `d0` is present; does not contradict ALL-2/ALL-3. Correct.
- Checked the "typicality" is labeled [judgement] and Chernoff is not re-proved. Correct.
- Ran original verifier and `--mutate` in source worktree.
- Ran independent audit verifier (this note's companion) and its `--mutate`.
- Ran `python3 scripts/check-research-docs.py`.

## 2. Claim audit

| Claim | Result | Notes |
| --- | --- | --- |
| MG-1 O(L) one-pass + `g_min == d_first` | PASS | Exhaustively checked by original verifier for `L<=10` and structured cases; identity is elementary. |
| MG-2 pigeonhole cap + gap sum | PASS | Exhaustively checked for `L<=10`; algebraic. |
| MG-3 `E[Z]=L/20+9f/10 >= L/20` | PASS | Exact rational check in verifier. |
| MG-3 deterministic cap `Z>=L/20 => g_min<=20` | PASS with caveat (R-MINGAP-A2) | Algebraically `Z>=2 and Z>=L/20 => g_min <= floor(L/Z) <= 20`. The note omits `Z>=2` in MG-3 text; literal edge case `L=20,Z=1` has undefined/infinite g_min. Harmless for the `d0>20` obstruction regime (requires `L>d0>20`, hence `ceil(L/20)>=2`). |
| MG-3 Chernoff typicality | PASS as judgement | Explicitly marked [judgement], not proved. |
| MG-4 first-nonzero scan = g_min; cannot identify `d0>20` on high-Z event | PASS | Logical consequence of MG-1..MG-3. |
| Scope hygiene / no closure | PASS | States no lower bound, no `O(L)` all-lag algorithm, no M2 closure; ALL-C remains open. |
| Verifier `--mutate` exits 1 | PASS | Confirmed in source worktree (exit 1). |

## 3. Non-blocking issues

- **R-MINGAP-A1 (wording, non-blocking):** The remark "The full gap multiset / run-length encoding of `z` is computable in `O(L)` and determines `z` up to rotation; since `N(d)` is rotation-invariant, the gap multiset determines all `N(d)`" conflates the ordered gap sequence (run-length encoding) with the unordered gap multiset. The ordered circular gap sequence determines `z` up to rotation and hence determines all `N(d)`. The unordered gap multiset does not: e.g. `L=6`, positions `0,1,2,4` (gaps `1,1,2,2`) and `0,1,3,4` (gaps `1,2,1,2`) have the same gap multiset but different `N(d)` profiles (`[2,3,2,3,2]` vs `[2,2,4,2,2]`). This does not affect MG-1..MG-4 or the obstruction conclusion; the intended point (computing all `N(d)` from gap information is the obstructed all-lag computation) remains a judgement remark and ALL-C remains open.
- **R-MINGAP-A2 (edge-case wording, non-blocking):** MG-3 states "On every realization with `Z >= L/20`, `g_min(z) <= 20`" but MG-2's cap requires `Z>=2`. For `L=20, Z=1` the literal condition holds while `g_min` is undefined/infinite. The intended statement is `Z>=2 and Z>=L/20 => g_min <= floor(L/Z) <= 20`, which holds and covers every case relevant to the obstruction (`d0>20` implies `L>20`, hence `ceil(L/20)>=2`).

## 4. Evidence

- Source verifier: `python3 -I docs/research/verify_506_spreadnearperiodic5_mingap.py` in target worktree -> PASS (`OK: all spreadnearperiodic5-mingap checks passed`, exit 0).
- Source verifier mutation: `python3 -I docs/research/verify_506_spreadnearperiodic5_mingap.py --mutate` in target worktree -> exit 1 with errors for [A]..[E].
- Audit verifier: `python3 -I docs/research/verify_506_spreadnearperiodic5_mingap_audit.py` -> PASS.
- Audit verifier mutation: `python3 -I docs/research/verify_506_spreadnearperiodic5_mingap_audit.py --mutate` -> exit 1.
- `python3 scripts/check-research-docs.py` -> PASS (`research documentation integrity checks passed`).

## 5. Residual risks / out of scope

- No Chernoff bound is proved here (correctly labeled judgement).
- The note does not rule out a non-min-gap cheap statistic; it only rules out min-gap / first-nonzero-lag as a `d0>20` identifier on high-`Z` realizations.
- ALL-C and any lower bound remain open (as stated).
- The original verifier's mutation mode is a forced-flag mutation, not a semantic/source mutation; this is weaker than ideal but satisfies the exit-code convention.
- R-MINGAP-A2 is a statement-precision edge case; it does not rescue min-gap as a `d0>20` detector.
