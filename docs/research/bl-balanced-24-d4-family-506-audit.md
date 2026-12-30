# Audit: balanced `(2,4)` `D=4` `(2,2,4)` family at `L >= 196` (exactly `epsilon = 1/20`)

Status: **independent audit note (PASS with minor repairs).**
Session 51 audit, 2026-12-30, branch
`research/506-s51-bl-balanced-24-d4-family-audit-20261229`, based on
`research/506-s51-bl-balanced-24-d4-family-20261229` (commit
`8694e5ac42c220b533e8fe9df88365e64d2e71a9`), which is based on
`origin/optimal-noisy`.

Audited target:
- [bl-balanced-24-d4-family-506.md](bl-balanced-24-d4-family-506.md)
- [verify_506_bl_balanced_24_d4_family.py](verify_506_bl_balanced_24_d4_family.py)

Scope lock (unchanged):
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506, milestone 2 only). Exactly `epsilon = 1/20` symmetric
substitution; primitive circular singleton own-length `L`-spectrum fibre
truths of unknown length `h >= L >= 2`; branching allowed; `n` iid
uniform-start oriented reads of common length `L`; estimator gets neither
`h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including
preprocessing and output. No other noise rates, no fixed-`L` extension,
no general lower bound, no milestone completion claim.

## Commands run

- `python3 -I docs/research/verify_506_bl_balanced_24_d4_family.py`
  -> `TOTAL=3596 / FAILS=0 / OK` (exit 0).
- `python3 -I docs/research/verify_506_bl_balanced_24_d4_family.py --mutate`
  -> `MUTATION FAIL (1 bad cases): - MUT: (2,2,4) beta limit should cross 0.40 (false)` (exit 1).
- `python3 scripts/check-research-docs.py`
  -> `research documentation integrity checks passed` (exit 0).

## Checklist

| # | Check | Result | Notes |
|---|---|---|---|
| 1 | Setup / commit identity | PASS | `git fetch` obtained target branch; `FETCH_HEAD` = `8694e5ac42c220b533e8fe9df88365e64d2e71a9`; audit branch created from `FETCH_HEAD`. |
| 2 | Scope lock (`epsilon=1/20` only) | PASS | Note states scope lock and exactly `epsilon = 1/20` repeatedly; no other noise rates; `B=L`, `4|L`, balanced equal-composition, primitive singleton own-length `L`-spectrum fibre, unknown length `h>=L>=2` context is present. |
| 3 | No closure / no milestone-completion / no general-lower-bound claim | PASS | Explicit: "no non-`SEP*` witness; no closure claim" in status; §4 states no non-`SEP*` witness, no proof balanced `(2,4)` non-`SEP*` pair absent, no profile-formula proof for all `m`, no `(1,1,5)/(0,0,6)` impossibility claim, no `(2,2,4)`-absent-on-`g_m` claim, no closure of BAL-BL-SEP/O1/O2/O3/C-e2/milestone 2, no general lower bound, no other noise rates, no Lean-checked statement. |
| 4 | O1 / `L_cp` caveat | PASS with repair | O1/O2/O3 are named as not closed in §4 and the recommended next packet ends with "keep O1/`L_cp` and non-closure explicit". However §4 has no explicit `L_cp` / residual-membership / cheap-phase caveat sentence (same pattern as family2 audit R-03). See R-01. |
| 5 | Construction definition | PASS | `B_m = A^m C^m G^m T^m`, `S^{(2,2,4)}_m = swap(B_m,0,2m)` (0-based, `A_0 <-> G_0`) matches verifier (`block_base`, `swap_at(g,0,2*m)`). Balancedness and `mm=2` follow from the transposition of different letters. |
| 6 | `D(B_m,L-1)=4` / boundary positions | PASS | `rot_{L-1}(B_m)[p]=B_m[p-1 mod L]` mismatches exactly at block starts `{0,m,2m,3m}`. Verifier checks `D(B_m,1)=D(B_m,L-1)=4` and boundary position sets for representative `m` including `49,50`. |
| 7 | `(2,4)` realization (`(k,s,D)=(2,2,4)`, `delta=L-1`) | PASS | Manual check: `M_1={0,2m}`, `M_2={0,m,2m,3m}`, `e1=2,e2=4`, `k=2`, `s=2` (`A!=T` at 0, `G!=C` at 2m), `D_{B_m}(L-1)=4=e1+e2-2k+s`. Matches the l196-struct identity. Verifier checks all four symmetric members for representative `m` including `49,50`. |
| 8 | Symmetric members (`delta=1` and `delta=L-1`) | PASS | The four opposite-block boundary swaps are the natural A<->G / C<->T boundary transpositions at the two D=1/D=L-1 boundaries. Manual spot check of `(m-1,3m-1,1)` confirms `M_2={m-1,2m-1,3m-1,4m-1}`, `(k,s)=(2,2)`. Verifier checks all four for representative `m`. |
| 9 | Profile formula / sum / beta | PASS | Formula `(2,4,...,4m-4,(4m-2)^{m+1},(4m)^{m+1})` has sum `(2m-2)(2m-1)+(m+1)(8m-2)=12m^2=3L^2/4`. Beta `sum_{k=1}^{2m-2} f^{2k} + (m+1)f^{4m-2} + (m+1)f^{4m} -> f^2/(1-f^2)=0.08840203119848201... < 0.40`. Local recomputation: `m=5` diff `8.31e-10 < 1e-9`, `m>=10` indistinguishable at double precision; limit matches. Verifier checks exact shape/sum/beta for `m=5..30,40,49,50,60,80,100,120`. Note correctly labels formula as finite-checked, not proved for all `m`. |
| 10 | `Phi` / first-uncertified boundary | PASS | Verifier confirms `U_24(192)=0.39787735586995354 <= 0.40`, `U_24(196)=0.4044743454859817 > 0.40`, `U_24(200)=0.4110713351020099 > 0.40`, `ln(1/f) in [1.255,1.256]`. Matches imported full-profile-polar / l200-search values. |
| 11 | Exhaustive `B_m` swap scan claim | PASS (with observation) | Verifier exhaustively scans different-letter transposition swaps of `B_m` for `m=5,10,20,30` and confirms every `(2,4)` hit is D=4-only with rows `(1,0,4)` or `(2,2,4)`, exactly 4 `(2,2,4)` hits at the four symmetric positions with the expected beta, and no `(1,1,5)/(0,0,6)`. Independent recomputation confirms the same and shows max beta over all `(2,4)` swap hits is `0.0945034520953945...` (family2 boundary-swap value), larger than the `(2,2,4)` value `0.088402...`. The verifier does not explicitly assert this max-beta comparison (R-02). |
| 12 | `g_m` cross-check | PASS | Verifier scans `g_m` for `m=10,20,30,49` and finds no `(2,2,4)` transposition-swap `(2,4)` hit. Note scopes this as finite observation, not a general absence proof. |
| 13 | Verifier integrity / mutation | PASS | Stdlib-only deterministic verifier; mutation supported and fails (mutates the beta-limit-vs-0.40 direction). Mutation is narrow but catches the threshold-direction error. |
| 14 | Research-doc integrity | PASS | `python3 scripts/check-research-docs.py` passed. |

## Independent spot checks

- Recomputed the `(2,2,4)` alignment identity by hand: `M_1={0,2m}`, `M_2={0,m,2m,3m}`, `k=2`, `s=2`, `D=4=2+4-4+2`.
- Recomputed the `delta=1` symmetric member `(m-1,3m-1,1)`: `M_2={m-1,2m-1,3m-1,4m-1}`, `k=2`, `s=2`.
- Recomputed profile sum `(2m-2)(2m-1)+(m+1)(8m-2)=12m^2=3L^2/4`.
- Recomputed beta values/limit: `m=5` -> `0.088402032029...` (diff `8.31e-10`), `m=10,49` -> double-precision limit `0.08840203119848201...`.
- Recomputed exhaustive `B_m` swap scans for `m=5,10,20,30`: 32/72/152/232 `(2,4)` hits respectively; max beta `0.0945034520953945...` (family2 boundary-swap class), `(2,2,4)` class beta `0.088402031198...`.

## Repairs

- **R-01 (minor prose/caveat, not applied):** §4 names O1/O2/O3 as not closed
  but does not explicitly mention `L_cp` / residual-menu / cheap-phase
  separation. The recommended next packet already says "keep O1/`L_cp` and
  non-closure explicit", so the intent is present; add an explicit `L_cp`
  caveat sentence in §4 for auditability (same pattern as family2 audit R-03).

- **R-02 (minor verifier-coverage gap, not applied):** the note claims "The
  maximum beta over all `(2,4)` swap hits on `B_m` is the `(1,0,4)`
  boundary-swap value (family2), not the `(2,2,4)` value" (§3 / ledger), but
  the verifier does not assert this max-over-all-hits property directly; it
  only checks row classes and the `(2,2,4)` formula. Independent recomputation
  confirms the claim for `m=5,10,20,30`. Consider adding an explicit max-beta
  assertion in [E] if the verifier is touched again.

- **R-03 (minor wording, not applied):** §1 says "For `m>=3` it is primitive
  and not a rotation of `B_m` (verified for representative `m`, including
  `49,50`)". The parenthetical scopes the evidence, but the sentence reads as
  a general claim. Suggest "balanced by construction; for the checked `m>=3`
  (including `49,50`) it is primitive and not a rotation of `B_m` (verifier)".

No mathematical repair required.

## Verdict

**PASS with minor repairs (R-01..R-03).**

The audited note is a bounded, correctly scoped explicit-family result: it
realizes the balanced `(2,4)` `D=4` row `(2,2,4)` by the opposite-block
boundary swap on `B_m`, gives a finite-checked profile/beta formula with limit
`f^2/(1-f^2)=0.088402... < 0.40` (SEP*), and reports finite D=4-row
swap-scan observations. The verifier supports the stated finite claims; the
mutation check fails as expected; scope lock `epsilon=1/20` is respected; no
closure/nonexistence/milestone/general-lower-bound claim is made.

## Ledger

- **Question:** Independently audit
  `research/506-s51-bl-balanced-24-d4-family-20261229` at
  `8694e5ac42c220b533e8fe9df88365e64d2e71a9` (balanced `(2,4)` D=4
  `(2,2,4)` family note + verifier).
- **Result:** PASS with minor repairs (R-01..R-03). The construction,
  `(2,2,4)` realization identity, finite-checked profile/beta formula, bounded
  swap-scan row-coverage claims, and cross-base `g_m` observation are
  supported by the verifier and independent recomputation. No non-`SEP*`
  witness or closure claim is made.
- **Epistemic class:** audit of a finite-checked construction/family note +
  deterministic verifier run + local algebraic/arithmetic recomputation. Not
  Lean-checked.
- **Assumptions:** scope lock in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
  exactly `epsilon=1/20`; `B=L>=4`, `4|L`; balanced equal-composition
  primitive singleton own-length `L`-spectrum fibre truths; imported
  D-window/floor/Phi/profile facts as cited by the target note.
- **Evidence:** `python3 -I docs/research/verify_506_bl_balanced_24_d4_family.py`
  -> `TOTAL=3596 / FAILS=0 / OK`; `python3 -I docs/research/verify_506_bl_balanced_24_d4_family.py --mutate`
  -> expected mutation failure (exit 1);
  `python3 scripts/check-research-docs.py` -> pass; independent hand/`python3`
  checks for the `(k,s,D)` identity, symmetric member, profile sum, beta
  limit/value, and exhaustive `B_m` max-beta scan.
- **Failed approaches:** None needed; no mathematical repair identified. Minor
  caveat/prose/verifier-coverage issues recorded as R-01..R-03.
- **Recommended next packet:** if this front continues, follow the note's next
  packet: either prove/characterize the `(2,2,4)` profile formula on 4-block
  bases, or target `(1,1,5)` / `(0,0,6)` realizations (D=5/6 rows) on
  non-block / non-swap candidates under full-profile and orbit/deficit
  constraints; keep O1/`L_cp` and non-closure explicit.
- **Branch:** `research/506-s51-bl-balanced-24-d4-family-audit-20261229`
- **Commit:** (this commit)
