# Audit: `B = L` balanced full-profile polarization (exactly `epsilon = 1/20`)

Status: **independent audit note (research-doc check; verifier rerun + independent composition/DP checks). Not Lean-checked. No milestone 2 closure claim.** Session 51, 2026-12-29, branch `audit/506-s51-blbalanced-fullprofile-polar` (based on `origin/optimal-noisy`). Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

Target packet:
- [bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md)
- [verify_506_bl_balanced_fullprofile_polar.py](verify_506_bl_balanced_fullprofile_polar.py)

## Verdict

**FAIL (repairable; no closure claim added).** The core full-profile polarization sandwich (Lemma 1: upper bound `Phi`, lower bound Jensen) is mathematically correct, matches the imported profile-sum identity, and is consistent with the referenced notes. The verifier's core arithmetic ([A]-[C]) is non-vacuous and passes. However, the packet's candidate regime includes profiles with `e1 = 1`, which are **infeasible** for balanced equal-composition pairs: a single Hamming mismatch between two equal-composition words would require the mismatched letters to be equal, a contradiction. Therefore the `(1,*)` rows of the consequence table (including the "forced non-SEP* `(1,1)`" claim) are vacuous in the balanced setting, and the net conclusion overstates what the bound forces. The actual feasible (e1 >= 2) table is smaller and should be recomputed.

## Checklist

1. **Full-profile polarization lemma mathematically correct and consistent with referenced notes?** **PARTIAL.**
   - The upper bound is correct. The far terms `e_(3),...,e_(L)` lie in `[e2,L]`, sum to `M = 3L^2/4 - e1 - e2` (profile-sum identity, [bl-logclose-profile-506.md](bl-logclose-profile-506.md)), and `f^x` is convex. Maximizing a convex function over an integer box with fixed sum occurs at the most polarized vector; the displayed `k,rem` formula matches an independent DP check for `L=8,12` over all feasible `(e1,e2)` (0 mismatches) and for `L=12,16` over the Lemma-S candidate range.
   - The lower bound is correct: Jensen on the `L-2` far terms gives `sum f^{x_i} >= (L-2) f^{M/(L-2)}`.
   - Constants/imported facts are consistent: `f=(sqrt(57)+1)/30`, `ln(1/f) in [1.255,1.256]`, `Q=L^2/4`, `sum e_rho=3L^2/4`, and `d_log/d2_log` identities hold (verifier [A]).
   - **R-BBFP-1 (infeasible `e1=1` regime).** For a balanced equal-composition pair, `S` and any rotation of `g` have identical character counts. If a rotation of `g` differed from `S` in exactly one position, the two words would agree in the other `L-1` positions, forcing the mismatched letters to be equal, a contradiction. Hence `e_rho != 1` for every `rho`, and in particular `e1 = d(g,S) >= 2`. The packet's candidate loops start at `e1=1` and its consequence table lists `(1,1),(1,2),(1,3),(1,4),...` as uncertified; these rows are vacuous for the balanced setting and must be removed.
   - **R-BBFP-2 (vacuous forced non-SEP* case).** The packet claims that `(e1,e2)=(1,1)` is "forced non-SEP*" because the Jensen lower bound is `≈0.570 > 0.40`. Since no balanced equal-composition pair has `e1=1` (R-BBFP-1), this forced case never occurs. The lower-bound inequality itself is valid, but it gives no feasible forced non-SEP* profile. The lower bound for the first feasible case `(2,2)` is `≈0.162 < 0.40`, so it does not force non-SEP*.
   - Consistency with [bl-balanced-ce2-506.md](bl-balanced-ce2-506.md) and [bl-balanced-orbit-polar-506.md](bl-balanced-orbit-polar-506.md) is otherwise fine: the full-profile bound is a separate (stronger, full-sum) certificate and does not conflict with C-e2 or the orbit deficit.

2. **Sufficient conditions/obstructions clearly labeled?** **PARTIAL.** The SEP*-certification direction (`upper bound <= 0.40 => beta <= 0.40`) is correctly labeled and valid. But the obstruction/forced table overcounts the balanced regime by including infeasible `e1=1` profiles, and the "Net effect" sentence "profiles whose two closest alignments are extremely close (`e1,e2 <= 2`, plus a few slightly larger values for very large `L`)" is inaccurate for the feasible regime (see R-BBFP-3).

3. **Verifier run and non-vacuous?** **PASS with caveat.** `python3 -I docs/research/verify_506_bl_balanced_fullprofile_polar.py` prints `OK: 22912 checks`; `--mutate` prints `MUTATION FAIL` and exits 1. The core checks ([A] constants, [B] `Phi` vs brute force for `L=4,8`, [C] beta sandwich on sampled/exhaustive balanced pairs) are non-vacuous. Caveat: the [D] consequence table loops `e1` from 1 and therefore prints infeasible `(1,*)` rows; it should start at 2. The [C] sampled pairs never exhibit `e1=1`, so the sandwich checks themselves are unaffected.

4. **No closure claim / no scope drift?** **PASS.** The note explicitly disclaims closure of BAL-BL-SEP, Family I, milestone 2, general lower bounds, and Lean-checked statements. Scope remains exactly `epsilon=1/20`, balanced equal-composition `B=L` primitive pairs.

5. **`python3 scripts/check-research-docs.py` passes?** **PASS.** `research documentation integrity checks passed`.

## Repairs

- **R-BBFP-1 (required):** In both the note and the verifier, enforce the balanced equal-composition fact `e1 = d(g,S) >= 2` (one-mismatch composition argument above). Start the [D] loops at `e1 = 2` and remove all `(1,*)` rows from the certified/uncertified tables.
- **R-BBFP-2 (required):** Remove the "forced non-SEP* `(1,1)`" claim. No balanced equal-composition pair has `e1=1`; the lower bound is valid but never applies to a feasible profile. State that the lower bound does not force any feasible balanced profile to be non-SEP* (the first feasible case `(2,2)` has lower bound `≈0.162 < 0.40`).
- **R-BBFP-3 (required):** Recompute the net consequence table for feasible `e1>=2`. Independent check gives:
  - `L <= 16`: no feasible uncertified pairs (all balanced pairs in the Lemma-S regime are certified SEP* by the full-profile upper bound).
  - `L >= 20`: `(2,2)` remains uncertified (upper bound `0.4061` at `L=20`, growing with `L`).
  - `L >= 60`: `(2,3)` also remains.
  - `L >= 80`: `(3,3)` also remains.
  - (and further small pairs only for very large `L`, e.g. `(2,4)` at `L>=200`).
  Update the "Certified-SEP* cases" and "Net effect" wording accordingly; drop the inaccurate "e1,e2 <= 2" / "all with e1,e2 <= 3" phrases.
- **R-BBFP-4 (minor):** In the verifier, add an explicit balanced-pair check or comment that `e1>=2` for equal-composition pairs, and make the [D] printout reflect only feasible rows. Optionally add a small exhaustive check for `L=8` confirming no balanced pair has `e1=1` or `e1=e2=1`.
- **R-BBFP-5 (minor):** Keep the core sandwich, `Phi` formula, Jensen bound, and mutation check unchanged; they are correct.

## Evidence

- `python3 -I docs/research/verify_506_bl_balanced_fullprofile_polar.py` -> `OK: 22912 checks`
- `python3 -I docs/research/verify_506_bl_balanced_fullprofile_polar.py --mutate` -> `MUTATION FAIL` (exit 1)
- `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`
- Independent DP check: `Phi` formula equals brute-force maximum over far-profiles for all feasible `(e1,e2)` at `L=8,12` (0 mismatches); and for all Lemma-S candidate `(e1,e2)` at `L=12,16`.
- Independent composition check: exhaustive scan of balanced primitive pairs for `L=8` found 0 pairs with `e1=1` or `e1=e2=1`; 200k-sample scans for `L=12,16,20` found 0 such pairs.
- Independent corrected table computed by restricting to `e1>=2` (listed in R-BBFP-3).

## Ledger

**Question:** Is the `B = L` balanced full-profile polarization packet mathematically correct, non-vacuously checked, and correctly scoped?

**Result:** The full-profile polarization sandwich (upper bound via polarized maximum `Phi`, lower bound via Jensen) is correct and consistent with the imported profile-sum identity and orbit/profile notes. However, the packet's consequence table and "forced non-SEP*" claim rely on `e1=1` profiles, which are infeasible for balanced equal-composition pairs because a single Hamming mismatch cannot preserve character counts. After restricting to the feasible regime `e1>=2`, the corrected table is smaller: no uncertified feasible pairs for `L<=16`, and only `(2,2)` (plus `(2,3)`,`(3,3)` for larger `L`) remain. The verifier's core checks pass; its [D] table must be restricted to `e1>=2`.

**Epistemic class:** audit (mathematical re-derivation + independent DP/composition checks + verifier rerun). Not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon=1/20`; balanced equal-composition `B=L` primitive pairs (`4|L`, `Q=L^2/4`, `sum e_rho=3L^2/4`); imported profile/orbit facts as cited.

**Evidence:** verifier `OK: 22912 checks` / `--mutate` fail; `check-research-docs` pass; DP and composition sanity checks above.

**Failed approaches:** none (audit only).

**Recommended next packet:** apply R-BBFP-1..R-BBFP-4, then focus on the first genuinely feasible remaining case `(2,2)` (first appears at `L=20`): determine whether a balanced primitive pair with `e1=e2=2` actually exists and, if so, whether it is non-SEP*; combine with orbit/near-period constraints (`D>=2`, `D_g(delta) <= e1+e2`) and primitivity to decide BAL-BL-SEP for the feasible regime.

**Branch:** `audit/506-s51-blbalanced-fullprofile-polar`
**Commit:** (this commit)