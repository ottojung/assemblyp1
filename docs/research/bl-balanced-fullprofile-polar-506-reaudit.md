# Re-audit: `B = L` balanced full-profile polarization (exactly `epsilon = 1/20`)

Status: **independent re-audit note (research-doc check; verifier rerun + independent
feasibility/threshold checks). Not Lean-checked. No milestone 2 closure claim.**
Session 51, 2026-12-29, branch `research/506-s51-reaudit-bl-balanced-fullprofile-polar-s52`
(based on `origin/optimal-noisy` @ `dbab2783`). Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

Target packet (repaired):
- [bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md)
- [verify_506_bl_balanced_fullprofile_polar.py](verify_506_bl_balanced_fullprofile_polar.py)

Prior audit (FAIL): `origin/audit/506-s51-blbalanced-fullprofile-polar` @ `e7c73c4c`
(`bl-balanced-fullprofile-polar-506-audit.md`), repairs R-BBFP-1..R-BBFP-5.
Target repair: `origin/packet-506-bl-balanced-fullprofile-polar-repair-s51` @ `4b79b5b5`.

## Verdict

**PASS (R-BBFP-1..R-BBFP-5 applied correctly).** The repaired packet enforces
`e1 >= 2` for balanced equal-composition pairs, removes the infeasible `(1,*)`
rows and the vacuous forced non-SEP* `(1,1)` claim, recomputes the feasible
consequence table, retains the core polarization sandwich and mutation check,
and adds the exhaustive `L=8` composition check. The verifier is non-vacuous
(`OK: 22909 checks`; `--mutate` fails). `scripts/check-research-docs.py` passes.
One minor, non-blocking wording refinement remains (R-BBFP-6).

## Checklist

1. **R-BBFP-1..R-BBFP-5 applied correctly?** **PASS.**
   - R-BBFP-1 (infeasible `e1=1`): note adds the balanced composition argument
     (`e1 = d(g,S) >= 2`); verifier `[D]` loops start at `e1=2`; verifier `[C]`
     adds exhaustive `L=8` check that no balanced pair has `e1=1` (and none has
     `e1=e2=1`). All `(1,*)` rows removed from the consequence table.
   - R-BBFP-2 (vacuous forced non-SEP* `(1,1)`): removed. Note states the lower
     bound forces no feasible balanced profile to be non-SEP* (first feasible
     case `(2,2)` has lower bound `≈0.162 < 0.40`); verifier no longer asserts
     `(1,1)` forced. Inequality (2) itself unchanged.
   - R-BBFP-3 (feasible table recomputed): note's table is
     `L <= 16`: no feasible uncertified pairs;
     `L >= 20`: `(2,2)`;
     `L >= 60`: `(2,3)`;
     `L >= 80`: `(3,3)` (see R-BBFP-6; minimal first appearance is `L = 72`);
     very large `L`: further small pairs, e.g. `(2,4)` from `L = 196`
     (note currently writes `L >= 200`). Independent recomputation over all
     `4 | L` up to `2000` confirms the first-appearance thresholds
     `(2,2)=20, (2,3)=60, (3,3)=72, (2,4)=196, (3,4)=232, (4,4)=240, ...`.
   - R-BBFP-4 (explicit balanced-pair check): verifier adds the exhaustive
     `L=8` composition check (`bad_e1 == 0`, `bad_11 == 0`) and documents it.
   - R-BBFP-5 (core unchanged): `Phi` formula, Jensen lower bound, constants,
     and mutation check are unchanged; only the feasibility filtering and the
     removed `(1,1)` assertion changed. Independent DP check still gives 0
     mismatches for `Phi` vs brute force.
2. **Math/certificate still correct; no scope drift/closure claim?** **PASS.**
   The polarization sandwich (upper bound via polarized maximum `Phi`, lower
   bound via Jensen) matches the imported profile-sum identity
   `sum_rho e_rho = 3L^2/4` and the balanced composition fact. SEP*-certification
   direction is valid. The note explicitly disclaims closure of BAL-BL-SEP /
   Family I / milestone 2, general lower bounds, and Lean-checked statements.
   Scope remains exactly `epsilon = 1/20`, balanced equal-composition `B=L`
   primitive pairs (`4 | L`, `Q = L^2/4`).
3. **Verifier run and non-vacuous?** **PASS.**
   `python3 -I docs/research/verify_506_bl_balanced_fullprofile_polar.py`
   prints `OK: 22909 checks`.
   `python3 -I docs/research/verify_506_bl_balanced_fullprofile_polar.py --mutate`
   prints `MUTATION FAIL` and exits 1.
   Core checks `[A]` (constants/identities), `[B]` (`Phi` vs brute force for
   `L=4,8`), and `[C]` (beta sandwich on sampled/exhaustive balanced pairs)
   are non-vacuous; `[D]` now lists only feasible `e1 >= 2` rows.
4. **`python3 scripts/check-research-docs.py` passes?** **PASS.**
   `research documentation integrity checks passed`.

## Remaining repairs

- **R-BBFP-6 (minor, non-blocking):** Correct the first-appearance thresholds
  in the note's consequence list to the minimal `4 | L` values:
  `(3,3)` from `L = 72` (not `80`) and `(2,4)` from `L = 196` (not `200`).
  The stated `L >= 80` / `L >= 200` bounds are true but not minimal, so the
  note currently implies (incorrectly) that `(3,3)` is certified for
  `L = 72, 76` and `(2,4)` is certified for `L = 196`. Optionally, extend
  verifier `[D]` to include `L = 72, 196` (and the other first-appearance
  values) so these thresholds are machine-checked. This does not affect the
  core sandwich, the feasibility argument, or the non-closure disclaimer.

## Evidence

- Repaired note and verifier imported from
  `origin/packet-506-bl-balanced-fullprofile-polar-repair-s51` @ `4b79b5b5`.
- `python3 -I docs/research/verify_506_bl_balanced_fullprofile_polar.py`
  -> `OK: 22909 checks`.
- `python3 -I docs/research/verify_506_bl_balanced_fullprofile_polar.py --mutate`
  -> `MUTATION FAIL` (exit 1).
- `python3 scripts/check-research-docs.py` -> `research documentation integrity
  checks passed`.
- Independent feasibility check: exhaustive scan of balanced primitive pairs for
  `L=8` found 0 pairs with `e1=1` or `e1=e2=1`; sampled scans for
  `L=12,16,20` found 0.
- Independent threshold recomputation over `4 | L` up to `2000` gives first
  uncertified appearances `(2,2)=20, (2,3)=60, (3,3)=72, (2,4)=196, ...`,
  matching R-BBFP-6.

## Ledger

**Question:** Is the repaired `B = L` balanced full-profile polarization packet
mathematically correct, non-vacuously checked, and correctly scoped, with
R-BBFP-1..R-BBFP-5 applied?

**Result:** Yes. The repaired packet correctly enforces `e1 >= 2` for balanced
equal-composition pairs, removes the infeasible `(1,*)` rows and the vacuous
forced non-SEP* `(1,1)` claim, recomputes the feasible consequence table, and
adds the exhaustive `L=8` composition check. The full-profile polarization
sandwich (upper bound via polarized maximum `Phi`, lower bound via Jensen) is
correct and uses the balanced sum identity `3L^2/4`. It certifies SEP* for all
feasible Lemma-S candidate pairs except `(2,2)` (from `L=20`), `(2,3)`
(`L=60`), `(3,3)` (from `L=72`), and a few larger-`L` small pairs; no
feasible profile is forced non-SEP* by the lower bound. It does not close
BAL-BL-SEP / O1. One minor threshold-wording refinement remains (R-BBFP-6).

**Epistemic class:** audit (mathematical re-derivation + independent
composition/DP/threshold checks + verifier rerun). Not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
`epsilon=1/20`; balanced equal-composition `B=L` primitive pairs
(`4 | L`, `Q=L^2/4`, `sum e_rho=3L^2/4`); imported profile/orbit facts as
cited in the target note.

**Evidence:** verifier `OK: 22909 checks` / `--mutate` fail;
`check-research-docs` pass; composition and threshold checks above.

**Failed approaches:** none (audit only).

**Recommended next packet:** apply R-BBFP-6 (threshold wording), then focus on
the first genuinely feasible remaining case `(2,2)` (first appears at `L=20`):
determine whether a balanced primitive pair with `e1=e2=2` actually exists and,
if so, whether it is non-SEP*; combine with orbit/near-period constraints
(`D>=2`, `D_g(delta) <= e1+e2`) and primitivity to decide BAL-BL-SEP for the
feasible regime.

**Branch:** `research/506-s51-reaudit-bl-balanced-fullprofile-polar-s52`
**Commit:** (this commit)
