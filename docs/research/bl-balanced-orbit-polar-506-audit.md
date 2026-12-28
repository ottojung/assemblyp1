# Audit: `B = L` balanced orbit-polarization deficit (exactly `epsilon = 1/20`)

Status: **independent audit note (research-doc check; verifier rerun). Not Lean-checked. No milestone 2 closure claim.** Session 51, 2026-12-28, branch `research/506-s51-audit-bl-balanced-orbit-polar` (based on `origin/packet-506-bl-balanced-orbit-polar-s51` @ `7e3ff176`). Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

Target packet:
- [bl-balanced-orbit-polar-506.md](bl-balanced-orbit-polar-506.md)
- [verify_506_bl_balanced_orbit_polar.py](verify_506_bl_balanced_orbit_polar.py)

## Verdict

**FAIL (repairable; no closure claim added).** The core deficit inequality (Lemma 2/3 algebra) is correct and matches the imported orbit/profile facts, but the packet's highlighted "supports C-e2" case is vacuous in the stated primitive setting (`D==1` is impossible for a primitive word), and the D=1 formula `B1` is transcribed incorrectly (extra `-e1`). The net conclusion should be downgraded to "no new exclusion beyond primitivity for D==1; D>=2 remains open" unless a non-vacuous case is exhibited.

## Checklist

1. **Orbit-Lipschitz/polarization lemma mathematically correct and consistent with referenced notes?** **PARTIAL.**
   - Lemma (1) is a correct restatement of [bl-logclose-orbit-506.md](bl-logclose-orbit-506.md) Proposition 4 plus the trivial `<= L` cap.
   - Lemma (2) deficit is correct. With balanced `Q=L^2/4`, `sum_rho e_rho = 3L^2/4` (profile-sum identity, [bl-logclose-profile-506.md](bl-logclose-profile-506.md) Prop. 1). Splitting indices into `rho1,rho2`, the `m-2` far orbit points, and the `L-m` non-orbit points gives
     `3L^2/4 <= e1+e2 + sum_{k=2}^{m-1} min(L,e1+kD) + (L-m)L = a + (L-2)L - R_ub`,
     hence `R_ub <= L^2/4 + a - 2L`. This is algebraically identical to [bl-logclose-orbitnext-506.md](bl-logclose-orbitnext-506.md) Lemma 2/5 with `Q=L^2/4`.
   - Lemma (3) is correct: for `k>t`, `L-e1-kD <= L-e1-(t+1)D <= 0` by definition of `t=floor((L-1-e1)/D)`, and the closed form is the exact integer sum.
   - **R-BBOP-1 (formula error).** Lemma (4) derives `a >= R_full + 2L - L^2/4 = (L-e1-2)(L-e1-1)/2 - L^2/4 + 2L`, but the note defines `B1(L,e1) := (L-e1-2)(L-e1-1)/2 - L^2/4 - e1 + 2L` (extra `-e1`). The same extra `-e1` appears in the "equivalent form" `B1(L,e1)=L^2/4-(2e1-1)L/2+(e1^2+e1+2)/2` and the concrete values (`B1(L,1)` should be `L^2/4-L/2+3`, not `+2`; `B1(L,2)` should be `L^2/4-3L/2+6`, not `+4`). The correct closed form is
     `B1_correct(L,e1) = (L-e1-2)(L-e1-1)/2 - L^2/4 + 2L = L^2/4 - (2e1-1)L/2 + (e1^2+3e1+2)/2`.
     Impact: the stated `B1` is weaker by `e1` than the actual deficit consequence, so the exclusion direction is not invalidated; but the formula as written is mathematically wrong and the verifier checks the wrong/weaker formula.
   - **R-BBOP-2 (vacuous D=1 case; main "supports" claim overstated).** For primitive `g` and `delta != 0 (mod L)`, `D_g(delta)=mm(g,rot_delta g)` cannot be 1: on every `delta`-orbit cycle of length `m>=2`, one mismatch among otherwise equal consecutive values around a cycle is impossible. This is already proved in [bl-logclose-orbit-506.md](bl-logclose-orbit-506.md) Proposition 1 (`D_g(delta) >= 2`). The packet weakens this to `D>=1` in the setup and then "excludes" `D==1` by the deficit. Therefore the D=1 exclusion gives no new information beyond primitivity. The consequence section's "Supports C-e2 (D=1, full orbit excluded)" should be relabeled as vacuous for primitive pairs / removed as support for C-e2. The D=2 example remains the first real case and is already labeled as an obstruction.
   - Consistency note: the checklist mentioned `bl-balanced-ce2-506`; no such file exists on `origin/optimal-noisy`. The packet's actual reference `bl-balanced-residual-506.md` (C-e2 / E4) is the correct one and is consistent.

2. **Sufficient conditions/obstruction clearly labeled?** **PARTIAL.** Lemma/proof labels and the "supports/obstructs/net effect" split are present. However "supports C-e2" is attached to a vacuous case (R-BBOP-2), which mislabels the net effect. The obstruction for `D>=2` is clearly and correctly labeled.

3. **Verifier run and non-vacuous?** **PASS with caveat.** `python3 -I docs/research/verify_506_bl_balanced_orbit_polar.py` prints `OK: 261581 checks`. `--mutate` prints `MUTATION FAIL` and exits 1 (`B1(L,e1)>tau* L=20 e1=1 ...`). The run is non-vacuous in volume and exercises real balanced primitive pairs. Caveat: the D=1 branch in `check_pair` is dead on actual primitive pairs (D==1 never occurs), and the [C]/[D] B1 checks test the note's weaker wrong formula (R-BBOP-1), not the sharper deficit consequence.

4. **No closure claim / no scope drift?** **PASS.** Status line and §3 explicitly state no C-e2 proof, no balanced-residual closure, no milestone-2 closure, no general lower bound, and no Lean-checked statement. Scope is exactly `epsilon=1/20`, balanced `B=L` equal-composition primitive pairs.

5. **`python3 scripts/check-research-docs.py` passes?** **PASS.** `research documentation integrity checks passed`.

## Repairs

- **R-BBOP-1 (required):** Correct `B1` to the deficit consequence `B1(L,e1)=(L-e1-2)(L-e1-1)/2 - L^2/4 + 2L = L^2/4 - (2e1-1)L/2 + (e1^2+3e1+2)/2`; update concrete values (`B1(L,1)=L^2/4-L/2+3`, `B1(L,2)=L^2/4-3L/2+6`) and the verifier's D=1/B1 formulas accordingly.
- **R-BBOP-2 (required):** Restore the imported primitivity fact `D_g(delta) >= 2` (orbit Prop. 1). Remove or relabel the D=1 "supports C-e2" exclusion as vacuous for primitive pairs; do not present it as a new residual exclusion. Reframe the net effect around the first real case `D>=2` (and small-orbit regimes).
- **R-BBOP-3 (minor):** In the D=2 example, note the balanced-scope condition `4|L` (equivalently even `p` for `L=2p`) or phrase the algebraic example as "if the balanced deficit applies".
- **R-BBOP-4 (minor):** Remove dead `budget_without_e2` assignment in verifier [D] (cosmetic).

## Evidence

- `python3 -I docs/research/verify_506_bl_balanced_orbit_polar.py` -> `OK: 261581 checks`
- `python3 -I docs/research/verify_506_bl_balanced_orbit_polar.py --mutate` -> `MUTATION FAIL` (exit 1)
- `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`
- Local sanity: exhaustive primitive-word check for `L<=9` found no `D_g(delta)==1` case (cycle argument).

## Ledger

- **Question:** Is the balanced `B=L` orbit-Lipschitz/polarization deficit packet mathematically correct, non-vacuously checked, and correctly scoped?
- **Result:** Core deficit `R_ub <= L^2/4 + a - 2L` and full-orbit specialization are correct and consistent with orbit/profile/orbitnext notes. The D=1 "support" is vacuous (primitivity already forces `D>=2`) and the `B1` formula has an extra `-e1` transcription error; verifier mirrors the weaker formula.
- **Epistemic class:** audit (mathematical re-derivation + verifier rerun + small sanity search). Not Lean-checked.
- **Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon=1/20`; balanced equal-composition `B=L` primitive pairs; imported orbit/profile facts as cited.
- **Evidence:** verifier `OK` / `--mutate` fail; check-research-docs pass; D=1 impossibility sanity check.
- **Failed approaches:** none (audit only).
- **Recommended next packet:** after R-BBOP-1/2 repair, refocus the note on the real `D>=2` regime: either bound `D_g(delta)` below for primitive balanced near-periodic words or find an explicit balanced non-SEP* witness satisfying the deficit with `D>=2`.
