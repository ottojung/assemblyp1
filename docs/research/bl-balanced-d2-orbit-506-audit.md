# Audit: `B = L` balanced D>=2 orbit-deficit real case (exactly `epsilon = 1/20`)

Status: **independent audit note (research-doc check; verifier rerun). Not Lean-checked. No milestone 2 closure claim.** Session 51, 2026-12-29, branch `research/506-bl-balanced-d2-orbit-audit-20261229` (based on `origin/packet-506-bl-balanced-d2-orbit-s51` @ `521f12be`). Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

Target packet:
- [bl-balanced-d2-orbit-506.md](bl-balanced-d2-orbit-506.md)
- [verify_506_bl_balanced_d2_orbit.py](verify_506_bl_balanced_d2_orbit.py)

## Verdict

**PASS.** The core deficit algebra (Lemma 1, Proposition 2, Corollary 3(1)-(2)) is correct and matches the imported orbit/profile facts and the prior balanced orbit-polarization note. The first real case `D>=2` is non-vacuous (primitivity already excludes `D==0,1`, per [bl-logclose-orbit-506.md](bl-logclose-orbit-506.md) Proposition 1), and the `D=2` formula/condition is transcribed correctly (no `B1`-style extra `-e1` error). The verifier is non-vacuous and mutation-sensitive. No scope drift; no closure claim.

## Checklist

1. **Orbit-deficit mathematically correct and consistent with `bl-balanced-orbit-polar-506` / `bl-logclose-orbit-506` / `bl-logclose-orbitnext-506`?** **PASS.**
   - Lemma 1 closed form `R_full(D,e1)=(q-1)(D*(q-2)/2+r+1)` with `q=floor((L-1-e1)/D)`, `r=(L-1-e1) mod D` matches direct summation; integrality verified.
   - Proposition 2 D=2 specialization: `R_full(2,e1)=(q-1)^2` when `L-e1` is odd and `q(q-1)` when `L-e1` is even; `B2(L,e1)=R_full(2,e1)-L^2/4+2L` with the stated expansions `(1-e1)L/2+(e1+3)^2/4` (odd) and `(1-e1)L/2+(e1+2)(e1+4)/4` (even). Small-`e1` values `B2(L,1)=4`, `B2(L,2)=6-L/2`, `B2(L,3)=9-L` are correct.
   - The balanced deficit `R_ub(m,D,e1) <= L^2/4 + a - 2L` is algebraically identical to [bl-logclose-orbitnext-506.md](bl-logclose-orbitnext-506.md) Lemma 2/5 with `Q=L^2/4` and to the unmerged packet `bl-balanced-orbit-polar-506.md` (branch `packet-506-bl-balanced-orbit-polar-s51`) Lemma 2/3.
   - Primitivity bound `D_g(delta) >= 2` is imported correctly (orbit Prop. 1), so `D==1` is not treated as a live case; this avoids the vacuity flagged in the polar audit (R-BBOP-2). The `D=2` case is the first real case.
   - Corollary 3(1): D=2 gives `e2 >= 3` for `e1=1`, while C-e2 needs `e2 >= ceil(d2_log(L)) >= 4` for `L>=8`; for `e1>=2`, `B2(L,e1)-e1 <= 0` (verified in the non-SEP* range `e1 < d_log(L)`), so the condition is vacuous. D=2 therefore does not force C-e2.
   - Corollary 3(2): small orbit `m < t+1` has `R_ub <= R_full`, hence is no stronger; correct termwise.
   - Corollary 3(3): `R_full(D,e1) <= R_full(2,e1)` for `D>=3` (monotone in `D`; the note labels it as checked evidence rather than a proof step, which is acceptable).
   - Consistency note: the note correctly cites [bl-balanced-residual-506.md](bl-balanced-residual-506.md) (C-e2) rather than the non-existent `bl-balanced-ce2-506` filename; the latter exists separately and is consistent with the same C-e2 statement.

2. **Sufficient conditions/obstructions clearly labeled? No closure claim?** **PASS.** Status line and §4 state no balanced non-SEP* existence claim, no C-e2 proof, no closure of the balanced residual/Family I, no general lower bound, no Lean-checked statement. The "supports/obstructs/net effect" split is present, and the only "support" content is correctly attached to the already-impossible `D==1` corner as vacuous (via primitivity), with the real `D>=2` regime labeled as an obstruction.

3. **Verifier run and non-vacuous?** **PASS.** `python3 -I docs/research/verify_506_bl_balanced_d2_orbit.py` prints `OK (240318 checks)`. `--mutate` prints `MUTATION FAIL` and exits 1. The run exercises real balanced primitive pairs (`L=4,8` exhaustive/sample, `L=12,16,20` sampled) and checks the D=2 specialization, deficit inequality, and monotonicity.

4. **No scope drift? `python3 scripts/check-research-docs.py` passes?** **PASS.** `research documentation integrity checks passed`. Scope is exactly `epsilon=1/20`, balanced equal-composition `B=L` primitive pairs, no other noise rates, no milestone-closure claim.

## Repairs required

None (R-BBD2-none). The note is mathematically correct and correctly scoped as audited.

Optional clarifications (not required for correctness):
- R-BBD2-1 (cosmetic): state explicitly that the bound `B2(L,e1)-e1 <= 4-L/2` in Corollary 3(1) is verified in the non-SEP* range `1 <= e1 < d_log(L)` (checked for `L` up to `10^4`); it is not needed outside that range.
- R-BBD2-2 (cosmetic): the `D>=3` monotonicity in Corollary 3(3) is provable elementarily (`R_full(D,e1)` is non-increasing in `D`), so it may be upgraded from "checked" to "proved" if desired.

## Evidence

- `python3 -I docs/research/verify_506_bl_balanced_d2_orbit.py` -> `OK (240318 checks)`
- `python3 -I docs/research/verify_506_bl_balanced_d2_orbit.py --mutate` -> `MUTATION FAIL` (exit 1)
- `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`
- Local sanity: `D_g(delta) != 1` for primitive words (cycle argument, consistent with orbit Prop. 1); `B2` formulas re-derived and checked against `R_full_direct` for `L` up to `10^4`.

## Ledger

**Question:** Is the `B = L` balanced D>=2 orbit-deficit real-case packet mathematically correct, non-vacuously checked, and correctly scoped?

**Result:** PASS. Lemma 1, Proposition 2, and Corollary 3(1)-(2) are correct elementary counting/algebra; the D=2 formula is transcribed correctly; the `D>=2` first-real-case framing is non-vacuous because primitivity already excludes `D==1`. The verifier passes (`OK`, 240318 checks) and `--mutate` fails. No scope drift and no closure claim.

**Epistemic class:** audit (mathematical re-derivation + verifier rerun + small sanity checks). Not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon=1/20`; balanced equal-composition `B=L` primitive pairs (`4|L`, `Q=L^2/4`); imported orbit/profile facts as cited in the target note.

**Evidence:** verifier `OK` / `--mutate` fail; check-research-docs pass; D=1 impossibility sanity check; B2 formula re-derivation.

**Failed approaches:** none (audit only).

**Recommended next packet:** proceed past the nearest-orbit deficit route for C-e2: either prove a stronger full-profile certificate using balanced composition beyond the two-term/orbit-envelope truncation, or search for an explicit balanced non-SEP* witness satisfying `e2 < d2_log(L)`, `D>=2`, and the deficit bound.

**Branch:** `research/506-bl-balanced-d2-orbit-audit-20261229`
**Commit:** (this commit)