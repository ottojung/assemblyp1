# Re-audit: `B = L` balanced D>=2 orbit-deficit real case (exactly `epsilon = 1/20`)

Status: **independent re-audit note (research-doc check; verifier rerun). Not
Lean-checked. No milestone 2 closure claim.** Session 51, 2026-12-29, branch
`research/506-bl-balanced-d2-orbit-reaudit-20261229` (based on
`origin/optimal-noisy`). Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

Target packet:
- [bl-balanced-d2-orbit-506.md](bl-balanced-d2-orbit-506.md)
- [verify_506_bl_balanced_d2_orbit.py](verify_506_bl_balanced_d2_orbit.py)

Prior audit (PASS): [bl-balanced-d2-orbit-506-audit.md](bl-balanced-d2-orbit-506-audit.md)
on `research/506-bl-balanced-d2-orbit-audit-20261229` @ `f3312de0`.

## Verdict

**PASS.** Re-derivation and verifier rerun confirm the prior audit. The core
deficit algebra (Lemma 1, Proposition 2, Corollary 3(1)-(2)) is correct and
matches the imported orbit/profile facts. The first real case `D>=2` is
non-vacuous because primitivity already excludes `D==0,1`. The `D=2`
formula/condition is transcribed correctly (no `B1`-style extra `-e1` error).
The verifier is non-vacuous and mutation-sensitive. No scope drift; no closure
claim.

## Checklist

1. **Core deficit algebra still correct; no scope drift/closure claim.** **PASS.**
   - Lemma 1 closed form `R_full(D,e1)=(q-1)(D*(q-2)/2+r+1)` with
     `q=floor((L-1-e1)/D)`, `r=(L-1-e1) mod D` matches direct summation;
     integrality verified (verifier [B]).
   - Proposition 2 D=2 specialization: `R_full(2,e1)=(q-1)^2` when `L-e1`
     is odd and `q(q-1)` when `L-e1` is even; `B2(L,e1)=R_full(2,e1)-L^2/4+2L`
     with expansions `(1-e1)L/2+(e1+3)^2/4` (odd) and
     `(1-e1)L/2+(e1+2)(e1+4)/4` (even). Small-`e1` values
     `B2(L,1)=4`, `B2(L,2)=6-L/2`, `B2(L,3)=9-L` are correct.
   - The balanced deficit `R_ub(m,D,e1) <= L^2/4 + a - 2L` is algebraically
     identical to [bl-logclose-orbitnext-506.md](bl-logclose-orbitnext-506.md)
     Lemma 2/5 with `Q=L^2/4`.
   - Primitivity bound `D_g(delta) >= 2` is imported correctly (orbit
     Prop. 1), so `D==1` is not treated as a live case.
   - Corollary 3(1): D=2 gives `e2 >= 3` for `e1=1`, while C-e2 needs
     `e2 >= ceil(d2_log(L)) >= 4` for `L>=8`; for `e1>=2`,
     `B2(L,e1)-e1 <= 0` in the non-SEP* range `e1 < d_log(L)` (checked
     for `L` up to `10^4` in the prior audit; re-verified here on
     `4 <= L <= 2000`), so the condition is vacuous. D=2 therefore does not
     force C-e2.
   - Corollary 3(2): small orbit `m < t+1` has `R_ub <= R_full`, hence is
     no stronger; correct termwise.
   - Corollary 3(3): `R_full(D,e1) <= R_full(2,e1)` for `D>=3` holds by
     monotonicity in `D` (fewer, smaller terms); the note labels it as
     checked evidence, which is acceptable.
   - Scope is exactly `epsilon=1/20`, balanced equal-composition `B=L`
     primitive pairs; no other noise rates; no milestone-closure claim; no
     general lower bound.

2. **Verifier run and non-vacuous?** **PASS.**
   - `python3 -I docs/research/verify_506_bl_balanced_d2_orbit.py` prints
     `OK (240318 checks)`.
   - `python3 -I docs/research/verify_506_bl_balanced_d2_orbit.py --mutate`
     prints `MUTATION FAIL` and exits 1. The mutation flips the D=2
     `e1=1` constant bound (`B2(L,1)=4` -> `104`) and is detected.
   - The run exercises real balanced primitive pairs (`L=4` exhaustive,
     `L=8,12,16,20` sampled) and checks the D=2 specialization, deficit
     inequality, and monotonicity.

3. **`python3 scripts/check-research-docs.py` passes?** **PASS.**
   - `research documentation integrity checks passed`.

4. **No scope drift?** **PASS.** Scope is exactly `epsilon=1/20`, balanced
   equal-composition `B=L` primitive pairs, no other noise rates, no
   milestone-closure claim, no general lower bound.

## Remaining repairs

No required repairs (R-BBD2-none). The packet is mathematically correct and
correctly scoped.

Optional cosmetic clarifications from the prior audit remain unaddressed but
are not required for correctness and do not affect this verdict:

- R-BBD2-1 (cosmetic): state explicitly that the bound
  `B2(L,e1)-e1 <= 4-L/2` in Corollary 3(1) is verified in the non-SEP*
  range `1 <= e1 < d_log(L)` (checked for `L` up to `10^4`); it is not
  needed outside that range.
- R-BBD2-2 (cosmetic): the `D>=3` monotonicity in Corollary 3(3) is
  provable elementarily (`R_full(D,e1)` is non-increasing in `D`), so it may
  be upgraded from "checked" to "proved" if desired.

## Evidence

- `python3 -I docs/research/verify_506_bl_balanced_d2_orbit.py` ->
  `OK (240318 checks)`
- `python3 -I docs/research/verify_506_bl_balanced_d2_orbit.py --mutate` ->
  `MUTATION FAIL` (exit 1)
- `python3 scripts/check-research-docs.py` ->
  `research documentation integrity checks passed`
- Independent re-derivation: D=2 formulas, `B2(L,e1)` values, and the
  `e1>=2` vacuity bound re-checked for `4 <= L <= 2000`; D=1 exclusion
  consistent with orbit Proposition 1.

## Ledger

**Question:** Is the repaired `B = L` balanced D>=2 orbit-deficit real-case
packet mathematically correct, non-vacuously checked, and correctly scoped?

**Result:** PASS. Lemma 1, Proposition 2, and Corollary 3(1)-(2) are correct
elementary counting/algebra; the D=2 formula is transcribed correctly; the
`D>=2` first-real-case framing is non-vacuous because primitivity already
excludes `D==1`. The verifier passes (`OK`, 240318 checks) and `--mutate`
fails. No scope drift and no closure claim. No required repairs.

**Epistemic class:** audit (mathematical re-derivation + verifier rerun +
small sanity checks). Not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
`epsilon=1/20`; balanced equal-composition `B=L` pairs (`4|L`,
`Q=L^2/4`); primitive non-rotation pair; imported orbit/profile facts as
cited in the target note.

**Evidence:** verifier `OK` / `--mutate` fail; check-research-docs pass; D=1
impossibility sanity check; B2 formula re-derivation.

**Failed approaches:** none (audit only).

**Recommended next packet:** proceed past the nearest-orbit deficit route for
C-e2: either prove a stronger full-profile certificate using balanced
composition beyond the two-term/orbit-envelope truncation, or search for an
explicit balanced non-SEP* witness satisfying `e2 < d2_log(L)`, `D>=2`, and
the deficit bound.

**Branch:** `research/506-bl-balanced-d2-orbit-reaudit-20261229`
**Commit:** (this commit)
