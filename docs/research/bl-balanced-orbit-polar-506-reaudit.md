# Re-audit: `B = L` balanced orbit-polarization deficit (exactly `epsilon = 1/20`)

Status: **independent re-audit note (research-doc check; verifier rerun). Not
Lean-checked. No milestone 2 closure claim.** Session 51, 2026-12-29, branch
`research/506-s51-reaudit-bl-balanced-orbit-polar` (based on
`origin/r-bbop-repair` @ `7d3c85b3`). Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

Target packet:
- [bl-balanced-orbit-polar-506.md](bl-balanced-orbit-polar-506.md)
- [verify_506_bl_balanced_orbit_polar.py](verify_506_bl_balanced_orbit_polar.py)

Prior audit (FAIL): `origin/research/506-s51-audit-bl-balanced-orbit-polar`
@ `93771a11` (`docs/research/bl-balanced-orbit-polar-506-audit.md`), repairs
R-BBOP-1..R-BBOP-4.

## Verdict

**PASS.** R-BBOP-1..R-BBOP-4 are applied correctly. The core deficit
inequality (Lemma 2/3 algebra) remains correct and consistent with the imported
orbit/profile facts. The `D=1` case is now properly handled as vacuous for
primitive pairs (primitivity already forces `D_g(delta) >= 2`), and the `B1`
formula is corrected to the deficit consequence. No scope drift and no closure
claim are present. The verifier is non-vacuous (`OK: 261581 checks`) and
`--mutate` fails. `scripts/check-research-docs.py` passes.

## Checklist

1. **R-BBOP-1 (B1 formula corrected)? PASS.** The note now states
   `B1(L,e1) := R_full(1,e1) + 2L - L^2/4 = (L-e1-2)(L-e1-1)/2 - L^2/4 + 2L
   = L^2/4 - (2e1-1)*L/2 + (e1^2+3e1+2)/2`, with concrete values
   `B1(L,1)=L^2/4 - L/2 + 3` and `B1(L,2)=L^2/4 - 3L/2 + 6`. This matches
   the deficit consequence `a = e1+e2 >= B1(L,e1)` (the prior extra `-e1` is
   gone). The verifier's [C] checks both the raw form (`B1_4`) and the
   equivalent closed form (`B1_form_4`) for equality, and the explicit small
   values.

2. **R-BBOP-2 (D=1 case vacuous; primitivity restored)? PASS.** Imported fact
   (O) now reads "Orbit Lipschitz / primitivity" and states
   `D=D_g(delta) >= 2` by orbit Proposition 1 (primitivity), with the cycle
   argument. Lemma setup uses `D >= 2`. Section 2 relabels the algebraic
   `D==1` corner as "No new exclusion ... (vacuous)" and explicitly says it
   "must not be counted as support for C-e2". The prior "Supports C-e2 (D=1,
   full orbit excluded)" claim is removed. Sanity check: exhaustive primitive
   words for `L <= 10` have no `D_g(delta)==1` (0 occurrences).

3. **R-BBOP-3 (D=2 example balanced scope `4|L`)? PASS.** The D=2 example now
   reads "D=2, e1=1, and L=2p with 4|L (equivalently p even), so that the
   balanced deficit applies". Verifier [D] restricts the `e2 >= 3` check to
   `L % 4 == 0` and handles the `L ≡ 2 (mod 4)` non-balanced case separately.

4. **R-BBOP-4 (dead `budget_without_e2` removed)? PASS.** No
   `budget_without_e2` (or any `budget`) token remains in the verifier. The [D]
   block uses `needed4` directly.

5. **Core deficit inequality still correct? PASS.** Lemma (2):
   `R_ub(m,D,e1) = sum_{k=2}^{min(m-1,t)} (L-e1-kD) <= L^2/4 + a - 2L`
   follows from orbit Lipschitz plus `Q=L^2/4` (balanced) / `Q+a-2L` in
   general; verified by algebra and by the verifier's [B] on exhaustive
   `L=4,8` and sampled `L=12,16` balanced primitive pairs. Lemma (3) full-orbit
   specialization and closed form verified (integer exact). No change to the
   inequality; only its consequence labels changed.

6. **No scope drift / no closure claim? PASS.** Status line and section 3
   explicitly state: no C-e2 proof, no balanced-residual/Family I closure, no
   milestone-2 closure, no general lower bound, no Lean-checked statement.
   Scope remains exactly `epsilon=1/20`, balanced equal-composition `B=L`
   primitive pairs (`4|L`, `Q=L^2/4`), unknown length `h>=L>=2`. No other
   noise rates. The "supports / obstructs" heading is retained but the body
   no longer asserts support from the vacuous D=1 corner.

7. **Verifier run (non-vacuous)? PASS.**
   `python3 -I docs/research/verify_506_bl_balanced_orbit_polar.py` prints
   `OK: 261581 checks`. `--mutate` prints `MUTATION FAIL` (1 failure:
   `C B1(L,e1)>tau* (algebraic) L=20 e1=1`) and exits 1. The run exercises
   real balanced primitive pairs (exhaustive L=4,8; sampled L=12,16) and checks
   D>=2 primitivity, orbit Lipschitz, the deficit, the closed form, and the
   algebraic B1-vs-tau* threshold.

8. **`python3 scripts/check-research-docs.py`? PASS.** Prints
   `research documentation integrity checks passed`.

## Cosmetic observations (non-blocking; no required repair)

- **R-BBOP-5 (optional, documentation precision).** Section 4 [B] bullet says
  "sampled balanced pairs for `L=12,16,20`", but the verifier samples only
  `L=12,16` (`for L in (12, 16)`). `L=20` is covered algebraically in [C]/[D],
  but not by the empirical deficit check. Suggest either sampling `L=20` in
  the verifier or adjusting the bullet to `L=12,16`.
- **R-BBOP-6 (optional, wording).** The section-2 heading still reads
  "Consequence for C-e2 (supports / obstructs, exact)" although the body no
  longer claims support from the D=1 corner; could be retitled
  "(obstructs; no new support)" for precision. Neither affects correctness or
  the verdict.

## Evidence

- `python3 -I docs/research/verify_506_bl_balanced_orbit_polar.py` ->
  `OK: 261581 checks`
- `python3 -I docs/research/verify_506_bl_balanced_orbit_polar.py --mutate` ->
  `MUTATION FAIL` (exit 1)
- `python3 scripts/check-research-docs.py` -> `research documentation integrity
  checks passed`
- Exhaustive primitive-word sanity check `L <= 10`: 0 occurrences of
  `D_g(delta)==1`.
- Imported facts cross-checked against
  [bl-logclose-orbit-506.md](bl-logclose-orbit-506.md) Proposition 1 (D>=2)
  and [bl-logclose-profile-506.md](bl-logclose-profile-506.md) (profile sum).

## Ledger

- **Question:** Did the repaired balanced `B=L` orbit-polarization packet
  correctly apply R-BBOP-1..R-BBOP-4, and does the core deficit inequality
  remain correct without scope drift or closure claim?
- **Result:** PASS. All four repairs applied correctly: B1 formula corrected to
  `L^2/4 - (2e1-1)L/2 + (e1^2+3e1+2)/2`; D=1 case relabeled vacuous via
  primitivity (`D>=2`); D=2 example notes `4|L`; dead verifier assignment
  removed. Core deficit `R_ub <= L^2/4 + a - 2L` unchanged and correct.
  Verifier non-vacuous (`OK: 261581 checks`, `--mutate` fails); docs check
  passes. Two cosmetic observations (R-BBOP-5/6) are non-blocking.
- **Epistemic class:** audit (mathematical re-derivation + verifier rerun +
  small sanity search). Not Lean-checked.
- **Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
  `epsilon=1/20`; balanced equal-composition `B=L` primitive pairs; imported
  orbit/profile facts as cited.
- **Evidence:** verifier `OK` / `--mutate` fail; check-research-docs pass;
  D=1 impossibility sanity check; formula algebra.
- **Failed approaches:** none (audit only).
- **Recommended next packet:** refocus on the real `D>=2` regime (and
  small-orbit cases): bound `D_g(delta)` below for primitive balanced
  near-periodic words or find an explicit balanced non-SEP* witness satisfying
  the deficit with `D>=2`; optionally apply R-BBOP-5/6.
- **Branch:** `research/506-s51-reaudit-bl-balanced-orbit-polar`
- **Commit:** (this commit)
