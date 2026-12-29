# Re-audit of repaired `bl-logclose-orbitnext2-506.md` (milestone 2, exactly `epsilon = 1/20`)

**Branch:** `research/506-s51-bl-logclose-orbitnext2-reaudit-20261229`
**Based on:** `origin/research/506-s51-bl-logclose-orbitnext2-repair-20261229` (tip `b2f97607`)
**Audited commit:** `b2f97607` — Repair bl-logclose orbitnext2 note per audit R-BLON2-1..R-BLON2-2 (#506 M2)
**Prior audit:** `origin/research/506-s51-bl-logclose-orbitnext2-audit-20261229` @ `620cc9b5`
**Date of re-audit:** 2026-12-29

## Re-audit items

### 1. R-BLON2-1 applied correctly?

**Verdict:** PASS.

The repaired scope note now reads: "It is not uniformly comparable to the orbitnext Lemma 2 bound `Q + a >= 2L + R_ub`: it keeps the first two orbit points under their Lipschitz caps instead of replacing them by the exact values `e1, e2s`; Lemma N2 takes the maximum of the two lower bounds." The prior overclaim ("weaker than ... therefore weaker") is gone (`grep` count of "weaker" in the note is 0). Mathematical content and verifier unchanged, as required.

### 2. R-BLON2-2 applied correctly?

**Verdict:** PASS.

The tie case now reads: "If `e2s = e1` (a tie at the minimum), then `N_flat >= 1` trivially (rho1 is a minimizer on the orbit); the global multiplicity of `e1` is at least 2, but those minimizers need not lie on the orbit." The overstatement that the on-orbit flat count is at least the global multiplicity is removed. The verifier already used the conservative guarantee `guar_flat = 1` in this case, so no verifier change was needed and none was made.

### 3. Orbitnext2 obstruction/inequality still correct; no scope drift or closure claim

**Verdict:** PASS.

- Lemmas N1–N5 are unchanged and remain mathematically correct: N1 `Q >= R_fullorbit`; N2 `Q >= max(2L - a + R_ub, R_fullorbit)`; N3 `Q <= L^2 - m e1` with `R_fullorbit <= L^2 - m e1`; N4 flat-minimum count `min(m, floor((e2s-1-e1)/D)+1)` (with `N_flat >= 1` in the tie case); N5 combination sanity. Independent re-derivation matches the verifier.
- Consistency with imported `bl-logclose-orbit-506.md`, `bl-logclose-orbitnext-506.md`, `bl-logclose-profile-506.md` is preserved: `D_g(delta) <= e1+e2 < tau_*(L)`, `D_g(delta) >= 2`, orbit size `m = L/gcd(L,delta)`, subadditivity/Lipschitz, universal floor, `m=2` threshold, close-point count, profile bounds.
- The note retains "No claim that Family I is empty", "No closure of the B=L residual or of milestone 2", "No general lower bound", "No Lean-checked statement", "No leaf label upgrade", and references the scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
- Epsilon remains exactly `1/20`; no other noise rate is considered; no milestone-completion claim.

### 4. Verifier run (`python3 -I docs/research/verify_506_bl_logclose_orbitnext2.py`)

**Verdict:** PASS (non-vacuous).

- `python3 -I docs/research/verify_506_bl_logclose_orbitnext2.py` prints `OK: 3494053 checks`.
- `python3 -I docs/research/verify_506_bl_logclose_orbitnext2.py --mutate` prints `MUTATION FAIL` and exits 1 (representative failures `N4 flat minimum count` and `N2 combined lower` on `L=3`), confirming the checks are exact and non-vacuous.

### 5. `python3 scripts/check-research-docs.py`

**Verdict:** PASS.

`research documentation integrity checks passed` (re-run after adding this re-audit note).

## Remaining repairs

None. R-BLON2-1 and R-BLON2-2 are correctly applied; no further R-* repairs are required. The inequalities, bounds, and verifier are correct as audited.

## Ledger

**Question:** Re-audit the repaired B=L log-close orbitnext2 packet (confirm R-BLON2-1..R-BLON2-2, obstruction/inequality correctness, scope, verifier non-vacuity, docs integrity).

**Result:** PASS. R-BLON2-1 and R-BLON2-2 are applied correctly; Lemmas N1–N5 remain mathematically correct and consistent with imported notes; verifier passes (`OK: 3494053 checks`) and is non-vacuous under `--mutate`; docs check passes; no scope drift or closure claim; no remaining repairs.

**Epistemic class:** [proved] for the audit's mathematical checks (elementary counting/triangle inequality plus imported propositions); [numerical] for the small-L/seeding coverage; no Lean-checked statement.

**Assumptions:** Scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon = 1/20`; imported Lemma S, profile, orbit, and orbitnext propositions; `g, S in P_L` primitive; `L >= 2`.

**Evidence:** `python3 -I docs/research/verify_506_bl_logclose_orbitnext2.py` -> `OK: 3494053 checks`; `--mutate` -> `MUTATION FAIL` (exit 1); `python3 scripts/check-research-docs.py` -> passed.

**Failed approaches:** none new; this packet is an audit, not a new construction.

**Recommended next packet:** Constrain `D` via the forced flat orbit and test compatibility with primitivity; combine with the Family II spread case for a unified residual treatment.

**Branch:** `research/506-s51-bl-logclose-orbitnext2-reaudit-20261229`
**Commit:** (this commit)
