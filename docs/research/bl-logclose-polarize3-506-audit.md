# Audit: `B = L` log-close full-profile polarization (polarize3) (exactly `epsilon = 1/20`)

Status: **independent audit note (research-doc check; verifier rerun + independent
convexity/DP checks). Not Lean-checked. No milestone 2 closure claim.**
Session 51, 2026-12-29, branch
`research/506-s51-bl-logclose-polarize3-audit-20261229`, based on
`origin/optimal-noisy`. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

Target packet:
- [bl-logclose-polarize3-506.md](bl-logclose-polarize3-506.md)
- [verify_506_bl_logclose_polarize3.py](verify_506_bl_logclose_polarize3.py)

Audited commit: `0961434e` — "Add B=L log-close full-profile polarization
sandwich (polarize3, #506 M2)" on
`origin/research/506-s51-bl-logclose-polarize3-20261229`.

## Verdict

**PASS (no R-BLP3-* repairs required).** The full-profile polarization sandwich
(Lemma (1) upper bound `Phi`, Lemma (2) Jensen lower bound) is mathematically
correct, consistent with the imported profile-sum identity and the
`bl-logclose-orbit-506` / `bl-logclose-orbitnext-506` /
`bl-logclose-orbitnext2-506` notes, and consistent with the
`bl-balanced-fullprofile-polar-506` analogue. The verifier's core arithmetic
([A]-[E]) is non-vacuous and passes; the mutation check fails as required.
No closure claim, no scope drift, no other noise rate.

## Checklist

1. **Full-profile polarization lemma mathematically correct and consistent
   with referenced notes?** **PASS.**
   - Profile-sum identity `sum_rho e_rho = L^2 - Q` is standard counting and
     holds for all words (verified [B] on exhaustive `L=3,4` and sampled
     `L=6,8,12`).
   - Far terms `e_(3),...,e_(L)` lie in `[e2, L]` and sum to
     `M = L^2 - Q - e1 - e2` (sorted profile). Correct.
   - Upper bound: `f^x` with `f in (0,1)` is convex in `x`, equivalently
     `g(y)=f^{L-y}` is convex in `y`; maximizing a convex function over the
     box `[0, cap]` with fixed sum occurs at an extreme point, giving the
     displayed `k = floor(total_excess/cap)`, `rem = total_excess mod cap`
     formula. Independent brute-force DP over `y_i in [0,cap]` for
     `L=6,7,8` (all `total_excess` in range) gives 0 mismatches.
   - Lower bound: Jensen on the `L-2` far terms gives
     `sum f^{x_i} >= (L-2) f^{M/(L-2)}`. Correct.
   - Constants: `f = (sqrt(57)+1)/30`, `ln(1/f) = 1.2553 >= 1.255` ([A]).
   - Imported `Q`-constraints are transcribed faithfully:
     `Q >= 2L - a >= 2L - tau_*(L)+1` (orbitnext Lemma 1),
     `Q <= L^2 - m e1`, `m = L/gcd(L,delta)` (orbitnext2 Lemma N3),
     and `Q <= L^2 - e1 - (L-1) e2` (far alignments at least `e2`).
   - Consistency with
     [bl-logclose-profile-506.md](bl-logclose-profile-506.md),
     [bl-logclose-orbit-506.md](bl-logclose-orbit-506.md),
     [bl-logclose-orbitnext-506.md](bl-logclose-orbitnext-506.md),
     [bl-logclose-orbitnext2-506.md](bl-logclose-orbitnext2-506.md),
     [bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md),
     [bl-balanced-ce2-506.md](bl-balanced-ce2-506.md), and
     [tournament-bl-logsep-506.md](tournament-bl-logsep-506.md) is preserved.
   - The obstruction statement (universal certification collapses to the
     two-term C-e2 bound at the far-term maximum of `Q`) is correct:
     `Q = L^2 - e1 - (L-1)e2` gives `total_excess = (L-2)(L-e2)`, so all
     far terms sit at `e2` and `Phi = (L-2) f^{e2}`.

2. **Sufficient conditions/obstructions clearly labeled?** **PASS.**
   - SEP*-certification direction (`upper <= 0.40 => beta <= 0.40`) is
     explicitly labeled and valid.
   - Forced non-SEP* direction (`lower > 0.40 => beta > 0.40`) is explicitly
     labeled and valid.
   - "Obstruction to closure-by-this-route" is explicitly labeled and
     correctly argues that universal certification requires a tighter bound on
     `Q` than the far-term maximum.
   - Section 3 ("What this does not claim") disclaims closure of Family I,
     milestone 2, general lower bounds, and Lean-checked status.

3. **Verifier run and non-vacuous?** **PASS.**
   - `python3 -I docs/research/verify_506_bl_logclose_polarize3.py` prints
     `OK`.
   - `python3 -I docs/research/verify_506_bl_logclose_polarize3.py --mutate`
     prints `MUTATION FAIL` and exits 1 (sandwich check on `L=3`), confirming
     the checks are exact and non-vacuous.
   - Independent sandwich check on 6000 random pairs at `L=16,20,32` gives
     0 violations; independent DP check of `Phi` for `L=6,7,8` gives 0
     mismatches.
   - Certification consequences are non-vacuous: 5991/6000 sampled pairs have
     `upper <= 0.40` and 5/6000 have `lower > 0.40`.

4. **No closure claim / no scope drift?** **PASS.**
   - Epsilon remains exactly `1/20`; no other noise rate is considered.
   - No milestone-completion claim; the note states it does not prove or
     refute the existence of non-SEP* `B=L` log-close pairs.
   - No general lower bound on sample complexity.
   - No Lean-checked statement claimed.
   - Scope lock
     [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) is cited.

5. **`python3 scripts/check-research-docs.py` passes?** **PASS.**
   - `research documentation integrity checks passed` (re-run after adding this
     audit note and the audited packet files).

## Repairs

None. R-BLP3-* repairs are not required. The sandwich, `Phi` formula, Jensen
bound, verifier, constants, and scope are correct as audited. The per-pair
upper bound is a genuine exact tool; its inability to close Family I by itself
is correctly identified as an obstruction requiring tighter `Q`-bounds from the
orbit constraints, which is an open research step, not a defect of this
packet.

## Ledger

**Question:** Is the `B = L` log-close full-profile polarization packet
(polarize3) mathematically correct, non-vacuously checked, consistent with
the imported orbit/profile notes, and correctly scoped (exactly
`epsilon = 1/20`, no closure claim)?

**Result:** PASS. The full-profile polarization sandwich (upper bound via the
polarized maximum `Phi(L,e1,e2,Q)`, lower bound via Jensen on the `L-2` far
alignments) is correct for general words and consistent with the profile-sum
identity and the imported `Q`-constraints. The verifier passes (`OK`) and is
non-vacuous under `--mutate` (`MUTATION FAIL`, exit 1); independent DP and
random-pair checks give 0 mismatches/violations. No scope drift or closure
claim; no R-BLP3-* repairs required.

**Epistemic class:** audit (mathematical re-derivation + independent
DP/composition checks + verifier rerun). Not Lean-checked.

**Assumptions:** Scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
`epsilon = 1/20`; imported Lemma S, profile, orbit, orbitnext, and
orbitnext2 propositions; `L >= 3` for the Jensen lower bound (L>=2 trivial);
general words for the sandwich (primitive/non-SEP* only for the imported
`Q`-constraints).

**Evidence:** `python3 -I docs/research/verify_506_bl_logclose_polarize3.py`
-> `OK`; `--mutate` -> `MUTATION FAIL` (exit 1);
`python3 scripts/check-research-docs.py` -> `research documentation integrity
checks passed`; independent DP (L=6,7,8) 0 mismatches; independent sandwich
(L=16,20,32) 0 violations.

**Failed approaches:** none; this packet is an audit, not a new construction.

**Recommended next packet:** Combine the sandwich with the orbitnext2
flat-minimum / combined `Q`-bounds to test whether the small `(e1,e2)` cases
(e.g. `(1,1)`, `(1,2)`, `(2,2)`) can coexist with primitivity `D >= 2`
and the forced flat orbit; or search for an explicit log-close non-SEP*
witness satisfying all constraints.

**Branch:** `research/506-s51-bl-logclose-polarize3-audit-20261229`
**Commit:** (this commit)
