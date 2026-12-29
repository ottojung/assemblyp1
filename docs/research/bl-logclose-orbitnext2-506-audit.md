# Audit of `bl-logclose-orbitnext2-506.md` (milestone 2, exactly `epsilon = 1/20`)

**Branch:** `research/506-s51-bl-logclose-orbitnext2-audit-20261229`
**Based on:** `origin/optimal-noisy` (tip `a7ec73d38a82eb294a5ef6c29fd1fc3d4e847c0d`)
**Audited commit:** `757946cf` — Add bl-logclose orbitnext2 note and verifier (#506 M2)
**Date of audit:** 2026-12-29

## Audit items (verdict PASS / PASS with repairs / FAIL)

### 1. Orbitnext2 obstruction/inequality: mathematical correctness and consistency with `bl-logclose-orbit-506.md`, `bl-logclose-orbitnext-506.md`, `bl-logclose-profile-506.md`

**Verdict:** PASS with repairs (R-BLON2-1, R-BLON2-2)

**Check.**

- **Lemma N1 (full-orbit reduction).** `Q >= R_fullorbit := sum_{k=0}^{m-1} max(0, L - (e1 + kD))`. Proof: the `m` orbit points satisfy `e_{rho1+k delta} <= min(L, e1+kD)` by the imported Lipschitz/induction bound, the remaining `L-m` positions are at most `L`, so `L^2 - Q <= (L-m)L + sum_{k=0}^{m-1} min(L, e1+kD)`, rearranging gives the claim. Algebra and capping are correct. Independent re-derivation matches.
- **Lemma N2 (combined lower bound).** `Q >= max(2L - a + R_ub, R_fullorbit)`. Both constituents are proved (orbitnext Lemma 2 gives `Q + a >= 2L + R_ub`; Lemma N1 gives `Q >= R_fullorbit`), so `Q` is at least their maximum. Correct.
- **Lemma N3 (orbit mass upper bound).** `Q <= L^2 - m e1`: the `m` orbit points are each at least the global minimum `e1`, and the non-orbit terms are nonnegative, so `L^2 - Q >= m e1`. Combined with Lemma N1, `R_fullorbit <= L^2 - m e1`. Correct.
- **Lemma N4 (flat minimum along the orbit).** For `e2s > e1` and `D > 0`, integers `k` with `0 <= k <= floor((e2s-1-e1)/D)` give `e1 + kD < e2s`, hence by Lipschitz `e_{rho1+k delta} <= e1 + kD < e2s`; since `e2s` is the second sorted profile value, `e1` has multiplicity 1 and no value lies strictly between, so each such orbit point equals `e1`. Count `min(m, floor((e2s-1-e1)/D)+1)` is correct (capped by orbit size).
- **Lemma N5 (combined necessary conditions).** Combines N1–N4 with orbitnext results without adding assumptions. Correct.

**Consistency with imported notes.**

- `bl-logclose-orbit-506.md`: `D_g(delta) <= e1+e2 < tau_*(L)`, `D_g(delta) >= 2`, orbit size `m = L/gcd(L,delta)`, subadditivity and Lipschitz along the orbit, value bound `e_{rho1+k delta} <= e1 + kD`. All used exactly as stated; in particular the `>= 2` lower bound is respected (verifier uses threshold 2).
- `bl-logclose-orbitnext-506.md`: universal floor `Q >= 2L - tau_*(L)+1` (Lemma 1), `Q + a >= 2L + R_ub` (Lemma 2), `m = 2` threshold (Lemma 3), close-point count (Lemma 4), small-gcd `R_full` growth (Lemma 5). Reused without reintroducing any repaired/removed claim.
- `bl-logclose-profile-506.md`: sum identity `sum_rho e_rho = L^2 - Q`, bounds `e_(1) < d_log(L)`, `e_(2) < d2_log(L)`, `e_(1)+e_(2) < tau_*(L)`, polarization. Used only through the cited propositions.

### 2. Sufficient conditions / obstructions clearly labeled

**Verdict:** PASS with repairs (R-BLON2-1, R-BLON2-2)

Each lemma is labeled `[proved]` or `[proved + arithmetic]`-style, and Sections 4–5 state explicitly that these are necessary conditions, not failure certificates, with no emptiness/closure claim and no Lean-checked statement. The one labeling slip is the claim that Lemma N1 is "weaker than" the orbitnext Lemma 2 bound (see R-BLON2-1); and the tie case overstates the on-orbit flat count (see R-BLON2-2).

### 3. Run `python3 -I docs/research/verify_506_bl_logclose_orbitnext2.py`; confirm non-vacuous

**Verdict:** PASS

- `python3 -I docs/research/verify_506_bl_logclose_orbitnext2.py` prints `OK: 3494053 checks`.
- `python3 -I docs/research/verify_506_bl_logclose_orbitnext2.py --mutate` prints `MUTATION FAIL` and exits 1 (representative failures: `N4 flat minimum count` and `N2 combined lower` on `L=3`), confirming the checks are exact and non-vacuous.
- Independent re-derivation of N1–N4 (full-orbit reduction, combined lower, orbit-mass upper, combined `R_fullorbit <= L^2 - m e1`, and flat-minimum count) for exhaustive `L = 2..5` and seeded `L = 6..32` agrees with the verifier.

### 4. No closure claim / no scope drift

**Verdict:** PASS

The note keeps "No claim that Family I is empty", "No closure of the B=L residual or of milestone 2", "No general lower bound", "No Lean-checked statement", "No leaf label upgrade", and references the scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Epsilon is exactly `1/20` throughout; no other noise rate is considered.

### 5. `python3 scripts/check-research-docs.py`

**Verdict:** PASS (to be re-run after adding this audit note; see final commit).

## Repairs

### R-BLON2-1 (wording, non-mathematical)

**Location:** `bl-logclose-orbitnext2-506.md`, Lemma N1 scope note and Section 4 ("Full-orbit floor").

The note states that Lemma N1 is "weaker than `Q + a >= 2L + R_ub` (Lemma 2 of orbitnext)" and "therefore weaker". This is not uniformly true: the N1 lower bound is `R_fullorbit = (L-e1) + (L-e1-D) + R_ub` (when the first two terms are positive), whereas the orbitnext bound is `2L - e1 - e2s + R_ub`. Neither dominates in all regimes (e.g. when `D` is large relative to `e2s - e1`, N1 can be the stronger bound). The mathematical content and the verifier are unaffected because Lemma N2 takes the maximum.

**Repair:** rephrase as "not uniformly comparable to the orbitnext Lemma 2 bound: it keeps the first two orbit points under their Lipschitz caps instead of replacing them by the exact values `e1, e2s`; Lemma N2 takes the maximum of the two lower bounds."

### R-BLON2-2 (wording, non-mathematical)

**Location:** `bl-logclose-orbitnext2-506.md`, Lemma N4, tie case.

The note claims that if `e2s = e1` (a tie at the minimum), "the flat count is at least the multiplicity of `e1`, which is `>= 2`". The multiplicity `>= 2` is a property of the *global* profile, not of the orbit: the second minimizer need not lie on the orbit `O_delta`. The on-orbit flat count is only guaranteed to be at least 1 (rho1 itself) in the tie case.

**Repair:** state "if `e2s = e1`, then `N_flat >= 1` trivially (rho1 is a minimizer on the orbit); the global multiplicity of `e1` is at least 2, but those minimizers need not lie on the orbit." The verifier already uses the conservative guarantee `guar_flat = 1` in this case, so no verifier change is required.

No further repairs are required: the inequalities, bounds, and verifier are correct as audited.

## Ledger

**Question:** Independent audit of the B=L log-close orbitnext2 packet (obstruction/inequality, sufficient-condition/obstruction labeling, verifier non-vacuity, scope, docs integrity).

**Result:** PASS with repairs R-BLON2-1 and R-BLON2-2 (wording only); Lemmas N1–N5 are mathematically correct and consistent with the imported orbit/profile/orbitnext notes; verifier passes (`OK: 3494053 checks`) and is non-vacuous under `--mutate`; no closure claim or scope drift.

**Epistemic class:** [proved] for the audit's mathematical checks (elementary counting/triangle inequality plus imported propositions); [numerical] for the small-L/seeding coverage; no Lean-checked statement.

**Assumptions:** Scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon = 1/20`; imported Lemma S, profile, orbit, and orbitnext propositions; `g, S in P_L` primitive, `L >= 2`.

**Evidence:** `python3 -I docs/research/verify_506_bl_logclose_orbitnext2.py` -> `OK: 3494053 checks`; `--mutate` -> `MUTATION FAIL` (exit 1); `python3 scripts/check-research-docs.py` -> passed.

**Failed approaches:** none new; this packet is an audit, not a new construction.

**Recommended next packet:** Constrain `D` via the forced flat orbit and test compatibility with primitivity; combine with the Family II spread case for a unified residual treatment.

**Branch:** `research/506-s51-bl-logclose-orbitnext2-audit-20261229`
**Commit:** (this commit)
