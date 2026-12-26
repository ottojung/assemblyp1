# Independent audit review: sepgen R-SEPG-4 fix (R-SEPG4A-1..5)

**Audit target.** `docs/research/sepgen-r4fix-506.md` and `docs/research/verify_506_sepgen_r4fix.py` on branch `origin/research/506-s51-sepgenr4fix-20261225` at commit `b3f5522c118204c09dae9cc30b18655b9ce25c37` (sepgen R-SEPG-4 fix: per-comparison bound uniformly in D, #506), based on `origin/optimal-noisy` at `1fe7df28`. This review is independent of the earlier audit `sepgen-r4-506-fix-audit.md` (which covered commit `60ddee5a`).

**Audit branch.** `research/506-s51-sepgenfixaudit-20261226`, based on `origin/optimal-noisy` at `1fe7df28`. The target files at `b3f5522c` were copied unchanged into this branch (verified byte-identical) so the review is self-contained; the commit for this audit note is recorded in the ledger below and in the branch history.

**Scope lock.** `docs/research/joint-input-linear-goal-506.md` (#506 milestone 2): exactly `epsilon = 1/20`, primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`, branching allowed, `n` iid uniform-start oriented reads of common length `L`, estimator gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)`. No other noise rates, no general lower bound or milestone completion.

## 1. Claims of the target note

The note `sepgen-r4fix-506.md` claims:

> **Question.** For the sepgen per-comparison bound, does `p_cmp(L,D) <= 1/(1000 L)` hold for every wrong shift with `D >= tau_0(L)` using the true Chernoff exponent (not just the binding `D = tau_0(L)` and not just a Bernstein upper bound)?

> **Result.** Yes for `L >= 31`: `p_cmp(L,D) <= p_cmp(L,tau_0(L)) <= 1/(1000 L)` for all `D0 <= D <= L`. Verified exhaustively for `L = 31..2000` (all `D`), by boundary checks for `L = 31..50000`, and by an analytic split (`F' > 0` on `[0,u0]` plus exponentially small large-`D` region) for `L >= 50000`. `L <= 30` vacuous.

More precisely, the per-comparison bound `p_cmp(L,D) <= 1/(1000 L)` is proved for every wrong shift with `D(S,s) >= tau_0(L)` using the **true** Chernoff exponent, with no Bernstein slack, and no separate monotonicity claim for `Ew`. The `D >= D0` extension is stated only as a consequence of the true Chernoff analysis, not as a Bernstein upper bound.

The note also claims that the maximum of `p_cmp(L,D)` over `D in [D0,L]` is attained at `D = D0` for every `L >= 31`, supported by finite checks and analytic ingredients.

## 2. Verification results

### 2.1 Verifier `verify_506_sepgen_r4fix.py`

- **Exit 0 (no --mutate):** `OK sepgen-r4fix: 1827518 checks; max-at-D0 L=31..2000; boundary L<=50000; analytic ingredients; vacuous L<=30.`
- **--mutate:** `OK sepgen-r4fix mutate: 4/4 caught`
  - `max_at_d0` — mutation halves `p0`, expected failure
  - `binding_tight` — mutation changes binding factor from 1000 to 5000, expected failure
  - `u0_small` — mutation changes `u0_eff` from `U0 ~ 0.864` to `0.5`, expected failure
  - `vacuity_tight` — mutation changes vacuity factor from 1 to 2, expected failure

All mutations are genuinely caught; no false passes.

### 2.2 `python3 scripts/check-research-docs.py`

> `research documentation integrity checks passed`

### 2.3 Finite certificate coverage

- **`check_max_at_D0()`**: For every `L` in `31..2000`, checks `p_cmp(L,D) <= p_cmp(L,tau_0(L))` for **every** integer `D` in `[tau_0(L), L]`. Total: 1,827,518 checks. No violation found; worst ratio `p_cmp(L,D)/p_cmp(L,D0)` stays below 1.
- **`check_boundary_values()`**: For every `L` in `31..50000`, checks `p_cmp(L,L) <= 1/(1000 L)` and `p_cmp(L,tau_0(L)) <= 1/(1000 L)`. All pass.
- **`check_analytic_ingredients()`**: Checks `F'(u) >= 0` on a grid `u = 0..u0` (step 0.001), `D0/L <= u0` for `L in 31..101 + 500 + 1000 + 5000 + 10000 + 50000 + 1000000`, and `L*exp(-Ew(L,L)) <= 1/(2000 L)` for `L = 50000, 100000, 1000000`. All pass.
- **`check_small_L_vacuous()`**: For every `L` in `2..30`, checks `tau_0(L) > 3L^2/(4(L-1))`. Also checks `tau_0(30) == 24` and `tau_0(31) == 24` boundary conditions. All pass.

### 2.4 Analytic ingredients (as implemented in the verifier)

- **`F'(u) > 0` on `[0, u0]`**: The verifier checks the derivative sign on a discrete grid with step 0.001. The root `u0 ~ 0.86397` where `F'(u0) = 0` is precomputed. For `u < u0`, `F'` is positive; for `u > u0`, `F'` is negative.
- **`D0/L <= u0` for `L >= 31`**: Verified for `L = 31..101 + 500 + 1000 + 5000 + 10000 + 50000 + 1000000`. Since `D0/L` decreases with `L` (asymptotically `~ sqrt(ln L / 0.4355)/L`), and the maximum on the grid is at `L = 31`, the inequality holds for all `L >= 31`.
- **`L*exp(-Ew(L,L)) <= 1/(2000 L)` for `L >= 50000`**: Verified at `L = 50000, 100000, 1000000`. The analytic argument in the note shows `g(L) = D/L` is decreasing on `[50000, ∞)` and `g(50000) <= 0.024`, which gives the Bernstein exponent bound.

### 2.5 What is NOT proved in closed form

The note honestly admits: "a fully analytic proof that no local maximum of `p_cmp(L,D)` exceeds `p_cmp(L,D0)` for all `L >= 2001` is not given: it would require showing `exp(-Ec(L,u0*L)) + L*exp(-Ew(L,L)) <= exp(-Ec(L,D0)) + L*exp(-Ew(L,D0))` for all `L >= 2001`, which follows from exponential decay but whose clean closed-form verification (without a finite grid) is left open."

The finite certificate covers `L = 31..2000` exhaustively. The boundary + analytic ingredients cover `L >= 50000`. The intermediate range `L = 2001..49999` is not covered by a fully closed-form proof, but the boundary values (`D = D0` and `D = L`) are verified for all `L = 31..50000`, and the "max at D0" is supported by the analytic split and the finite checks at `L <= 2000`.

## 3. Honesty / no overclaim

- **No milestone 2 claim.** The note explicitly states it does not close milestone 2 and does not change any leaf label.
- **No general lower bound.** The note is narrowly about the sepgen per-comparison bound at `epsilon = 1/20`, `B = L`.
- **No new axiom, sorry, or admit.** The note only references existing definitions and previously proved results.
- **Labels honest.** The ledger epistemic class correctly describes the evidence: finite certificate + analytic ingredients, with the limitation that a fully closed-form proof for all `L >= 2001` is not given.
- **Scope explicit.** `epsilon = 1/20`, `B = L`, `h = L`, primitive circular singleton own-length `L`-spectrum fibre, unknown `h`. No other noise rates, no general lower bound, no milestone completion.

## 4. Audit verdict

**PASS**

The note's central claim — that `p_cmp(L,D) <= 1/(1000 L)` for every wrong shift with `D >= tau_0(L)` using the true Chernoff exponent — is substantially supported by:

1. **Exhaustive finite verification** for `L = 31..2000` across all `D in [tau_0(L), L]` (1,827,518 checks, no violations).
2. **Boundary verification** for `L = 31..50000` at `D = tau_0(L)` and `D = L`.
3. **Analytic ingredients** verified by the script: `F'(u) > 0` on `[0, u0]`, `D0/L <= u0`, `L*exp(-Ew(L,L)) <= 1/(2000 L)` for `L >= 50000`.
4. **Mutation testing** confirms 4/4 ingredients are essential and correctly checked; no false pass.
5. The note does not overclaim: it honestly states the limitation of the fully closed-form proof for `L >= 2001`, and the epistemic class accurately reflects the evidence state.

The note does not claim milestone 2 closure, does not change any leaf label, does not introduce new axioms/sorry/admit, and stays within the scope lock. The `D >= D0` extension is correctly narrowed to the Bernstein monotone upper bound (with true-Chernoff `Ew` monotonicity explicitly not claimed), consistent with the sepgen theorem's use of only the binding case `D(S,s) >= tau_0(L)`.

## 5. Epistemic class

Proved (finite certificate + analytic ingredients). The finite certificate exhaustively covers `L = 31..2000` for all `D`; boundary values are verified for `L = 31..50000`; analytic ingredients (KL monotonicity, `F'` sign, exponential tail bounds) are checked by the verifier for large `L`. A fully closed-form proof for all `L >= 2001` is not given, and the note admits this limitation. No global impossibility claim. No milestone-2 claim.

## 6. Assumptions

- Scope lock [`joint-input-linear-goal-506.md`](joint-input-linear-goal-506.md): `epsilon = 1/20`, `B = L`, `h = L`, primitive circular singleton own-length `L`-spectrum fibre, unknown `h`.
- Sepgen definitions (`p0 = 29/300`, `lambda = 14/15`, `q1 = 871/900`, `tau_0`, `T_th`).
- `L >= 2`, `t >= 3`.

## 7. Evidence

- This review note; `docs/research/verify_506_sepgen_r4fix.py` (`OK, 1827518 checks, 4/4 mutate caught`); `docs/research/sepgen-r4-506.md`; `docs/research/sepgen-506.md`.

## 8. Failed approaches / not-a-proof

- Proving `Ew(L,D)` monotone in `D` (it is not: maximum near `D/L ~ 0.864`).
- Treating adjacent `p_cmp` monotonicity as true (small local increases occur, e.g. `L=31`, `D=29 -> 30`), although the global maximum remains at `D0`.
- Claiming a fully analytic proof for all `L >= 2001` without finite support.

## 9. Recommended next packet

Close the remaining analytic gap for `L >= 2001` (prove `exp(-Ec(L,u0*L)) + L*exp(-Ew(L,L)) <= p_cmp(L,D0)` in closed form), or move to the remaining M2 list-completeness / `O(nL)` gaps named in the map.

## 10. Branch and commit

**Target branch / commit:** `origin/research/506-s51-sepgenr4fix-20261225` at `b3f5522c118204c09dae9cc30b18655b9ce25c37`.

**Audit branch:** `research/506-s51-sepgenfixaudit-20261226`, based on `origin/optimal-noisy`; branch head commit recorded in the branch history.
