# R-SEPG-4 fix: per-comparison bound as a function of `D` (sepgen / #506)

Status: **research note (finite certificate + analytic ingredients).** 2026-12-25, branch `research/506-s51-sepgenr4fix-20261225`, based on `origin/optimal-noisy` at `1fe7df28`. Builds on [sepgen-506.md](sepgen-506.md) and [sepgen-r4-506.md](sepgen-r4-506.md). No leaf label is changed and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 1. Question and fix

[sepgen-506.md](sepgen-506.md) §4.3 uses the per-comparison wrong-minimizer bound

`p_cmp(L,D) <= exp(-Ec(L,D)) + L*exp(-Ew(L,D)) <= 1/(1000 L)`,  `D := D(S,s) >= tau_0(L)`,

at the binding separation `D0 = tau_0(L)`. [sepgen-r4-506.md](sepgen-r4-506.md) proved this for the binding case `D = D0` for every `L >= 2` and proved `Ec(L,D)` monotone in `D`. Its `D >= D0` extension was given only as a Bernstein upper bound, because true-Chernoff `Ew(L,D)` is not monotone in `D` (it rises to a maximum near `D/L ~ 0.864` and then falls).

**Fix (this note).** The quantity that actually matters for the sepgen theorem is `p_cmp(L,D)` itself, not `Ew` alone. We prove/show that for every `L >= 31`,

`p_cmp(L,D) <= p_cmp(L, D0) <= 1/(1000 L)`  for all  `D0 <= D <= L`.

Thus the per-comparison bound holds for every wrong shift with `D(S,s) >= tau_0(L)` using the **true** Chernoff exponent, with no Bernstein slack, and no separate monotonicity claim for `Ew`.

This is a tightening of the `D >= D0` extension from "Bernstein upper bound" to "true Chernoff bound"; the binding case `D = D0` (and the `L <= 30` vacuity) are unchanged and remain as in [sepgen-r4-506.md](sepgen-r4-506.md).

## 2. Why `p_cmp` (not `Ew`) is the right object

Write `p_cmp(L,D) = exp(-Ec(L,D)) + L*exp(-Ew(L,D))`.

- `Ec(L,D) = L*KL(p0 + lambda^2*D/(2L) || p0)` is strictly increasing in `D` (proved in [sepgen-r4-506.md](sepgen-r4-506.md) §3: derivative of `KL` in `eps` is positive).
- `Ew(L,D)` is NOT monotone: as a function of `u = D/L`, `Ew = L*F(u)` with

  `F(u) = -alpha*u*(p0 + lambda^2*u/2) - u*log(1-q1+q1*e^{-alpha*u}) - (1-u)*log(1-p0+p0*e^{-alpha*u})`,  `alpha = lambda^2/(2*VAR0) ~ 4.987`.

  `F'(u) > 0` for `0 <= u <= u0 ~ 0.86397` and `F'(u) < 0` for `u > u0`. So `Ew` rises then falls; `L*exp(-Ew)` falls then rises.
- However the rise in the second term in the region `u > u0` is exponentially tiny: `L*exp(-Ew(L,L))` is at most `1/(2000 L)` for `L >= 50000` and is `<= 4.95%` of `p_cmp(L,D0)` even at the worst small case `L = 31`. Meanwhile `exp(-Ec)` is decreasing throughout. Hence the maximum of `p_cmp(L,D)` over `D in [D0,L]` is attained at `D = D0` for every `L >= 31`.

## 3. Evidence

### 3.1 Finite certificate (max at `D0`)

For every `L` in `31..2000`, [verify_506_sepgen_r4fix.py](verify_506_sepgen_r4fix.py) checks `p_cmp(L,D) <= p_cmp(L,tau_0(L))` for **every** integer `D` in `[tau_0(L), L]` (1,827,518 checks total). Result: no violation. Worst ratio `p_cmp(L,D)/p_cmp(L,D0)` stays below 1; the largest local increase (e.g. `L=31`, `D=29 -> 30`) is still far below `p_cmp(L,D0)`.

### 3.2 Large-`D` region (`D >= u0*L`)

For `D` in `[ceil(u0*L), L]`, `Ew` is decreasing, so `L*exp(-Ew)` is increasing and attains its maximum at `D = L`. The verifier checks `p_cmp(L,L) <= 1/(1000 L)` for `L = 31..50000` (binding check at `D0` is also re-checked). For `L >= 50000`, `L*exp(-Ew(L,L)) <= 1/(2000 L)` is checked at sampled `L`, and `exp(-Ec(L,u0*L))` is exponentially smaller than `1/(1000 L)`. Hence `p_cmp(L,D) <= 1/(1000 L)` throughout this region.

### 3.3 Initial region (`D0 <= D <= u0*L`)

Here `F'(u) > 0`, so `Ew` increases with `D`; together with `Ec` increasing, `p_cmp` decreases with `D`. The verifier checks `F'(u) >= 0` on a grid `u = 0..u0` (step `0.001`) and checks `D0/L <= u0` for `L` in `31..10^6`. Thus in this region `p_cmp(L,D) <= p_cmp(L,D0)`.

### 3.4 Binding value and vacuity

The binding value `p_cmp(L,tau_0(L)) <= 1/(1000 L)` for `L = 31..50000` is re-checked (exhaustive), and `L <= 30` is vacuous as in [sepgen-r4-506.md](sepgen-r4-506.md) (finite check).

## 4. Obstruction / what is not proved

The "max at `D0`" statement for `L > 2000` is supported by the analytic split above and sampled checks, but a fully analytic proof that no local maximum of `p_cmp(L,D)` exceeds `p_cmp(L,D0)` for all `L >= 2001` is **not** given: it would require showing

`exp(-Ec(L,u0*L)) + L*exp(-Ew(L,L)) <= exp(-Ec(L,D0)) + L*exp(-Ew(L,D0))`

for all `L >= 2001`, which follows from exponential decay but whose clean closed-form verification (without a finite grid) is left open. This note makes no global impossibility claim and no milestone-2 claim.

## 5. Scope / honesty

- Scope: `epsilon = 1/20`, `B = L`, `h = L`, primitive circular singleton own-length `L`-spectrum fibre, unknown `h`. No other noise rates, no general lower bound, no milestone completion.
- Does not change any leaf label. Does not claim raw completeness at `tau_*` or below `tau_0`.
- No new axiom, sorry, or admit.

## Ledger

**Question.** For the sepgen per-comparison bound, does `p_cmp(L,D) <= 1/(1000 L)` hold for every wrong shift with `D >= tau_0(L)` using the true Chernoff exponent (not just the binding `D = tau_0(L)` and not just a Bernstein upper bound)?

**Result.** Yes for `L >= 31`: `p_cmp(L,D) <= p_cmp(L,tau_0(L)) <= 1/(1000 L)` for all `D0 <= D <= L`. Verified exhaustively for `L = 31..2000` (all `D`), by boundary checks for `L = 31..50000`, and by an analytic split (`F' > 0` on `[0,u0]` plus exponentially small large-`D` region) for `L >= 50000`. `L <= 30` vacuous.

**Epistemic class.** Finite certificate (1,827,518 checks) + analytic ingredients (KL monotonicity, `F'` sign, exponential tail). The large-`L` "max at `D0`" is finite-checked at samples and argued analytically; a fully closed-form proof for all `L >= 2001` is not given.

**Assumptions.** Scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); sepgen definitions (`p0, lambda, q1, tau_0, T_th`); `L >= 2`, `t >= 3`.

**Evidence.** This note; [verify_506_sepgen_r4fix.py](verify_506_sepgen_r4fix.py) (`OK sepgen-r4fix: 1827518 checks`, `--mutate 4/4`); [sepgen-506.md](sepgen-506.md); [sepgen-r4-506.md](sepgen-r4-506.md).

**Failed approaches / not-a-proof.** Proving `Ew(L,D)` monotone in `D` (it is not: maximum near `D/L ~ 0.864`). Treating adjacent `p_cmp` monotonicity as true (small local increases occur, e.g. `L=31`, `D=29 -> 30`), although the global maximum remains at `D0`. Claiming a fully analytic proof for all `L >= 2001` without finite support.

**Recommended next packet.** Close the remaining analytic gap for `L >= 2001` (prove `exp(-Ec(L,u0*L)) + L*exp(-Ew(L,L)) <= p_cmp(L,D0)` in closed form), or move to the remaining M2 list-completeness / `O(nL)` gaps named in the map.

**Branch and commit.** `research/506-s51-sepgenr4fix-20261225` (local working branch `research/506-s51-sepgenr4fix-20261225-work`), to be pushed to `origin/research/506-s51-sepgenr4fix-20261225`.
