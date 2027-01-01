# BAL pair-meter boundary 29: combined AA+CC route-D exact Bernstein boundary on BAL-AC (#506 M2, epsilon=1/20)

**Status.** Exact small checked step (sharp obstruction/certification boundary for one explicit family, combined route-D channel). No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of common length L, the estimator receives neither h nor B, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. Only the M2 BAL pair-meter budget question below is in scope.

"BAL" here means the balanced-letter dominant-run single-letter-obstructed family in the XREP-RM sense ([bal-meter-506.md](bal-meter-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)): `P=AC`, `p=2`, `delta_A=delta_C=0`.

## 0. Question

[bal-pairmeter-routeD-exact-boundary-506.md](bal-pairmeter-routeD-exact-boundary-506.md) gives the exact Lemma-CMB route-D Bernstein boundary for the single `AA` pair on BAL-AC and explicitly names the remaining gap: "Combining the `AA` and `CC` route-D channels ... is a separate packet; this note covers the single `AA` route-D channel only." [bal-pairmeter-combined-exact-boundary-506.md](bal-pairmeter-combined-exact-boundary-506.md) gives the analogous exact boundary for the combined `AA+CC` route-A certificate. This note closes that named combined-route-D gap by giving the exact Lemma-CMB AA+CC route-D boundary as an explicit quadratic in `t`, with a floor obstruction, a boundary-tight witness, and the resulting certified subclass. This is a sharper parameterization of the same absent-pair set, not a closure of BAL.

## 1. Sources

- [bal-pairmeter-routeD-exact-boundary-506.md](bal-pairmeter-routeD-exact-boundary-506.md) (single-AA route-D exact boundary; named remaining gap).
- [bal-pairmeter-combined-exact-boundary-506.md](bal-pairmeter-combined-exact-boundary-506.md) (combined AA+CC route-A exact boundary).
- [bal-pairmeter-combined-placement-506.md](bal-pairmeter-combined-placement-506.md) (placement-independence of the combined certificate).
- [bal-pairmeter-combined-certified-subclass-506.md](bal-pairmeter-combined-certified-subclass-506.md) (combined certified subclass).
- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) (Lemma CMB / combined budget).
- [bal-meter-506.md](bal-meter-506.md) (Lemma PM, BAL witness).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock).

## 2. Setup

Use Lemma PM/CMB notation [imported]. Fix `rho = 3307/3136`, `R = 59/56`, `c_B = 1/52500`, `ln8192 := ln(8192)`, `p = 2`, `L >= 2`, `m = p*floor((L-1)/p)`. The combined channel constant is `V2_combined := V2({AA,CC}) = 1.1130441254945858...` (finite channel evaluation; see [bal-pairmeter-combined-exact-boundary-506.md](bal-pairmeter-combined-exact-boundary-506.md), block A / [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md)).

For the BAL-AC word `S_{w,t}=A^{t+1}C^{t+1}(AC)^{w-t-1}` (`w>=2`, `1<=t<=w-1`, `h=2w`) [imported], the pairs `AA,CC` are absent from the run word `P=AC`, so `n_AA=n_CC=0`, `n_Q=0`, `f_AA=f_CC=t`, `f_Q=2t`, and `delta_Q = p*f_Q - n_Q*h = 4t != 0` for `Q={AA,CC}`.

Route-A and route-D classification (explicit, to avoid the route-D/route-A misclassification recorded in [bal-pairmeter-routeD-vs-combined-hold-506.md](bal-pairmeter-routeD-vs-combined-hold-506.md)): by Lemma PM(5), route A applies because the pairs are absent from every run word and `f_Q>=1`. By Lemma PM(6), route D also applies for `J=1` because `delta_Q != 0` and the spatial condition is automatic: `V_Q <= f_Q^2/(h*m) = 4t^2/(h*m)` (Lemma PM(5)/Lemma PI, universal absent-pair bound), hence `m*V_Q <= 4t^2/h <= 16t^2 = delta_Q^2` for `h>=1`. The two routes use different precision targets and recovery contracts: route A uses `|Z_Q^ - f_Q/h| <= f_Q/(3h^2)` and recovers `h` directly by `h^ = f_Q/z^` (`|h^-h|<1/2` when `h>=2`); route D uses the looser `|Z_Q^ - f_Q/h| <= |delta_Q|/(3h^2) = 4t/(3h^2)` and recovers `w` via `h^ = delta_Q/(p*z^ - n_Q) = f_Q/z^` and rounding `w=round((h^-C)/p)` under the PM(6) margin condition (needs known `C,p` and the `p<h/2` or `p<=h/4` hypothesis). This note computes the route-D Bernstein boundary only; it does not claim the route-A recovery contract.

The route-D variance bound is `Var(Z_Q | S) <= 3*V2_combined/m + f_Q^2/(h*m) = 3*V2_combined/m + 4t^2/(h*m)`, the per-position range bound is `|Q|*R^2+1 = 2*R^2+1`, and the precision target is `|delta_Q|/(3*h^2) = 4*t/(3*h^2)`. Define the route-D residual budget and quadratic coefficients:

`D_D(h,L,p) := c_B*h^4/(L*ln8192) - (9/2)*h^3/m`,

`A_combD(h,m) := 27*V2_combined*h^4/(8*m)`,

`B_combD(h) := (2*R^2+1)*h^2/2`.

The Lemma-CMB route-D sufficient count is within budget `c_B*h^4/L` iff

`D_D(h,L,p) >= A_combD(h,m)/t^2 + B_combD(h)/t`.

(Algebra: `eps=4t/(3h^2)`, `eps^2=16t^2/(9h^4)`, Bernstein gives `c_B*h^4/L >= ln8192*h^4*(27*V2_combined/(8*m*t^2) + 9/(2*h*m) + (2*R^2+1)/(2*t*h^2))`, which rearranges to the displayed inequality.)

## 3. Exact boundary

**Proposition COMBINED-ROUTE-D-BOUND (exact combined AA+CC route-D Bernstein boundary on BAL-AC).** [proved algebra + finite arithmetic] Let `S_{w,t}` be BAL-AC, `h=2w`, `L>=2`, `p=2`.

1. *All-t floor obstruction.* If `D_D(h,L,p) <= 0` (equivalently `h <= H_D(L,p) := 9*L*ln8192/(2*m*c_B) = H_floor(L,p)/4`), then no `t>=1` satisfies the Lemma-CMB route-D combined certificate.

2. *Exact certified boundary.* If `D_D(h,L,p) > 0`, the Lemma-CMB route-D combined certificate holds iff

   `D_D*t^2 - B_combD(h)*t - A_combD(h,m) >= 0`,

   equivalently

   `t >= t_star_combD(h,L,p) := ceil((B_combD(h) + sqrt(B_combD(h)^2 + 4*A_combD(h,m)*D_D(h,L,p))) / (2*D_D(h,L,p)))`.

   The positive real root is unique.

3. *Monotone obstruction side.* For fixed `L,p` and fixed `t`, failure at `h` with `D_D<=0` is the floor obstruction; for fixed `h` with `D_D>0`, the feasible set is an upper tail `{t_star_combD, ..., w-1}`.

4. *Sharpness on witness scales.* For `L=1000, p=2, m=998`:

   - `h = 10^7` (`h>H_D`, `D_D>0`): `t_star_combD = 1505`; indeed `t=1504` fails and `t=1505` passes the exact Lemma-CMB route-D inequality (boundary-tight). This is strictly below the single-AA route-D boundary `3008` and the combined route-A boundary `6967` at the same `(h,L)`.
   - `h = 2*H_floor = 17,064,756` (integerized, `H_floor = 18*ln8192*L/(m*c_B)`): `t_star_combD = 1427`, strictly below the single-AA route-D boundary `2852` and the combined route-A boundary `3775` at the same `h`.
   - `h = 2,133,096` (just above `H_D`): `t_star_combD = 1,574,312`, which exceeds `w-1 = 1,066,547`; hence no BAL-AC combined route-D certificate exists just above the route-D floor at this `L`.

*Proof.* (1) When `D_D<=0`, the right side `A_combD/t^2 + B_combD/t` is positive for `t>=1`, so the inequality cannot hold; equivalence with `h<=H_D` is the same rearrangement as the route-D single-AA floor. (2) For `D_D>0`, multiply `D_D >= A_combD/t^2 + B_combD/t` by the positive `t^2` to get the equivalent quadratic `D_D*t^2 - B_combD*t - A_combD >= 0`; since `A_combD>0` and `D_D>0`, the quadratic has one negative and one positive real root, so the integer solutions are exactly the upper tail from its ceiling. (3) is immediate from (1)-(2). (4) is finite arithmetic (verifier block C). QED.

## 4. Corollary (exact combined-route-D-certified BAL-AC subclass)

**Corollary COMBINED-ROUTE-D-CERT.** [proved by Proposition COMBINED-ROUTE-D-BOUND + Lemma PI] For fixed `L>=2, p=2` and any BAL-AC word `S_{w,t}` with `h=2w > H_D(L,p)`, the combined AA+CC Lemma-CMB route-D Bernstein certificate is certified within budget `c_B*h^4/L` iff `t >= t_star_combD(h,L,p)`. Therefore the exact combined-route-D-certified BAL-AC subclass is

`{ S_{w,t} : w>=2, 1<=t<=w-1, 2w>H_D(L,p), t>=t_star_combD(2w,L,p) }`;

it is empty when the floor fails or when `t_star_combD(2w,L,p) > w-1`.

The bound is placement-independent: by [bal-pairmeter-combined-placement-506.md](bal-pairmeter-combined-placement-506.md) (Lemma PI) the spatial bound uses only `f_Q`, `h`, `L`, `m` and the universal absent-pair bound, so the threshold applies to every BAL-AC word with the stated counts (same run word `P=AC`, any placement of the `AA/CC` occurrences in the tail), subject to the primitivity and singleton-`L`-spectrum fibre conditions of the scope lock.

This certificate is strictly less demanding than the single-AA route-D certificate and the combined AA+CC route-A certificate on the displayed scales (`1505 < 3008 < 6967` at `(10^7,1000)`). It does not enlarge the floor: `H_D` is the same as the single-AA route-D floor.

## 5. What this does not show

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No claim that the route-D certificate is optimal among statistics; this is a boundary for the Lemma-CMB combined route-D certificate form only.
- No claim about route-A recovery being superseded: route D uses a looser precision target but a different recovery contract (winding count, needs known `C,p` and PM(6) margin). The note does not assert direct `h`-recovery from the route-D margin alone.
- No claim about common pairs, larger alphabets, or non-BAL-AC balanced families.
- No claim that the empty/nonempty boundary above has been characterized for all `L`; only the displayed finite instantiations are checked.
- No Lean proof.

## 6. Verifier

[verify_506_bal_pairmeter_boundary29.py](verify_506_bal_pairmeter_boundary29.py) (stdlib, `python3 -I`). It checks: [A] constants, `V2_combined`, `H_D`, and floor arithmetic; [B] BAL-AC family identities and route-A/route-D preconditions on sampled parameters; [C] exact boundary arithmetic (floor obstruction, quadratic root, boundary-tight witness `1504/1505`, `2*H_floor` comparison with single-AA route-D and combined route-A, just-above-floor emptiness); [D] quadratic/original inequality equivalence and monotone tail on sampled cases; [L] local links and the no-closure marker. `--mutate` makes one block fail and exits 1.

## 7. Ledger

- Question: give one explicit certified BAL subclass/family or sharp obstruction, explicit, for the BAL pair meter in XREP-RM / BL-balanced residual (#506 M2), closing the combined AA+CC route-D gap named by the single-AA route-D exact-boundary note.
- Result: for the BAL-AC family, the Lemma-CMB combined AA+CC route-D certificate has an exact quadratic boundary: obstructed for all `t` when `h <= H_D = H_floor/4`; otherwise certified iff `t >= t_star_combD(h,L,p) = ceil((B_combD + sqrt(B_combD^2 + 4*A_combD*D_D))/(2*D_D))`, with `D_D = c_B*h^4/(L*ln8192) - (9/2)*h^3/m`, `A_combD = 27*V2_combined*h^4/(8*m)`, `B_combD = (2*R^2+1)*h^2/2`. At `L=1000,p=2`: `h=10^7` is boundary-tight at `1505` (`1504` fails), strictly below single-AA route-D `3008` and combined route-A `6967`; `h=17,064,756` gives `1427` (below `2852` / `3775`); `h=2,133,096` (just above `H_D`) is empty (`1,574,312 > 1,066,547`).
- Epistemic class: proved algebraic equivalence and finite numerical instantiation.
- Assumptions: scope lock of #506 M2; imported Lemma PM/CMB/BAL-AC/Lemma PI.
- Evidence: this note, `python3 -I docs/research/verify_506_bal_pairmeter_boundary29.py`.
- Failed approaches: none (sharp boundary note; no closure attempted).
- Recommended next packet: a non-Bernstein or non-pair-indicator statistic for below-floor / small-signal BAL instances with an explicit budget comparison; or an exact boundary for a different combined route-D family where the route-D floor is the active obstruction.
