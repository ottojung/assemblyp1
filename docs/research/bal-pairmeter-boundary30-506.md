# BAL pair-meter boundary 30: combined AC+CA route-D exact Bernstein boundary on BAL-AC (#506 M2, epsilon=1/20)

**Status.** Exact small checked step (sharp obstruction/certification boundary for one explicit family, complementary common-pair route-D channel). No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of common length L, the estimator receives neither h nor B, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. Only the M2 BAL pair-meter budget question below is in scope.

"BAL" here means the balanced-letter dominant-run single-letter-obstructed family in the XREP-RM sense ([bal-meter-506.md](bal-meter-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)): `P=AC`, `p=2`, `delta_A=delta_C=0`.

## 0. Question

[bal-pairmeter-boundary29-506.md](bal-pairmeter-boundary29-506.md) gives the exact Lemma-CMB route-D Bernstein boundary for the combined absent-pair channel `AA+CC` on BAL-AC. [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) also names the complementary run-word/common-pair channel `AC+CA` as a candidate (witness comparison row) but gives no exact parametric boundary note for it on the BAL-AC family. This note closes that named complement-channel gap: it gives the exact Lemma-CMB route-D Bernstein boundary for the combined `AC+CA` channel on BAL-AC, with the explicit spatial-variance identity that makes the boundary identical to boundary29's, plus the route/recovery-contract differences that make this a distinct certificate. This is a complement-channel identity/boundary, not a closure of BAL.

## 1. Sources

- [bal-pairmeter-boundary29-506.md](bal-pairmeter-boundary29-506.md) (AA+CC route-D exact boundary; same quadratic).
- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) (Lemma CMB / combined budget; AC+CA candidate row).
- [bal-pairmeter-routeD-exact-boundary-506.md](bal-pairmeter-routeD-exact-boundary-506.md) (single-AA route-D exact boundary).
- [bal-pairmeter-combined-exact-boundary-506.md](bal-pairmeter-combined-exact-boundary-506.md) (combined AA+CC route-A exact boundary).
- [bal-pairmeter-combined-placement-506.md](bal-pairmeter-combined-placement-506.md) (placement/spatial identity context for AA+CC).
- [bal-meter-506.md](bal-meter-506.md) (Lemma PM, BAL witness).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock).

## 2. Setup

Use Lemma PM/CMB notation [imported]. Fix `rho = 3307/3136`, `R = 59/56`, `c_B = 1/52500`, `ln8192 := ln(8192)`, `p = 2`, `L >= 2`, `m = p*floor((L-1)/p)`. The combined channel constant is `V2_combined := V2({AC,CA}) = V2({AA,CC}) = 1.1130441254945858...` (finite channel evaluation; verifier block A).

For the BAL-AC word `S_{w,t}=A^{t+1}C^{t+1}(AC)^{w-t-1}` (`w>=2`, `1<=t<=w-1`, `h=2w`) [imported], only letters `A,C` appear. The pair counts are `f_AC=f_CA=w-t=h/2-t`, `f_AA=f_CC=t`, and the run-word counts for `P=AC` are `n_AC=n_CA=1`, `n_AA=n_CC=0`. Therefore for `Q={AC,CA}`:

- `n_Q = 2`, `f_Q = h-2t`, `delta_Q = p*f_Q - n_Q*h = 2*(h-2t) - 2*h = -4t != 0`.
- Route A does **not** apply (it requires `n_{j,q}=0` for the run-word class; here `n_Q!=0`).
- Route D applies (Lemma PM(6), J=1, delta_Q != 0), subject to the spatial condition `m*V_Q <= delta_Q^2` and the PM(6) margin hypothesis.

This is the route-classification difference from boundary29: AA+CC is an absent-pair route-A/route-D channel (`n_Q=0`), while AC+CA is a common-pair route-D-only channel (`n_Q=2`).

## 3. Spatial-variance identity and route-D condition

**Lemma AC-CA-SV (complement spatial identity on BAL-AC).** [proved] On every BAL-AC word `S_{w,t}` (only A,C present), for every window start `s` and every window length `m`,

`cnt_{AC+CA}(s,m) = m - cnt_{AA+CC}(s,m)`, hence `V_{AC+CA} = V_{AA+CC} <= f_{AA+CC}^2/(h*m) = 4t^2/(h*m)`.

*Proof.* Every adjacent pair in a word over `{A,C}` is one of AA,AC,CA,CC, so the two indicators partition the `m` window pair positions: `cnt_{AC+CA}(s,m)+cnt_{AA+CC}(s,m)=m`. Taking means gives `f_{AC+CA}/h = 1-f_{AA+CC}/h`. Therefore `cnt_{AC+CA}(s,m)/m - f_{AC+CA}/h = -(cnt_{AA+CC}(s,m)/m - f_{AA+CC}/h)`, and squaring/averaging yields `V_{AC+CA}=V_{AA+CC}`. The upper bound is the universal absent-pair spatial bound (Lemma PM(5) / Lemma PI, [imported]) applied to AA+CC. QED.

Consequently the route-D spatial condition is automatic on BAL-AC: `m*V_{AC+CA} <= 4t^2 <= 16t^2 = delta_Q^2` (since `h>=1`).

## 4. Exact boundary

Define the same route-D residual budget and quadratic coefficients as boundary29:

`D_D(h,L,p) := c_B*h^4/(L*ln8192) - (9/2)*h^3/m`,

`A_combD(h,m) := 27*V2_combined*h^4/(8*m)` (with `V2_combined = V2({AC,CA})`),

`B_combD(h) := (2*R^2+1)*h^2/2`.

The route-D variance bound is `Var(Z_Q | S) <= 3*V2_combined/m + V_{AC+CA} <= 3*V2_combined/m + 4t^2/(h*m)`, the per-position range bound is `|Q|*R^2+1 = 2*R^2+1`, and the precision target is `|delta_Q|/(3*h^2) = 4*t/(3*h^2)`. The Lemma-CMB route-D sufficient count is within budget `c_B*h^4/L` iff

`D_D(h,L,p) >= A_combD(h,m)/t^2 + B_combD(h)/t`.

(Algebra is identical to boundary29: `eps=4t/(3h^2)`, `eps^2=16t^2/(9h^4)`, Bernstein gives `c_B*h^4/L >= ln8192*h^4*(27*V2_combined/(8*m*t^2) + 9/(2*h*m) + (2*R^2+1)/(2*t*h^2))`, which rearranges to the displayed inequality.)

**Proposition AC-CA-ROUTE-D-BOUND (exact combined AC+CA route-D Bernstein boundary on BAL-AC).** [proved algebra + finite arithmetic] Let `S_{w,t}` be BAL-AC, `h=2w`, `L>=2`, `p=2`.

1. *All-t floor obstruction.* If `D_D(h,L,p) <= 0` (equivalently `h <= H_D(L,p) := 9*L*ln8192/(2*m*c_B) = H_floor(L,p)/4`), then no `t>=1` satisfies the Lemma-CMB route-D combined AC+CA certificate.

2. *Exact certified boundary.* If `D_D(h,L,p) > 0`, the Lemma-CMB route-D combined AC+CA certificate holds iff

   `D_D*t^2 - B_combD(h)*t - A_combD(h,m) >= 0`,

   equivalently

   `t >= t_star_combD(h,L,p) := ceil((B_combD(h) + sqrt(B_combD(h)^2 + 4*A_combD(h,m)*D_D(h,L,p))) / (2*D_D(h,L,p)))`.

   The positive real root is unique.

3. *Identity with boundary29.* Because `V2({AC,CA}) = V2({AA,CC})` and `V_{AC+CA}=V_{AA+CC}` on BAL-AC, this is the same quadratic/boundary as [bal-pairmeter-boundary29-506.md](bal-pairmeter-boundary29-506.md) (same `A_combD,B_combD,D_D,t_star_combD`). The certificate is nevertheless distinct: AC+CA is a common-pair route-D-only channel (`n_Q=2`) with recovery `h^ = delta_Q/(p*z^ - n_Q) = (-4t)/(2*z^ - 2)` and `w = round((h^-C)/p)` under the PM(6) margin hypothesis, whereas AA+CC in boundary29 is an absent-pair channel (`n_Q=0`) with the same formula specialization `h^ = f_Q/z^`.

4. *Sharpness on witness scales.* For `L=1000, p=2, m=998`:

   - `h = 10^7` (`h>H_D`, `D_D>0`): `t_star_combD = 1505`; `t=1504` fails and `t=1505` passes the exact Lemma-CMB route-D inequality (boundary-tight).
   - `h = 2*H_floor = 17,064,756` (integerized): `t_star_combD = 1427`.
   - `h = 2,133,096` (just above `H_D`): `t_star_combD = 1,574,312`, which exceeds `w-1 = 1,066,547`; hence no BAL-AC combined AC+CA route-D certificate exists just above the route-D floor at this `L`.

*Proof.* (1),(2),(4) are the same algebra/finite arithmetic as boundary29, with Lemma AC-CA-SV supplying the spatial bound and the V2 evaluation supplying the channel constant. (3) is the coefficient identity: the four inputs to the quadratic are `D_D, V2, R, h,m,t` and all are identical to boundary29. QED.

## 5. Corollary (exact AC+CA-route-D-certified BAL-AC subclass)

**Corollary AC-CA-ROUTE-D-CERT.** [proved by Proposition AC-CA-ROUTE-D-BOUND + Lemma AC-CA-SV] For fixed `L>=2, p=2` and any BAL-AC word `S_{w,t}` with `h=2w > H_D(L,p)`, the combined AC+CA Lemma-CMB route-D Bernstein certificate is certified within budget `c_B*h^4/L` iff `t >= t_star_combD(h,L,p)`. Therefore the exact AC+CA-route-D-certified BAL-AC subclass is

`{ S_{w,t} : w>=2, 1<=t<=w-1, 2w>H_D(L,p), t>=t_star_combD(2w,L,p) }`;

it is empty when the floor fails or when `t_star_combD(2w,L,p) > w-1`.

This is the same parameter subclass as boundary29's AA+CC route-D subclass but certified by the common-pair complement channel; it is not an independent enlargement. The bound is placement-independent on BAL-AC because the spatial identity uses only the A/C-only partition and the universal absent-pair bound for AA+CC.

## 6. What this does not show

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No claim that the AC+CA route-D certificate enlarges the boundary29-certified subclass (the Bernstein boundary is identical on this family).
- No claim that route A applies to AC+CA (it does not: `n_Q=2`).
- No claim of direct `h`-recovery without the PM(6) winding-count/`C,p` contract.
- No claim about larger alphabets, non-BAL-AC balanced families, or a different statistic below the route-D floor.
- No claim that the AC or CA singleton common-pair route-D boundary has the same clean spatial identity (it does not follow from Lemma AC-CA-SV alone).
- No Lean proof.

## 7. Verifier

[verify_506_bal_pairmeter_boundary30.py](verify_506_bal_pairmeter_boundary30.py) (stdlib, `python3 -I`). It checks: [A] constants and finite `V2({AC,CA})`/`V2({AA,CC})` identity; [B] BAL-AC family identities, route-A non-applicability (`n_Q!=0`), route-D precondition, spatial-variance identity `V_{AC+CA}=V_{AA+CC}`, and spatial condition on sampled parameters; [C] exact boundary arithmetic (floor obstruction, quadratic root, boundary-tight witness `1504/1505`, `2*H_floor` and just-above-floor emptiness) and identity with the AA+CC boundary; [D] pair-partition-of-unity identity and quadratic/original inequality equivalence plus monotone tail; [L] local links and the no-closure marker. `--mutate` makes one block fail and exits 1.

## 8. Ledger

- Question: give one explicit certified BAL subclass/family or sharp obstruction, explicit, for the BAL pair meter in XREP-RM / BL-balanced residual (#506 M2), for the combined AC+CA common-pair route-D complement channel named as a candidate in the combined budget note.
- Result: on BAL-AC, AC+CA is a common-pair route-D-only channel (`n_Q=2`, `delta_Q=-4t`), with exact spatial identity `V_{AC+CA}=V_{AA+CC} <= 4t^2/(h*m)` and `V2({AC,CA})=V2({AA,CC})`; therefore the Lemma-CMB route-D Bernstein boundary is identical to boundary29: obstructed for all `t` when `h <= H_D = H_floor/4`, otherwise certified iff `t >= t_star_combD(h,L,p) = ceil((B_combD + sqrt(B_combD^2 + 4*A_combD*D_D))/(2*D_D))`. At `L=1000,p=2`: `h=10^7` is boundary-tight at `1505` (`1504` fails), `h=17,064,756` gives `1427`, `h=2,133,096` is empty (`1,574,312 > 1,066,547`). The certificate is distinct (common-pair, `n_Q=2`, PM(6) recovery formula) but not an enlargement.
- Epistemic class: proved algebraic identity/equivalence and finite numerical instantiation.
- Assumptions: scope lock of #506 M2; imported Lemma PM/CMB/BAL-AC/Lemma PI.
- Evidence: this note, `python3 -I docs/research/verify_506_bal_pairmeter_boundary30.py`.
- Failed approaches: none (identity/boundary note; no closure attempted).
- Recommended next packet: a non-Bernstein or non-pair-indicator statistic for below-floor / small-signal BAL instances with an explicit budget comparison; or an exact boundary for a genuinely different family/channel (e.g. a singleton common-pair AC route-D boundary requiring an explicit V_AC control, or a non-BAL-AC balanced family) with explicit constants.
