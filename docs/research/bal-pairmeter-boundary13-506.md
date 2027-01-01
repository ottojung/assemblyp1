# BAL-AC combined route-D pair meter: exact Bernstein boundary (#506 M2, epsilon=1/20)

**Status.** Exact small checked step (sharp obstruction/certification boundary
for one explicit family, combined route D). No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive
circular singleton own-length L-spectrum fibre truths of unknown length
`h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of
common length L, estimator receives neither h nor B, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output.
Only the M2 BAL pair-meter budget question below is in scope.

"BAL" here means the balanced-letter dominant-run single-letter-obstructed
family in the XREP-RM sense
([bal-meter-506.md](bal-meter-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)):
`P=AC`, `p=2`, `delta_A=delta_C=0`.

## 0. Question

[bal-pairmeter-routeD-exact-boundary-506.md](bal-pairmeter-routeD-exact-boundary-506.md)
gives the exact Lemma-CMB route-D Bernstein boundary for the *single* `AA`
pair on the BAL-AC family (threshold `t_star_D = 3008` at `(h,L)=(10^7,1000)`,
floor `H_D = H_floor/4`). [bal-pairmeter-combined-exact-boundary-506.md](bal-pairmeter-combined-exact-boundary-506.md)
gives the exact Lemma-CMB *route-A* boundary for the *combined* `AA+CC` pair
set (`t_star_comb = 6967` at the same point). The route-D note explicitly
leaves the combined `AA+CC` route-D channel as a separate packet. This note
closes that gap: it gives the exact Lemma-CMB combined route-D boundary for
`Q={AA,CC}` on BAL-AC as an explicit quadratic in `t`, with the floor
obstruction, a boundary-tight witness, and the certified subclass. No M2
closure claim.

## 1. Sources

- [bal-pairmeter-routeD-exact-boundary-506.md](bal-pairmeter-routeD-exact-boundary-506.md)
  (single-pair route-D exact boundary; method).
- [bal-pairmeter-combined-exact-boundary-506.md](bal-pairmeter-combined-exact-boundary-506.md)
  (combined route-A exact boundary).
- [bal-pairmeter-combined-certified-subclass-506.md](bal-pairmeter-combined-certified-subclass-506.md)
  (BAL-AC family, combined route-A certificate, `V2({AA,CC})`).
- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) (Lemma
  CMB, CPU, combined pair meter).
- [bal-meter-506.md](bal-meter-506.md) (Lemma PM, especially PM(5),(6)).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock).

## 2. Setup

Use Lemma PM/CMB notation [imported]. Fix
`rho = 3307/3136`, `R = 59/56`, `c_B = 1/52500`, `ln8192 := ln(8192)`,
`p = 2`, `L >= 2`, `m = p*floor((L-1)/p)`.

For the BAL-AC word `S_{w,t}=A^{t+1}C^{t+1}(AC)^{w-t-1}` (`w>=2`,
`1<=t<=w-1`, `h=2w`) [imported], the combined absent-pair set is
`Q={AA,CC}` with `n_Q = n_AA + n_CC = 0`, `f_Q = f_AA + f_CC = 2t`,
`delta_Q = p*f_Q - n_Q*h = 4t != 0`, and `|Q|=2`.

Route D (Lemma PM(6), J=1) applies because `delta_Q != 0` and `p=2 <= h/4`
for every `h >= 8` (and the small-h case is below the floor anyway).
Because `n_q=0` for every `q in Q`, the universal spatial bound (Lemma
PM(5)/CMB) gives `V_Q <= f_Q^2/(h*m) = 4t^2/(h*m)`; hence the route-D spatial
condition `m*V_Q <= delta_Q^2` becomes `4t^2/h <= 16t^2`, i.e. `h >= 1/4`,
which holds for every `h >= L >= 2`. The spatial condition is therefore
automatic on this family.

The route-D variance bound is `Var(Z_Q | S) <= 3*V2(Q)/m + f_Q^2/(h*m)`,
the per-position range bound is `|Q|*R^2 + 1 = 2*R^2 + 1`, and the route-D
precision target is `|delta_Q|/(3*h^2) = 4t/(3*h^2)`.

Define the residual budget and quadratic coefficients (combined route D):

`D_Dcomb(h,L,p) := c_B*h^4/(L*ln8192) - (9/2)*h^3/m`,

`A_Dcomb(h,m) := (27/8)*V2_combined*h^4/m`,

`B_Dcomb(h) := (R^2 + 1/2)*h^2`,

where `V2_combined := V2({AA,CC}) = 1.1130441254945858...` is the finite
channel evaluation (same constant as the combined route-A note; verifier block
A recomputes it).

The Lemma-CMB route-D sufficient count for `Q={AA,CC}` is within budget
`c_B*h^4/L` iff

`D_Dcomb(h,L,p) >= A_Dcomb(h,m)/t^2 + B_Dcomb(h)/t`.

*Derivation of coefficients (Bernstein algebra, same form as Lemma CMB / routeD
exact boundary).* With `eps = 4t/(3*h^2)`, `Vb = 3*V2(Q)/m + 4t^2/(h*m)`,
`Rbnd = 2*R^2+1`, the sufficient count is
`ceil((2*Vb/eps^2 + 2*Rbnd/(3*eps))*ln8192)`. We have
`2*Vb/eps^2 = (6*V2(Q)/m + 8t^2/(h*m)) * 9*h^4/(16*t^2) = (27/8)*V2(Q)*h^4/(m*t^2) + (9/2)*h^3/m`
and
`2*Rbnd/(3*eps) = 2*(2*R^2+1) * h^2/(4*t) = (R^2 + 1/2)*h^2/t`.
Comparing to `c_B*h^4/(L*ln8192)` gives the displayed inequality.

## 3. Exact boundary

**Proposition COMBINED-ROUTED-BOUND (exact combined route-D Bernstein boundary
on BAL-AC).** [proved algebra + finite arithmetic] Let `S_{w,t}` be BAL-AC,
`h=2w`, `L>=2`, `p=2`.

1. *All-t floor obstruction.* If `D_Dcomb(h,L,p) <= 0` (equivalently
   `h <= H_D(L,p) := 9*L*ln8192/(2*m*c_B) = H_floor(L,p)/4`), then no `t>=1`
   satisfies the Lemma-CMB combined route-D certificate.

2. *Exact certified boundary.* If `D_Dcomb(h,L,p) > 0` (equivalently
   `h > H_D(L,p)`), the Lemma-CMB combined route-D certificate holds iff

   `D_Dcomb*t^2 - B_Dcomb(h)*t - A_Dcomb(h,m) >= 0`,

   equivalently

   `t >= t_star_Dcomb(h,L,p) := ceil((B_Dcomb(h) + sqrt(B_Dcomb(h)^2 + 4*A_Dcomb(h,m)*D_Dcomb(h,L,p))) / (2*D_Dcomb(h,L,p)))`.

   The positive real root is unique.

3. *Monotone obstruction side.* For fixed `L,p` and fixed `t`, failure at `h`
   with `D_Dcomb<=0` is the floor obstruction; for fixed `h` with `D_Dcomb>0`,
   the feasible set is an upper tail `{t_star_Dcomb, ..., w-1}`.

4. *Sharpness and comparison on displayed scales.* For `L=1000, p=2, m=998`:

   - `h = 10^7` (`h>H_D`, `D_Dcomb>0`): `t_star_Dcomb = 1505`; indeed
     `t=1504` fails and `t=1505` passes the exact Lemma-CMB combined route-D
     inequality. This is below the single route-D threshold `3008` and below
     the combined route-A threshold `6967` at the same `(h,L)`.
   - `h = 2*H_floor` (integerized, `h = 17,064,754`): `t_star_Dcomb = 1427`,
     below the single route-D `2852` and combined route-A `3775` at the same
     `h`.
   - `h = 2,133,096` (just above `H_D = 2,133,094.467...`): `t_star_Dcomb =
     1,574,312`, which exceeds `w-1 = 1,066,547`; hence no BAL-AC combined
     route-D certificate exists just above the route-D floor at this `L`.

*Proof.* (1) When `D_Dcomb<=0`, the right side `A_Dcomb/t^2 + B_Dcomb/t` is
positive for `t>=1`, so the inequality cannot hold; equivalence with
`h<=H_D` is the same rearrangement as the route-D floor `D_D<=0`, with
`(9/2)*ln8192*L/(m*c_B) = H_floor/4`. (2) For `D_Dcomb>0`, multiply
`D_Dcomb >= A_Dcomb/t^2 + B_Dcomb/t` by the positive `t^2` to get the
equivalent quadratic `D_Dcomb*t^2 - B_Dcomb*t - A_Dcomb >= 0`; since
`A_Dcomb>0` and `D_Dcomb>0`, the quadratic has one negative and one positive
real root, so the integer solutions are exactly the upper tail from its
ceiling. (3) is immediate from (1)-(2). (4) is finite arithmetic (verifier
block C). QED.

## 4. Corollary (exact combined-route-D-certified BAL-AC subclass)

**Corollary COMBINED-ROUTED-CERT.** [proved by Proposition
COMBINED-ROUTED-BOUND] For fixed `L>=2, p=2` and any BAL-AC word `S_{w,t}`
with `h=2w > H_D(L,p)`, the combined route-D `Q={AA,CC}` Lemma-CMB Bernstein
certificate is certified within budget `c_B*h^4/L` iff
`t >= t_star_Dcomb(h,L,p)`. Therefore the exact combined-route-D-certified
BAL-AC subclass is

`{ S_{w,t} : w>=2, 1<=t<=w-1, 2w>H_D(L,p), t>=t_star_Dcomb(2w,L,p) }`;

it is empty when the floor fails or when `t_star_Dcomb(2w,L,p) > w-1`.

This subclass is strictly larger than the single-AA route-D certified subclass
at the displayed scales (`1505 < 3008` at `(10^7,1000)`, `1427 < 2852` at
`2*H_floor`) and is also larger than the combined route-A certified subclass
(`1505 < 6967`, `1427 < 3775`) because the route-D precision target uses
`|delta_Q| = 4t` rather than `f_Q = 2t`.

*Proof.* Immediate from Proposition COMBINED-ROUTED-BOUND and the BAL-AC
family facts imported from the cited notes. QED.

## 5. What this does not show

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No claim that the combined route-D Bernstein certificate is optimal among
  statistics; this is a boundary for the Lemma-CMB/PM combined route-D
  certificate form only.
- No claim about common-pair route-D combinations, larger alphabets, or
  non-BAL-AC balanced families.
- No claim that the empty/nonempty boundary above has been characterized for
  all `L`; only the displayed finite instantiations are checked.
- No Lean proof.

## 6. Verifier

[verify_506_bal_pairmeter_boundary13.py](verify_506_bal_pairmeter_boundary13.py)
(stdlib, `python3 -I`). It checks: [A] constants, `H_D`, and the finite
`V2({AA,CC})` channel evaluation; [B] BAL-AC family identities for the combined
route-D quantities (`n_Q,f_Q,delta_Q`, spatial condition automatic); [C] exact
boundary arithmetic (floor obstruction, quadratic root, boundary-tight witness
`1504/1505`, `2*H_floor` comparison with single route-D and combined route-A,
just-above-floor emptiness); [D] quadratic/original equivalence on sampled
cases and the monotone tail; [L] local links and the no-closure marker.
`--mutate` makes one block fail and exits 1.

## 7. Ledger

- Question: give one concrete remaining BAL pair-meter gap/boundary not yet
  certified on optimal-noisy (combined `AA+CC` route-D exact boundary on
  BAL-AC), with an explicit certified subclass or fail-closed obstruction.
- Result: for the BAL-AC family, the Lemma-CMB combined route-D `Q={AA,CC}`
  certificate has an exact quadratic boundary: obstructed for all `t` when
  `h <= H_D` (`H_D = H_floor/4`); otherwise certified iff
  `t >= t_star_Dcomb(h,L,p) = ceil((B_Dcomb + sqrt(B_Dcomb^2 + 4*A_Dcomb*D_Dcomb))/(2*D_Dcomb))`.
  At `L=1000,p=2`: `h=10^7` is boundary-tight at `1505` (`1504` fails), below
  single route-D `3008` and combined route-A `6967`; `h=2*H_floor` gives
  `1427`; `h=2,133,096` (just above `H_D`) is empty (`t_star_Dcomb > w-1`).
- Epistemic class: proved algebraic equivalence and finite numerical
  instantiation.
- Assumptions: scope lock of #506 M2; imported Lemma PM/CMB/BAL-AC and the
  combined route-A / single route-D boundary notes.
- Evidence: this note, `python3 -I docs/research/verify_506_bal_pairmeter_boundary13.py`.
- Failed approaches: none (sharp boundary note; no closure attempted).
- Recommended next packet: a non-Bernstein or non-pair-indicator statistic for
  below-floor / small-signal BAL instances with an explicit budget comparison,
  or a combined route-D/common-pair boundary on a family where the common-pair
  spatial condition is not automatic.
