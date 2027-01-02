# BAL pair-meter boundary 90: exact delta-precision complement-reduced boundary for the 3-pair complement Q={AA,AC,CC} on the BAL-AC family (#506 M2, epsilon=1/20)

**Status (BOUNDARY-90).** Exact small checked step (sharp certificate-form
boundary for one explicit 3-pair complement meter, delta-precision form, on one
explicit family). No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive
circular singleton own-length L-spectrum fibre truths of unknown length
`h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of
common length L, the estimator receives neither h nor B, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output.
Only the M2 BAL pair-meter budget question below is in scope.

"BAL" here means the balanced-letter dominant-run single-letter-obstructed
family in the XREP-RM sense
([bal-meter-506.md](bal-meter-506.md),
[medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)):
`P=AC`, `p=2`, `delta_A=delta_C=0`.

## 0. Question

[bal-pairmeter-boundary89-506.md](bal-pairmeter-boundary89-506.md) gave the
exact route-A complement-reduced boundary for the cross-pair complement
`Q_{hat CA}={AA,AC,CC}` on the BAL-AC family and recommended certifying the
analogous delta-precision complement-reduced boundary for the same
`Q_{hat CA}` explicitly (the A<->C symmetric analogue of
[bal-pairmeter-boundary85-506.md](bal-pairmeter-boundary85-506.md), which
treated `Q_{hat AC}`). The whole-family bound-form delta-precision boundary for
`Q_{hat CA}` remained uncertified as an explicit note/verifier on
optimal-noisy.

This note gives that exact delta-precision complement-reduced bound-form
boundary on the BAL-AC family `S_{w,t}`, certified directly for `Q_{hat CA}`
(not by name-substitution alone). No closure claim.

## 1. Sources

- [bal-pairmeter-boundary85-506.md](bal-pairmeter-boundary85-506.md) (Q_hat_AC
  delta-precision analogue; same BAL-AC family and same coefficient shape,
  different actual-variance witness on W).
- [bal-pairmeter-boundary89-506.md](bal-pairmeter-boundary89-506.md) (route-A
  boundary for the same Q_hat_CA; same V2/identities, different certificate
  form).
- [bal-pairmeter-boundary83-506.md](bal-pairmeter-boundary83-506.md) (3-pair
  complement reduction, W-point route-A/delta-precision split).
- [bal-pairmeter-combined-exact-boundary-506.md](bal-pairmeter-combined-exact-boundary-506.md)
  (exact quadratic-boundary method).
- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) (Lemma
  CMB).
- [bal-meter-506.md](bal-meter-506.md) (Lemma PM, BAL witness, spatial bound
  `V_q <= f_q^2/(h*m)`).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope
  lock).

## 2. Setup

Use Lemma PM/CMB notation [imported]. Fix `rho = 3307/3136`, `R = 59/56`,
`c_B = 1/52500`, `ln8192 := ln(8192)`, `p = 2`, `L >= 2`,
`m = p*floor((L-1)/p)`, and
`H_floor^D3(L,p) := 9*ln8192*L/(2*m*c_B)`.

**BAL-AC family.** [imported] For integers `w >= 2` and `1 <= t <= w-1`, let
`S_{w,t} := A^{t+1} C^{t+1} (AC)^{w-t-1}` (circular), `h=2w`, `r=w-t`, with
`f_AA=f_CC=t`, `f_AC=f_CA=r`, `delta_AA=delta_CC=2t`, `delta_AC=delta_CA=-2t`.

**3-pair complement.** [imported from boundary83] Let
`Q := Q_{hat CA} = {AA,AC,CC}` (complement of `CA`), so `|Q|=3`,
`f_Q = h-r = w+t`, `n_Q = 1`, `delta_Q = -delta_CA = 2t`,
`V_Q(S) = V_CA(S)` for every BAL P=AC word `S`.

**Complement-reduced spatial bound.** [imported] By the complement identity
`V_Q(S)=V_CA(S)` and Lemma PM applied to the singleton `CA` (`f_CA=r`),
`V_Q(S) <= f_CA^2/(h*m) = r^2/(h*m) = (h/2-t)^2/(h*m)` for every BAL-AC
`S_{w,t}`. This is the tight (singleton-transported) placement-independent
spatial bound.

**Delta-precision certificate form.** Use precision
`eps_D(Q) := |delta_Q|/(3*h^2) = 2t/(3*h^2)`. The Lemma-CMB Bernstein sufficient
count for `|Z_Q - f_Q/h| <= eps_D(Q)` at failure probability `<= 2^{-12}` is

`N_D3_hatCA(Q;h,t) = ceil((54*V2(Q)*h^4/(4*m*t^2) + 9*r^2*h^3/(2*m*t^2) + (3*R^2+1)*h^2/t) * ln8192)`,

obtained by substituting `eps_D=2t/(3*h^2)`, `V_Q <= r^2/(h*m)`, `|Q|=3` into
Lemma CMB. The finite channel evaluation gives
`V2(Q)=V2({AA,AC,CC}) = 1.0938656134488238...` (max over `r in {A,C,G,T}^2`,
attained at `(A,A)`; verifier block A). This equals `V2(Q_{hat AC})` by the
displayed A<->C/output symmetry (sanity-checked by the verifier; the boundary
is certified directly from Q_hat_CA).

Define the residual budget and coefficients:

`D_D3(h,L,p) := c_B*h^4/(L*ln8192) - 9*h^3/(2*m)`,
`A_hatCA(h,m) := 54*V2(Q)*h^4/(4*m) + 9*h^5/(8*m)`,
`C_hatCA(h,m) := (3*R^2+1)*h^2 - 9*h^4/(2*m)`.

Using `r=h/2-t` (so `r^2/t^2 = h^2/(4*t^2) - h/t + 1`), the certificate is
within budget `c_B*h^4/L` iff (with positive denominators and `D_D3` the same
floor residual as boundary84/85)

`D_D3(h,L,p) >= A_hatCA(h,m)/t^2 + C_hatCA(h,m)/t`.

## 3. Exact boundary

**Proposition B90 (exact delta-precision complement-reduced boundary for
`Q_{hat CA}` on BAL-AC).** [proved algebra + finite arithmetic] Let `S_{w,t}`
be BAL-AC, `h=2w`, `r=w-t`, `L>=2`, `p=2`, `Q={AA,AC,CC}`.

1. *All-t floor obstruction.* If `D_D3(h,L,p) <= 0` (equivalently
   `h <= H_floor^D3(L,p)`), then no `t>=1` satisfies this delta-precision
   complement-reduced Lemma-CMB Bernstein certificate; the spatial floor
   `9*h^3/(2*m)*ln8192` (the `r^2/t^2` constant term after expansion) alone is
   at least budget.

2. *Exact certified boundary.* If `D_D3(h,L,p) > 0` (equivalently
   `h > H_floor^D3(L,p)`), the certificate holds iff

   `D_D3(h,L,p)*t^2 - C_hatCA(h,m)*t - A_hatCA(h,m) >= 0`,

   equivalently

   `t >= t_star_hatCA(h,L,p) := ceil((C_hatCA(h,m) + sqrt(C_hatCA(h,m)^2 + 4*A_hatCA(h,m)*D_D3(h,L,p))) / (2*D_D3(h,L,p)))`.

   The positive real root is unique (since `A_hatCA>0` and `D_D3>0`).

3. *Monotone obstruction side.* For fixed `L,p` and fixed `t`, failure at `h`
   with `D_D3<=0` is the floor obstruction; for fixed `h` with `D_D3>0`, the
   feasible set is an upper tail `{t_star_hatCA, ..., w-1}` (empty when
   `t_star_hatCA > w-1`).

4. *Sharpness and witness points (finite arithmetic).* For `L=1000, p=2, m=998`:
   - `H_floor^D3 = 2,133,094.4672291903...`, same floor as boundary84/85.
   - `h=2,133,096` (just above floor, `w=1,066,548`):
     `t_star_hatCA = 533,278 <= w-1 = 1,066,547` (non-empty);
     `t=533,277` fails and `t=533,278` passes (ratios
     `1.0000013944639476` / `0.9999938937394705`), so the boundary is tight.
   - `h=10^7`: `t_star_hatCA = 1,579,689`; `t=1,579,688` fails and
     `t=1,579,689` passes (ratios `1.0000002706896658` /
     `0.9999984198780626`), tight.
   - Boundary80/81 witness scale `h=2,133,096, t=1,575`, `r=1,064,973` (`W`
     point): `N_D3_hatCA/B = 457,212.87002722453` (fail-closed,
     placement-independent bound form; same bound-form value as Q_hat_AC because
     `V2` and the r^2 spatial bound are identical), while the direct
     actual-variance form on `W` is `N_D/B = 3.1045493263096358` (using actual
     `V_CA(W)=0.00032941402876527287`, slightly different from Q_hat_AC's
     `3.1047500820232727` because `V_CA(W) != V_AC(W)`).

*Proof.* (1) Expand `r^2/t^2 = h^2/(4*t^2)-h/t+1` in
`D_D3 >= 9*r^2*h^3/(2*m*t^2) + 54*V2*h^4/(4*m*t^2) + (3*R^2+1)*h^2/t`; the
constant-in-`t` spatial contribution is `9*h^3/(2*m)`, so the residual is
exactly `D_D3`. When `D_D3<=0` the remaining positive terms cannot be satisfied.
(2) For `D_D3>0`, multiply the equivalent inequality by the positive `t^2` to
get `D_D3*t^2 - C_hatCA*t - A_hatCA >= 0`; since `A_hatCA>0` and `D_D3>0` the
quadratic has one negative and one positive real root, so integer solutions are
exactly the upper tail from its ceiling. (3) is immediate from (1)-(2). (4) is
finite arithmetic (verifier block C). QED.

## 4. Corollary (exact certified subclass / fail-closed family boundary)

**Corollary B90-CERT.** [proved by Proposition B90] For fixed `L>=2, p=2` and
any BAL-AC word `S_{w,t}` with `h=2w > H_floor^D3(L,p)`, the delta-precision
complement-reduced Lemma-CMB Bernstein certificate for `Q_{hat CA}={AA,AC,CC}`
is within budget `c_B*h^4/L` iff `t >= t_star_hatCA(2w,L,p)`. The exact
certified subclass is

`{ S_{w,t} : w>=2, 1<=t<=w-1, 2w>H_floor^D3(L,p), t>=t_star_hatCA(2w,L,p) }`;

it is empty when the floor fails or when `t_star_hatCA(2w,L,p) > w-1`. At the
just-above-floor point `h=2,133,096`, `L=1000` this subclass is non-empty
(`t_star_hatCA=533,278`).

*Proof.* Immediate from Proposition B90 and Lemma BAL-AC. QED.

## 5. What this does not show

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No lower bound or impossibility for any statistic or algorithm beyond this
  explicit delta-precision complement-reduced Lemma-CMB certificate form for
  `Q_{hat CA}={AA,AC,CC}`.
- No claim about the route-A certificate for `Q_{hat CA}` beyond boundary89.
- No claim about the other 3-pair complements (Q_hat_AA boundary84,
  Q_hat_AC boundary85/86, Q_hat_CC boundary87/88 route-A only; the
  delta-precision boundary for Q_hat_CC remains a separate gap),
  1/2-pair sets, non-pair statistics, other concentration inequalities, or
  different channels.
- No whole-class certification beyond the exact `t >= t_star_hatCA` condition.
- No claim about non-BAL-AC words, different run words `P != AC`, larger
  alphabets, `L=2`, or other noise rates.
- The spatial bound is the placement-independent Lemma-PM bound transported
  through the complement identity (`V_{Q^c}=V_CA <= r^2/(h*m)`), not the
  actual-variance certificate; actual-variance ratios may be tighter (as on
  `W`).
- No Lean proof.

## 6. Verifier

[verify_506_bal_pairmeter_boundary90.py](verify_506_bal_pairmeter_boundary90.py)
(stdlib, `python3 -I`). It checks: [A] constants and finite
`V2({AA,AC,CC})` evaluation (and symmetry equality with Q_hat_AC, with argmax
recorded); [B] BAL-AC family identities and complement identities
(`f_Q=w+t`, `delta_Q=2t`, `V_Q=V_CA`, pointwise window complement) on
representative words including `W`; [C] exact boundary arithmetic (floor
obstruction, quadratic root, boundary-tight witnesses at `h=2,133,096` and
`h=10^7`, non-empty just-above-floor subclass, and the W-point ratio in both
bound and actual-variance forms); [D] quadratic/original equivalence on sampled
cases and monotone tail; [E] local links and the no-closure marker.

## 7. Ledger

- Question: pick one concrete remaining BAL pair-meter gap/boundary not yet
  certified on optimal-noisy (boundary89 left the delta-precision
  complement-reduced boundary for Q_hat_CA open as an explicit note); give an
  exact certified subclass or fail-closed obstruction with explicit
  witness/constants (#506 M2).
- Result: for `Q_{hat CA}={AA,AC,CC}` on BAL-AC `S_{w,t}` (`h=2w`, `r=w-t`),
  the delta-precision complement-reduced Lemma-CMB Bernstein certificate
  (`eps_D=2t/(3h^2)`, `V_Q=V_CA<=r^2/(h*m)`, `V2(Q)=1.0938656134488238...`,
  argmax `(A,A)`) has exact boundary: obstructed for all `t` when
  `h <= H_floor^D3 = 9*ln8192*L/(2*m*c_B)` (`2,133,094.4672291903...` at
  `L=1000,m=998`); otherwise certified iff
  `t >= t_star_hatCA(h,L,p)=ceil((C_hatCA+sqrt(C_hatCA^2+4*A_hatCA*D_D3))/(2*D_D3))`,
  with `A_hatCA=54*V2*h^4/(4*m)+9*h^5/(8*m)`,
  `C_hatCA=(3*R^2+1)*h^2-9*h^4/(2*m)`. At `L=1000,p=2`: `h=2,133,096` (first
  even above floor) is non-empty and boundary-tight at `t_star_hatCA=533,278`
  (`533,277` fails, ratio `1.0000013944639476`; `533,278` passes, ratio
  `0.9999938937394705`). At `h=10^7` the boundary is tight at
  `t_star_hatCA=1,579,689` (`1,579,688` fails, `1,579,689` passes). The W point
  (`h=2,133,096,t=1,575`) is fail-closed in bound form (ratio
  `457,212.87002722453`) but the actual-variance ratio is
  `3.1045493263096358` (using actual `V_CA(W)=0.00032941402876527287`; differs
  slightly from Q_hat_AC's `3.1047500820232727`, checked directly).
- Epistemic class: proved algebraic equivalence (complement identity + Lemma PM
  spatial bound + quadratic rearrangement) and finite numerical instantiation.
- Assumptions: scope lock of #506 M2; imported boundary83 complement identity,
  Lemma PM/CMB, and BAL-AC family identities.
- Evidence: this note, `python3 -I docs/research/verify_506_bal_pairmeter_boundary90.py`.
- Failed approaches: none (sharp boundary note; no closure attempted).
- Recommended next packet: give the analogous exact delta-precision
  complement-reduced boundary for the remaining run-singleton complement
  `Q_{hat CC}={AA,AC,CA}` (symmetric to boundary84, certify explicitly), or
  compare route-A vs delta-precision certified subclasses for Q_hat_CA on a
  common witness grid (both now certified: boundary89 route-A, this note
  delta-precision); keep certificate-form and no-closure discipline.
- Branch and commit: (filled at commit time)
