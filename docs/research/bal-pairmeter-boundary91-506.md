# BAL pair-meter boundary 91: exact delta-precision complement-reduced boundary for the 3-pair complement Q={AA,AC,CA} on the BAL-AC family (#506 M2, epsilon=1/20)

**Status (BOUNDARY-91).** Exact small checked step (sharp certificate-form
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

[bal-pairmeter-boundary90-506.md](bal-pairmeter-boundary90-506.md) gave the
exact delta-precision complement-reduced boundary for the cross-pair complement
`Q_{hat CA}={AA,AC,CC}` and recommended certifying the analogous delta-precision
complement-reduced boundary for the remaining run-singleton complement
`Q_{hat CC}={AA,AC,CA}` (symmetric to
[bal-pairmeter-boundary84-506.md](bal-pairmeter-boundary84-506.md), certify
explicitly). [bal-pairmeter-boundary88-506.md](bal-pairmeter-boundary88-506.md)
already gave the route-A boundary for `Q_{hat CC}`; the delta-precision
whole-family bound-form boundary for `Q_{hat CC}` remained uncertified as an
explicit note/verifier on optimal-noisy.

This note gives that exact delta-precision complement-reduced bound-form
boundary on the BAL-AC family `S_{w,t}`, certified directly for `Q_{hat CC}`
(not by name-substitution alone). No closure claim.

## 1. Sources

- [bal-pairmeter-boundary84-506.md](bal-pairmeter-boundary84-506.md) (Q_hat_AA
  delta-precision analogue; same BAL-AC family and same coefficient shape,
  different actual-variance witness on W).
- [bal-pairmeter-boundary88-506.md](bal-pairmeter-boundary88-506.md) (route-A
  boundary for the same Q_hat_CC; same V2/identities, different certificate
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
`S_{w,t} := A^{t+1} C^{t+1} (AC)^{w-t-1}` (circular), `h=2w`, with
`f_AA=f_CC=t`, `f_AC=f_CA=w-t=r`, `delta_AA=delta_CC=2t`, `delta_AC=delta_CA=-2t`.

**3-pair complement.** [imported from boundary83] Let
`Q := Q_{hat CC} = {AA,AC,CA}` (complement of `CC`), so `|Q|=3`,
`f_Q = h-t = w+r`, `n_Q = 2`, `delta_Q = -delta_CC = -2t`,
`V_Q(S) = V_CC(S)` for every BAL P=AC word `S`.

**Complement-reduced spatial bound.** [imported] By the complement identity
`V_Q(S)=V_CC(S)` and Lemma PM, `V_Q(S) <= f_CC^2/(h*m) = t^2/(h*m)` for every
BAL-AC `S_{w,t}`. This is the tight (singleton-transported) placement-independent
spatial bound; the generic CMB bound `V_Q <= f_Q^2/(h*m)` would be much looser
since `f_Q=h-t` is large.

**Delta-precision certificate form.** Use precision
`eps_D(Q) := |delta_Q|/(3*h^2) = 2t/(3*h^2)`. The Lemma-CMB Bernstein sufficient
count for `|Z_Q - f_Q/h| <= eps_D(Q)` at failure probability `<= 2^{-12}` is

`N_D3_hatCC(Q;h,t) = ceil((54*V2(Q)*h^4/(4*m*t^2) + 9*h^3/(2*m) + (3*R^2+1)*h^2/t) * ln8192)`,

obtained by substituting `eps_D=2t/(3*h^2)`, `V_Q <= t^2/(h*m)`, `|Q|=3` into
Lemma CMB. The finite channel evaluation gives
`V2(Q)=V2({AA,AC,CA}) = 1.0938656134488238...` (max over `r in {A,C,G,T}^2`,
attained at `(A,C)`; verifier block A). This equals `V2(Q_{hat AA})` by the
displayed A<->C/output symmetry (sanity-checked by the verifier; the boundary
is certified directly from Q_hat_CC).

Define the residual budget and quadratic coefficients:

`D_D3(h,L,p) := c_B*h^4/(L*ln8192) - 9*h^3/(2*m)`,
`A_D3(h,m) := 54*V2(Q)*h^4/(4*m)`,
`B_D3(h) := (3*R^2+1)*h^2`.

The certificate is within budget `c_B*h^4/L` iff (with positive denominators)

`D_D3(h,L,p) >= A_D3(h,m)/t^2 + B_D3(h)/t`.

## 3. Exact boundary

**Proposition B91 (exact delta-precision complement-reduced boundary for
`Q_{hat CC}` on BAL-AC).** [proved algebra + finite arithmetic] Let `S_{w,t}`
be BAL-AC, `h=2w`, `L>=2`, `p=2`, `Q={AA,AC,CA}`.

1. *All-t floor obstruction.* If `D_D3(h,L,p) <= 0` (equivalently
   `h <= H_floor^D3(L,p)`), then no `t>=1` satisfies this delta-precision
   complement-reduced Lemma-CMB Bernstein certificate; the spatial term
   `9*h^3/(2*m)*ln8192` alone is at least budget.

2. *Exact certified boundary.* If `D_D3(h,L,p) > 0` (equivalently
   `h > H_floor^D3(L,p)`), the certificate holds iff

   `D_D3(h,L,p)*t^2 - B_D3(h)*t - A_D3(h,m) >= 0`,

   equivalently

   `t >= t_star_D3(h,L,p) := ceil((B_D3(h) + sqrt(B_D3(h)^2 + 4*A_D3(h,m)*D_D3(h,L,p))) / (2*D_D3(h,L,p)))`.

   The positive real root is unique (since `A_D3>0` and `D_D3>0`).

3. *Monotone obstruction side.* For fixed `L,p` and fixed `t`, failure at `h`
   with `D_D3<=0` is the floor obstruction; for fixed `h` with `D_D3>0`, the
   feasible set is an upper tail `{t_star_D3, ..., w-1}` (empty when
   `t_star_D3 > w-1`).

4. *Sharpness and witness points (finite arithmetic).* For `L=1000, p=2, m=998`:
   - `H_floor^D3 = 2,133,094.4672291903...`, so the first even BAL-AC length
     above the floor is `h=2,133,096` (`w=1,066,548`).
   - `h=2,133,096` (just above floor): `t_star_D3 = 3,121,461 > w-1 = 1,066,547`;
     hence no `S_{w,t}` in this BAL-AC family is certified by this certificate
     form at this `h` (empty just above the floor). The quadratic boundary is
     tight at the root (`t=3,121,460` fails, `t=3,121,461` passes).
   - `h=10^7`: `t_star_D3 = 2,983`; `t=2,982` fails and `t=2,983` passes the
     exact inequality (ratio `1.0005003008690179` / `0.9999726046541053`), so
     the boundary is tight.
   - Boundary80/81 witness scale `h=2,133,096, t=1,575` (`W` point):
     `N_D3_hatCC/B = 3.8218513440688984` (fail-closed, placement-independent
     bound form; same bound-form value as Q_hat_AA because `V2` and the `t^2`
     spatial bound have the same displayed coefficients), while the direct
     actual-variance form on `W` is `N_D/B = 3.3211969912435784` (using actual
     `V_CC(W)=0.0005818635190817274`, slightly different from Q_hat_AA's
     actual-variance ratio `3.321196991141009` because `V_CC(W) != V_AA(W)`).

*Proof.* (1) When `D_D3<=0`, the right side `A_D3/t^2 + B_D3/t` is positive for
`t>=1`, so the inequality cannot hold; equivalence with `h<=H_floor^D3` is the
displayed rearrangement. (2) For `D_D3>0`, multiply
`D_D3 >= A_D3/t^2 + B_D3/t` by the positive `t^2` to get the equivalent
quadratic `D_D3*t^2 - B_D3*t - A_D3 >= 0`; since `A_D3>0` and `D_D3>0`, the
quadratic has one negative and one positive real root, so integer solutions are
exactly the upper tail from its ceiling. (3) is immediate from (1)-(2). (4) is
finite arithmetic (verifier block C). QED.

## 4. Corollary (exact certified subclass / fail-closed family boundary)

**Corollary B91-CERT.** [proved by Proposition B91] For fixed `L>=2, p=2` and
any BAL-AC word `S_{w,t}` with `h=2w > H_floor^D3(L,p)`, the delta-precision
complement-reduced Lemma-CMB Bernstein certificate for `Q_{hat CC}={AA,AC,CA}`
is within budget `c_B*h^4/L` iff `t >= t_star_D3(2w,L,p)`. The exact certified
subclass is

`{ S_{w,t} : w>=2, 1<=t<=w-1, 2w>H_floor^D3(L,p), t>=t_star_D3(2w,L,p) }`;

it is empty when the floor fails or when `t_star_D3(2w,L,p) > w-1` (in
particular at the just-above-floor even point `h=2,133,096`, `L=1000`).

*Proof.* Immediate from Proposition B91 and Lemma BAL-AC. QED.

## 5. What this does not show

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No lower bound or impossibility for any statistic or algorithm beyond this
  explicit delta-precision complement-reduced Lemma-CMB certificate form for
  `Q_{hat CC}={AA,AC,CA}`.
- No claim about the route-A certificate for `Q_{hat CC}` beyond boundary88.
- No claim about the other 3-pair complements (Q_hat_AA boundary84,
  Q_hat_AC boundary85/86, Q_hat_CA boundary89/90), 1/2-pair sets, non-pair
  statistics, other concentration inequalities, or different channels.
- No whole-class certification beyond the exact `t >= t_star_D3` condition.
- No claim about non-BAL-AC words, different run words `P != AC`, larger
  alphabets, `L=2`, or other noise rates.
- The spatial bound is the placement-independent Lemma-PM bound transported
  through the complement identity (`V_{Q^c}=V_CC <= t^2/(h*m)`), not the
  actual-variance certificate; actual-variance ratios may be tighter (as on
  `W`).
- No Lean proof.

## 6. Verifier

[verify_506_bal_pairmeter_boundary91.py](verify_506_bal_pairmeter_boundary91.py)
(stdlib, `python3 -I`). It checks: [A] constants and finite
`V2({AA,AC,CA})` evaluation (and symmetry equality with Q_hat_AA, with argmax
recorded); [B] BAL-AC family identities and complement identities
(`f_Q=h-t`, `delta_Q=-2t`, `V_Q=V_CC`, pointwise window complement) on
representative words including `W`; [C] exact boundary arithmetic (floor
obstruction, quadratic root, boundary-tight witness at `h=10^7`, just-above-floor
emptiness at `h=2,133,096` with root-tightness check, and the W-point ratio in
both bound and actual-variance forms); [D] quadratic/original equivalence on
sampled cases and monotone tail; [E] local links and the no-closure marker.

## 7. Ledger

- Question: pick one concrete remaining BAL pair-meter gap/boundary not yet
  certified on optimal-noisy (boundary90 left the delta-precision
  complement-reduced boundary for Q_hat_CC open as an explicit note); give an
  exact certified subclass or fail-closed obstruction with explicit
  witness/constants (#506 M2).
- Result: for `Q_{hat CC}={AA,AC,CA}` on BAL-AC `S_{w,t}` (`h=2w`), the
  delta-precision complement-reduced Lemma-CMB Bernstein certificate
  (`eps_D=2t/(3h^2)`, `V_Q=V_CC<=t^2/(h*m)`, `V2(Q)=1.0938656134488238...`,
  argmax `(A,C)`) has exact boundary: obstructed for all `t` when
  `h <= H_floor^D3 = 9*ln8192*L/(2*m*c_B)` (`2,133,094.4672291903...` at
  `L=1000,m=998`); otherwise certified iff
  `t >= t_star_D3(h,L,p)=ceil((B_D3+sqrt(B_D3^2+4*A_D3*D_D3))/(2*D_D3))`,
  with `A_D3=54*V2*h^4/(4*m)`, `B_D3=(3*R^2+1)*h^2`. At `L=1000,p=2`:
  `h=2,133,096` (first even above floor) is empty
  (`t_star_D3=3,121,461 > w-1`, but the quadratic root is tight:
  `3,121,460` fails, `3,121,461` passes); `h=10^7` is boundary-tight at
  `t_star_D3=2,983` (`2,982` fails, ratio `1.0005003008690179`; `2,983` passes,
  ratio `0.9999726046541053`). The W point (`h=2,133,096,t=1,575`) is
  fail-closed in bound form (ratio `3.8218513440688984`) but the
  actual-variance ratio is `3.3211969912435784` (using actual
  `V_CC(W)=0.0005818635190817274`; differs slightly from Q_hat_AA's
  `3.321196991141009`, checked directly).
- Epistemic class: proved algebraic equivalence (complement identity + Lemma PM
  spatial bound + quadratic rearrangement) and finite numerical instantiation.
- Assumptions: scope lock of #506 M2; imported boundary83 complement identity,
  Lemma PM/CMB, and BAL-AC family identities.
- Evidence: this note, `python3 -I docs/research/verify_506_bal_pairmeter_boundary91.py`.
- Failed approaches: none (sharp boundary note; no closure attempted).
- Recommended next packet: compare route-A vs delta-precision certified
  subclasses for Q_hat_CC on a common witness grid (both now certified:
  boundary88 route-A, this note delta-precision), or give a small common-grid
  comparison for the run-singleton complements Q_hat_AA (boundary84/87) and
  Q_hat_CC (boundary88/this note) to make the symmetric pair explicit; keep
  certificate-form and no-closure discipline.
- Branch and commit: `506-s51-bal-pairmeter-boundary91-20270102`, commit recorded at push time.
