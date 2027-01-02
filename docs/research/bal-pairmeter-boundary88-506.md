# BAL pair-meter boundary 88: exact route-A complement-reduced boundary for the 3-pair complement Q={AA,AC,CA} on the BAL-AC family (#506 M2, epsilon=1/20)

**Status (BOUNDARY-88).** Exact small checked step (sharp certificate-form
boundary for one explicit 3-pair complement meter, route-A form, on one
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

[bal-pairmeter-boundary87-506.md](bal-pairmeter-boundary87-506.md) gave the
exact route-A complement-reduced boundary for the run-singleton complement
`Q_{hat AA}={AC,CA,CC}` on the BAL-AC family and recommended certifying the
A<->C symmetric run-singleton complement `Q_{hat CC}={AA,AC,CA}` explicitly (or
the cross-pair complement `Q_{hat CA}`). The whole-family bound-form route-A
boundary for `Q_{hat CC}` remained uncertified on optimal-noisy.

This note gives that exact route-A complement-reduced bound-form boundary on
the BAL-AC family `S_{w,t}`. No closure claim.

## 1. Sources

- [bal-pairmeter-boundary87-506.md](bal-pairmeter-boundary87-506.md) (Q_hat_AA
  route-A analogue; same certificate form and same BAL-AC family).
- [bal-pairmeter-boundary84-506.md](bal-pairmeter-boundary84-506.md) (delta-
  precision boundary for Q_hat_AA; the symmetric delta-precision gap for
  Q_hat_CC remains separate).
- [bal-pairmeter-boundary83-506.md](bal-pairmeter-boundary83-506.md) (3-pair
  complement reduction, W-point route-A/delta-precision split).
- [bal-pairmeter-combined-exact-boundary-506.md](bal-pairmeter-combined-exact-boundary-506.md)
  (exact route-A quadratic-boundary method).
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
`H_floor(L,p) := 18*ln8192*L/(m*c_B)`.

**BAL-AC family.** [imported] For integers `w >= 2` and `1 <= t <= w-1`, let
`S_{w,t} := A^{t+1} C^{t+1} (AC)^{w-t-1}` (circular), `h=2w`, `r=w-t`, with
`f_AA=f_CC=t`, `f_AC=f_CA=r`.

**3-pair complement.** [imported from boundary83] Let
`Q := Q_{hat CC} = {AA,AC,CA}` (complement of `CC`), so `|Q|=3`,
`f_Q = h-t = w+r`, `n_Q = 2`, `V_Q(S) = V_CC(S)` for every BAL P=AC word `S`.

**Complement-reduced spatial bound.** [imported] By the complement identity
`V_Q(S)=V_CC(S)` and Lemma PM applied to `CC` (`f_CC=t`),
`V_Q(S) <= f_CC^2/(h*m) = t^2/(h*m)` for every BAL-AC `S_{w,t}`. This is the
tight (singleton-transported) placement-independent spatial bound. As in
boundary87 for Q_hat_AA (and unlike the cross-pair complements Q_hat_AC /
Q_hat_CA where the spatial bound depends on `r=h/2-t`), the spatial bound
depends directly on `t`.

**Route-A certificate form.** Use precision `eps_A(Q) := f_Q/(3*h^2)`. The
Lemma-CMB Bernstein sufficient count for `|Z_Q - f_Q/h| <= eps_A(Q)` at failure
probability `<= 2^{-12}` is

`N_A3_hatCC(Q;h,t) = ceil((54*V2(Q)*h^4/(m*f_Q^2) + 18*t^2*h^3/(m*f_Q^2) + 2*(3*R^2+1)*h^2/f_Q) * ln8192)`,

obtained by substituting `eps_A=f_Q/(3*h^2)`, `V_Q <= t^2/(h*m)`, `|Q|=3` into
Lemma CMB. The finite channel evaluation gives
`V2(Q)=V2({AA,AC,CA}) = 1.0938656134488238...` (max over `r in {A,C,G,T}^2`,
attained at `(A,C)`; verifier block A). This equals `V2(Q_{hat AA})` by the
A<->C alphabet/output symmetry (sanity-checked by the verifier; the boundary is
certified directly from Q_hat_CC).

Define the quadratic coefficients in `t` (using `f_Q=h-t`):

`A2(h,L,p) := c_B*h^4/L - 18*ln8192*h^3/m  (= ln8192 * D_floor, D_floor := c_B*h^4/(L*ln8192)-18*h^3/m)`,
`B2t(h,L) := 2*(3*R^2+1)*ln8192*h^2 - 2*c_B*h^5/L`,
`C2t(h,L,m) := c_B*h^6/L - ln8192*(54*V2(Q)*h^4/m + 2*(3*R^2+1)*h^3)`.

Using `f_Q=h-t` (so `f_Q^2=h^2-2h*t+t^2`), the bound-form route-A certificate
is within budget `c_B*h^4/L` iff

`Qpoly_CC(h,L,p; t) := A2(h,L,p)*t^2 + B2t(h,L)*t + C2t(h,L,m) >= 0`.

(The coefficient values are identical to boundary87's Qpoly_AA because
`V2(Q_hat_CC)=V2(Q_hat_AA)` and the spatial/precision dependence on `t` is the
same; the identity is a sanity check, not the proof.)

## 3. Exact boundary

**Proposition B88 (exact route-A complement-reduced boundary for `Q_{hat CC}` on BAL-AC).** [proved algebra + finite arithmetic] Let `S_{w,t}` be BAL-AC,
`h=2w`, `r=w-t`, `f_Q=h-t`, `L>=2`, `p=2`, `Q={AA,AC,CA}`.

1. *Exact quadratic equivalence (whole family, bound form).* The
   placement-independent route-A Lemma-CMB certificate for `Q_{hat CC}` is
   within budget `c_B*h^4/L` iff `Qpoly_CC(h,L,p; t) >= 0`.

2. *Above-floor regime (`A2 > 0`, equivalently `h > H_floor`).* Since
   `A2>0`, `Qpoly_CC` is upward-opening. Its real-root structure is determined
   by the discriminant `Disc = B2t^2 - 4*A2*C2t`; when `Disc >= 0` it is
   nonnegative outside the two real roots. In the displayed cases the two
   roots are positive and the upper root lies above `w-1`, so the BAL-AC
   certified set is the lower tail
   `t <= t_max_hatCC(h,L,p) := floor(t_- )`, where `t_-` is the smaller real
   root `(-B2t - sqrt(Disc)) / (2*A2)`. (The general certificate condition is
   exactly the quadratic in (1); `t_max_hatCC` is the displayed lower-tail
   specialization.)

3. *Below-floor regime (`A2 < 0`, equivalently `h < H_floor`).* `Qpoly_CC` is
   downward-opening. It is nonnegative only when `Disc >= 0`, and then on the
   closed interval between the two real roots; equivalently `t` lies in
   `I(h,L,p) := [ceil(t_lo), floor(t_hi)] ∩ [1,w-1]`. In the displayed cases
   the lower root is negative, so this is effectively a lower tail
   `t <= t_hi`. This is not an all-`t` obstruction and not an upper-tail
   certificate: larger `t` worsens both the spatial bound (`t^2/(h*m)`) and
   the precision (`f_Q=h-t` shrinks).

4. *Sharpness and witness points (finite arithmetic).* For `L=1000, p=2, m=998`:
   - `H_floor = 8,532,377.868916761...` (same floor coefficient as boundary87).
   - `h=2,133,096` (below floor, `A2<0`): interval with negative lower root and
     `t_hi=711,028` (effective lower tail); boundary-tight
     (`t=711,028` passes, ratio `0.9999962510093213`; `t=711,029` fails,
     ratio `1.0000004701932292`).
   - `h=8,532,376` (just below floor, `A2<0`): effective lower tail
     `t <= 4,266,186 = w-2` (fails only at `t=w-1=4,266,187`; ratio at
     `4,266,186` is `0.9999998822624246`, at `4,266,187` is
     `1.00000081986722`).
   - `h=8,532,378` (just above floor, `A2>0`): lower tail
     `t <= 4,266,187 = w-2` (fails only at `t=w-1=4,266,188`; ratio at
     `4,266,187` is `0.9999996478612889`, at `4,266,188` is
     `1.0000005854656453`).
   - `h=10^7` (well above floor): whole range certified (`t_max >= w-1`;
     `t=w-1` ratio `0.8532382243024357`, `t=1` ratio
     `2.800024039331982e-07`).
   - W point `h=2,133,096, t=1,575` (boundary83 reference): bound-form
     route-A ratio `8.347138367292103e-06` (pass), and actual-variance
     route-A ratio `7.253736345483888e-06` (pass).

*Proof.* (1) Multiply the Lemma-CMB route-A sufficient inequality
`ln8192*(54*V2*h^4/(m*f_Q^2) + 18*t^2*h^3/(m*f_Q^2) + 2*(3*R^2+1)*h^2/f_Q) <= c_B*h^4/L`
by the positive `f_Q^2` and substitute `f_Q=h-t`,
`f_Q^2=h^2-2h*t+t^2`; collecting powers of `t` gives exactly
`A2*t^2+B2t*t+C2t >= 0`. (2) For `A2>0` the quadratic opens upward, so its
nonnegative locus is the complement of the open interval between real roots
when `Disc>=0` (and all reals when `Disc<0`); the displayed BAL-AC range lies
in the lower-tail component. (3) For `A2<0` the quadratic opens downward, so
its nonnegative locus is the closed interval between real roots when
`Disc>=0`, else empty. The direction is opposite to boundary86's upper tail
(for Q_hat_AC) because the spatial bound is `t^2/(h*m)` and the precision
shrinks with `t` through `f_Q=h-t`. (4) Finite arithmetic (verifier block C).
QED.

## 4. Corollary (exact certified subclass / fail-closed family boundary)

**Corollary B88-CERT.** [proved by Proposition B88] For fixed `L>=2, p=2` and
any BAL-AC word `S_{w,t}` (`h=2w`), the bound-form route-A complement-reduced
Lemma-CMB Bernstein certificate for `Q_{hat CC}={AA,AC,CA}` is within budget
`c_B*h^4/L` iff `Qpoly_CC(h,L,p; t) >= 0`. In the displayed regimes this is a
lower tail in `t` (small run-singleton count `t=f_CC`): certified for
`t <= t_max_hatCC` above floor, and for `t` in the displayed below-floor root
interval (effective lower tail when the lower root is negative). This is an
exact certified subclass of BAL-AC for this certificate form, and a
fail-closed obstruction outside it.

*Proof.* Immediate from Proposition B88. QED.

## 5. What this does not show

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No lower bound or impossibility for any statistic or algorithm beyond this
  explicit route-A complement-reduced Lemma-CMB certificate form for
  `Q_{hat CC}={AA,AC,CA}`.
- No claim about the delta-precision certificate for `Q_{hat CC}` (the
  symmetric analogue of boundary84; still a separate gap), route-A/delta-
  precision for other 3-pair complements, 1/2-pair sets, non-pair statistics,
  other concentration inequalities, or different channels.
- No whole-class route-A certification claim beyond the exact
  `Qpoly_CC>=0` condition.
- No claim about non-BAL-AC words, different run words `P != AC`, larger
  alphabets, `L=2`, or other noise rates.
- The spatial bound is the placement-independent Lemma-PM bound transported
  through the complement identity (`V_{Q^c}=V_CC <= t^2/(h*m)`), not the
  actual-variance certificate; actual-variance ratios may be tighter (as on
  `W`).
- No Lean proof.

## 6. Verifier

[verify_506_bal_pairmeter_boundary88.py](verify_506_bal_pairmeter_boundary88.py)
(stdlib, `python3 -I`). It checks: [A] constants and finite
`V2({AA,AC,CA})` evaluation (and symmetry equality with the other three 3-pair
complements); [B] BAL-AC family identities and complement identities
(`f_Q=h-t`, pointwise window complement, variance identity/bound) on
representative words including `W`; [C] exact boundary arithmetic (floor sign,
below-floor effective lower-tail boundary at `h=2,133,096` and
`h=8,532,376`, just-above-floor lower tail at `h=8,532,378`, whole-range
above-floor at `h=10^7`, and the W-point bound-form/actual-variance pass);
[D] quadratic/original equivalence and regime-consistent monotonicity/interval
checks on sampled cases; [E] local links and the no-closure marker.

## 7. Ledger

- Question: pick one concrete remaining BAL pair-meter gap/boundary not yet
  certified on optimal-noisy (boundary87 left the A<->C symmetric run-singleton
  complement Q_hat_CC route-A boundary uncertified as an explicit note); give an
  exact certified subclass or fail-closed obstruction with explicit
  witness/constants (#506 M2).
- Result: for `Q_{hat CC}={AA,AC,CA}` on BAL-AC `S_{w,t}` (`h=2w`, `r=w-t`,
  `f_Q=h-t`), the route-A complement-reduced Lemma-CMB Bernstein certificate
  (`eps_A=f_Q/(3h^2)`, `V_Q=V_CC<=t^2/(h*m)`, `V2(Q)=1.0938656134488238...`)
  is within budget `c_B*h^4/L` iff `Qpoly_CC := A2*t^2 + B2t*t + C2t >= 0`,
  `A2=c_B*h^4/L-18*ln8192*h^3/m`,
  `B2t=2*(3*R^2+1)*ln8192*h^2-2*c_B*h^5/L`,
  `C2t=c_B*h^6/L-ln8192*(54*V2*h^4/m+2*(3*R^2+1)*h^3)`. Above the same route-A
  floor `H_floor=18*ln8192*L/(m*c_B)=8,532,377.868916761...` (`A2>0`) this is a
  lower tail in `t` (opposite to boundary86's upper tail for Q_hat_AC, because
  both spatial bound and precision worsen as `t` grows); below floor (`A2<0`)
  it is a finite root interval, effectively a lower tail in the displayed
  cases. Witnesses (`L=1000,p=2,m=998`): `h=2,133,096` (below floor) certified
  iff `t<=711,028` (tight: `711,028` passes ratio `0.9999962510093213`,
  `711,029` fails `1.0000004701932292`); `h=8,532,376` (below floor) certified
  iff `t<=4,266,186=w-2`; `h=8,532,378` (above floor) certified iff
  `t<=4,266,187=w-2`; `h=10^7` whole range (`t=w-1` ratio
  `0.8532382243024357`). W point (`h=2,133,096,t=1,575`) passes in bound-form
  (`8.347138367292103e-06`) and actual-variance (`7.253736345483888e-06`).
- Epistemic class: proved algebraic equivalence (complement identity + Lemma PM
  spatial bound + quadratic rearrangement) and finite numerical instantiation.
- Assumptions: scope lock of #506 M2; imported boundary83 complement identity,
  Lemma PM/CMB, and BAL-AC family identities.
- Evidence: this note, `python3 -I docs/research/verify_506_bal_pairmeter_boundary88.py`.
- Failed approaches: none (sharp boundary note; no closure attempted).
- Recommended next packet: give the analogous exact route-A complement-reduced
  boundary for the cross-pair complement `Q_{hat CA}={AA,AC,CC}` (A<->C
  symmetric to boundary86, certify explicitly), or the delta-precision
  complement-reduced boundary for `Q_{hat CC}` (symmetric analogue of
  boundary84), or compare route-A vs delta-precision certified subclasses for
  Q_hat_CC on a common witness grid; keep certificate-form and no-closure
  discipline.
- Branch and commit: branch `506-s51-bal-pairmeter-boundary88-20270102`,
  commit `research: BAL pair-meter boundary88 (#506 M2)`.
