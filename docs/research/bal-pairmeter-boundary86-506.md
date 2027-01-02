# BAL pair-meter boundary 86: exact route-A complement-reduced boundary for the 3-pair complement Q={AA,CA,CC} on the BAL-AC family (#506 M2, epsilon=1/20)

**Status (BOUNDARY-86).** Exact small checked step (sharp certificate-form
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

[bal-pairmeter-boundary85-506.md](bal-pairmeter-boundary85-506.md) gave the
exact delta-precision complement-reduced boundary for the cross-pair complement
`Q_{hat AC}={AA,CA,CC}` on the BAL-AC family and recommended either the
symmetric Q_hat_CA/Q_hat_CC delta-precision boundaries or the route-A
complement-reduced boundary for `Q_{hat AC}` on the same family.
[bal-pairmeter-boundary83-506.md](bal-pairmeter-boundary83-506.md) checked the
route-A certificate for Q_hat_AC only on the single witness `W` (it passed
there in actual-variance form). The whole-family bound-form route-A boundary
for `Q_{hat AC}` remained uncertified.

This note gives that exact route-A complement-reduced bound-form boundary on
the BAL-AC family `S_{w,t}`. No closure claim.

## 1. Sources

- [bal-pairmeter-boundary85-506.md](bal-pairmeter-boundary85-506.md) (delta-
  precision boundary for the same Q_hat_AC; recommended this route-A gap).
- [bal-pairmeter-boundary83-506.md](bal-pairmeter-boundary83-506.md) (3-pair
  complement reduction, W-point route-A/delta-precision split).
- [bal-pairmeter-combined-exact-boundary-506.md](bal-pairmeter-combined-exact-boundary-506.md)
  (exact route-A quadratic-boundary method for AA+CC; same floor coefficient).
- [bal-pairmeter-combined-certified-subclass-506.md](bal-pairmeter-combined-certified-subclass-506.md)
  (BAL-AC family definition).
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
`Q := Q_{hat AC} = {AA,CA,CC}` (complement of `AC`), so `|Q|=3`,
`f_Q = h-r = w+t`, `n_Q = 1`, `V_Q(S) = V_AC(S)` for every BAL P=AC word `S`.

**Complement-reduced spatial bound.** [imported] By the complement identity
`V_Q(S)=V_AC(S)` and Lemma PM applied to `AC` (`f_AC=r`),
`V_Q(S) <= f_AC^2/(h*m) = r^2/(h*m)` for every BAL-AC `S_{w,t}`. This is the
tight (singleton-transported) placement-independent spatial bound.

**Route-A certificate form.** Use precision `eps_A(Q) := f_Q/(3*h^2)`. The
Lemma-CMB Bernstein sufficient count for `|Z_Q - f_Q/h| <= eps_A(Q)` at failure
probability `<= 2^{-12}` is

`N_A3_hatAC(Q;h,t) = ceil((54*V2(Q)*h^4/(m*f_Q^2) + 18*r^2*h^3/(m*f_Q^2) + 2*(3*R^2+1)*h^2/f_Q) * ln8192)`,

obtained by substituting `eps_A=f_Q/(3*h^2)`, `V_Q <= r^2/(h*m)`, `|Q|=3` into
Lemma CMB. The finite channel evaluation gives
`V2(Q)=V2({AA,CA,CC}) = 1.0938656134488238...` (max over `r in {A,C,G,T}^2`,
attained at `(A,C)`; verifier block A).

Define the quadratic coefficients in `f_Q = w+t`:

`A2(h,L,p) := c_B*h^4/L - 18*ln8192*h^3/m  (= ln8192 * D_floor, D_floor := c_B*h^4/(L*ln8192)-18*h^3/m)`,
`B2(h,m) := 36*ln8192*h^4/m - 2*(3*R^2+1)*ln8192*h^2`,
`C2(h,m) := -ln8192*(54*V2(Q)*h^4/m + 18*h^5/m)`.

Using `r=h-f_Q` (so `r^2=h^2-2h*f_Q+f_Q^2`), the bound-form route-A certificate
is within budget `c_B*h^4/L` iff

`Qpoly(h,L,p; f_Q) := A2(h,L,p)*f_Q^2 + B2(h,m)*f_Q + C2(h,m) >= 0`.

## 3. Exact boundary

**Proposition B86 (exact route-A complement-reduced boundary for `Q_{hat AC}`
on BAL-AC).** [proved algebra + finite arithmetic] Let `S_{w,t}` be BAL-AC,
`h=2w`, `r=w-t`, `f_Q=w+t`, `L>=2`, `p=2`, `Q={AA,CA,CC}`.

1. *Exact quadratic equivalence (whole family, bound form).* The
   placement-independent route-A Lemma-CMB certificate for `Q_{hat AC}` is
   within budget `c_B*h^4/L` iff `Qpoly(h,L,p; f_Q) >= 0`.

2. *Above-floor regime (`A2 > 0`, equivalently `h > H_floor`).* Since
   `C2 < 0 < A2`, `Qpoly` has one negative and one positive real root in
   `f_Q`; the certificate holds iff
   `f_Q >= fQ_star(h,L,p) := (-B2 + sqrt(B2^2 - 4*A2*C2)) / (2*A2)`,
   equivalently `t >= t_star_routeA_hatAC(h,L,p) := ceil(fQ_star(h,L,p)-w)`.
   The certified set is an upper tail in `t`.

3. *Below-floor regime (`A2 < 0`, equivalently `h < H_floor`).* `Qpoly` is
   downward-opening. It is nonnegative only when the discriminant is
   nonnegative, and then on a finite `f_Q`-interval between the two real
   roots; equivalently `t` lies in the integer interval
   `I(h,L,p) := [ceil(lo_fQ-w), floor(hi_fQ-w)] ∩ [1,w-1]`.
   This is NOT an all-`t` obstruction (unlike the singleton-AA route-A
   spatial floor, where `V_AA <= t^2/(h*m)` makes the floor term
   constant in `t`): here `V_Q <= r^2/(h*m)` couples to `t` through `r=h/2-t`,
   so large `t` can still satisfy the bound-form certificate below `H_floor`.

4. *Sharpness and witness points (finite arithmetic).* For `L=1000, p=2, m=998`:
   - `H_floor = 8,532,377.868916761...` (same floor coefficient as the AA/combined
     route-A boundaries).
   - `h=8,532,376` (just below floor, `A2<0`): interval `I` gives
     `t_lo=2`, `t_hi >= w-1` (so the bound-form certificate is certified for
     all `t>=2`, fails only at `t=1`; ratio at `t=1` is
     `1.0000005854656453`, at `t=2` is `0.9999996478612889`).
   - `h=8,532,378` (just above floor, `A2>0`): upper tail with
     `t_star_routeA_hatAC=2` (fails at `t=1`, passes at `t=2`; same two ratios
     at this scale), i.e. whole range except `t=1`.
   - `h=2,133,096` (below floor, `A2<0`): interval lower endpoint
     `t_lo=355,520` (and upper endpoint above `w-1`), so certified iff
     `t >= 355,520`; boundary-tight (`t=355,519` fails, ratio
     `1.0000004701932292`; `t=355,520` passes, ratio `0.9999962510093213`).
   - `h=10^7` (well above floor): whole range certified (`t_star <= 1`; `t=1`
     ratio `0.8532382243024357`).
   - W point `h=2,133,096, t=1,575`, `r=1,064,973` (boundary83/80/81 witness):
     bound-form ratio `3.97646368592352` (fail-closed, placement-independent
     bound), while actual-variance route-A ratio is
     `2.700341796578984e-05` (pass), consistent with boundary83.

*Proof.* (1) Multiply the Lemma-CMB route-A sufficient inequality
`ln8192*(54*V2*h^4/(m*f_Q^2) + 18*r^2*h^3/(m*f_Q^2) + 2*(3*R^2+1)*h^2/f_Q) <= c_B*h^4/L`
by the positive `f_Q^2` and substitute `r^2=(h-f_Q)^2=h^2-2h*f_Q+f_Q^2`; collecting
powers of `f_Q` gives exactly `A2*f_Q^2+B2*f_Q+C2 >= 0`. (2) For `A2>0`,
`C2<0` gives one negative and one positive real root, hence the upper tail.
(3) For `A2<0` the quadratic is downward-opening, so its nonnegative locus is
the closed interval between real roots when the discriminant is nonnegative,
else empty. The contrast with singleton-AA is the coupling of the spatial term
through `r=h-f_Q`: the AA route-A floor term is `18*ln8192*h^3/m` independent
of `t`, whereas here it is `18*ln8192*r^2*h^3/(m*f_Q^2)`. (4) Finite arithmetic
(verifier block C). QED.

## 4. Corollary (exact certified subclass / fail-closed family boundary)

**Corollary B86-CERT.** [proved by Proposition B86] For fixed `L>=2, p=2` and
any BAL-AC word `S_{w,t}` (`h=2w`), the bound-form route-A complement-reduced
Lemma-CMB Bernstein certificate for `Q_{hat AC}={AA,CA,CC}` is within budget
`c_B*h^4/L` iff `Qpoly(h,L,p; w+t) >= 0`. Equivalently: an upper tail in `t`
when `h>H_floor`; a (possibly empty, possibly upper-reaching) finite interval
in `t` when `h<H_floor`; and the linear threshold when `h==H_floor` (not
integer at the displayed parameters). This is an exact certified subclass of
BAL-AC for this certificate form, and a fail-closed obstruction outside it.

*Proof.* Immediate from Proposition B86. QED.

## 5. What this does not show

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No lower bound or impossibility for any statistic or algorithm beyond this
  explicit route-A complement-reduced Lemma-CMB certificate form for
  `Q_{hat AC}={AA,CA,CC}`.
- No claim about the delta-precision certificate for `Q_{hat AC}` (that is
  boundary85), route-A/delta-precision for other 3-pair complements, 1/2-pair
  sets, non-pair statistics, other concentration inequalities, or different
  channels.
- No whole-class route-A certification claim beyond the exact `Qpoly>=0`
  condition (in particular below floor it is not all-`t` certified).
- No claim about non-BAL-AC words, different run words `P != AC`, larger
  alphabets, `L=2`, or other noise rates.
- The spatial bound is the placement-independent Lemma-PM bound transported
  through the complement identity (`V_{Q^c}=V_AC <= r^2/(h*m)`), not the
  actual-variance certificate; actual-variance ratios may be much tighter (as
  on `W`, where bound-form fails but actual-variance passes).
- No Lean proof.

## 6. Verifier

[verify_506_bal_pairmeter_boundary86.py](verify_506_bal_pairmeter_boundary86.py)
(stdlib, `python3 -I`). It checks: [A] constants and finite `V2({AA,CA,CC})`
evaluation; [B] BAL-AC family identities and complement identities
(`f_Q=w+t`, pointwise window complement, variance identity/bound) on
representative words including `W`; [C] exact boundary arithmetic (floor sign,
below-floor interval boundary at `h=2,133,096` and `h=8,532,376`,
just-above-floor upper tail at `h=8,532,378`, whole-range above-floor at
`h=10^7`, and the W-point bound-form/actual-variance split); [D]
quadratic/original equivalence and regime-consistent monotonicity/interval
checks on sampled cases; [L] local links and the no-closure marker.

## 7. Ledger

- Question: pick one concrete remaining BAL pair-meter gap/boundary not yet
  certified on optimal-noisy (boundary85 left the route-A complement-reduced
  whole-family boundary for `Q_{hat AC}` open; boundary83 checked route-A only
  on the W point); give an exact certified subclass or fail-closed obstruction
  with explicit witness/constants (#506 M2).
- Result: for `Q_{hat AC}={AA,CA,CC}` on BAL-AC `S_{w,t}` (`h=2w`, `r=w-t`,
  `f_Q=w+t`), the route-A complement-reduced Lemma-CMB Bernstein certificate
  (`eps_A=f_Q/(3h^2)`, `V_Q=V_AC<=r^2/(h*m)`, `V2(Q)=1.0938656134488238...`)
  is within budget `c_B*h^4/L` iff `Qpoly := A2*f_Q^2 + B2*f_Q + C2 >= 0`,
  `A2=c_B*h^4/L-18*ln8192*h^3/m`, `B2=36*ln8192*h^4/m-2*(3*R^2+1)*ln8192*h^2`,
  `C2=-ln8192*(54*V2*h^4/m+18*h^5/m)`. Above the same route-A floor
  `H_floor=18*ln8192*L/(m*c_B)=8,532,377.868916761...` (`A2>0`) this is an
  upper tail in `t`; below floor (`A2<0`) it is a finite `t`-interval (not an
  all-`t` obstruction, because the spatial bound couples through `r=h-f_Q`).
  Witnesses (`L=1000,p=2,m=998`): `h=8,532,376` (below floor) certified for
  `t>=2` only (`t=1` ratio `1.0000005854656453`, `t=2` `0.9999996478612889`);
  `h=8,532,378` (above floor) same tail `t>=2`; `h=2,133,096` certified iff
  `t>=355,520` (tight: `355,519` fails `1.0000004701932292`, `355,520` passes
  `0.9999962510093213`); `h=10^7` whole range (`t=1` ratio `0.8532382243024357`).
  W point (`h=2,133,096,t=1,575`) is bound-form fail-closed (`3.97646368592352`)
  but actual-variance pass (`2.700341796578984e-05`, consistent with boundary83).
- Epistemic class: proved algebraic equivalence (complement identity + Lemma PM
  spatial bound + quadratic rearrangement) and finite numerical instantiation.
- Assumptions: scope lock of #506 M2; imported boundary83 complement identity,
  Lemma PM/CMB, and BAL-AC family identities.
- Evidence: this note, `python3 -I docs/research/verify_506_bal_pairmeter_boundary86.py`.
- Failed approaches: none (sharp boundary note; no closure attempted).
- Recommended next packet: give the analogous exact route-A complement-reduced
  boundary for the remaining cross-pair complement `Q_{hat CA}={AA,AC,CC}`
  (A<->C symmetric to this note but certify explicitly) or for a run-singleton
  complement (`Q_{hat AA}` / `Q_{hat CC}`), or compare route-A vs delta-
  precision certified subclasses on a common witness grid; keep certificate-form
  and no-closure discipline.
- Branch and commit: branch `506-s51-bal-pairmeter-boundary86-20270102`,
  commit `research: BAL pair-meter boundary86 (#506 M2)`.
