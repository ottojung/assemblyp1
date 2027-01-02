# BAL pair-meter boundary 97: exact cross-class delta-precision union boundary for the two 3-pair complement classes on BAL-AC (#506 M2, epsilon=1/20)

**Status (BOUNDARY-97).** Exact small checked step (algebraic non-mirror shape
plus fail-closed union obstruction / checked certified-subclass witnesses for
two explicit delta-precision 3-pair-complement certificate classes). No closure
claim for milestone 2.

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

Boundary 96 certified the cross-class route-A union boundary for the same two
3-pair-complement classes on BAL-AC and recorded the exact mirror identity
`R_run(h,t)=R_cross(h,w-t)`, which makes the two route-A classes opposite
tails. Boundaries 84/85/90/91 gave the exact delta-precision
complement-reduced boundaries for the four 3-pair complements individually, but
the cross-class delta-precision union boundary -- whether the run-singleton and
cross-pair delta-precision classes mirror like route-A, and what their union
does on explicit `h` values -- was not yet certified as an explicit
note/verifier on optimal-noisy.

This note gives that exact cross-class delta-precision comparison boundary on
the BAL-AC family `S_{w,t}`, as an algebraic non-mirror shape plus fail-closed
common-small-`t` union obstruction / checked certified-union witnesses. No
closure claim.

## 1. Sources

- [bal-pairmeter-boundary84-506.md](bal-pairmeter-boundary84-506.md) (delta
  boundary for Q_hat_AA, run-singleton class; imported as B84-CERT).
- [bal-pairmeter-boundary91-506.md](bal-pairmeter-boundary91-506.md) (delta
  boundary for Q_hat_CC, run-singleton class; same formula shape).
- [bal-pairmeter-boundary85-506.md](bal-pairmeter-boundary85-506.md) (delta
  boundary for Q_hat_AC, cross-pair class; imported as B85-CERT).
- [bal-pairmeter-boundary90-506.md](bal-pairmeter-boundary90-506.md) (delta
  boundary for Q_hat_CA, cross-pair class; same formula shape).
- [bal-pairmeter-boundary96-506.md](bal-pairmeter-boundary96-506.md) (route-A
  cross-class mirror/union boundary; this note is the delta-precision analogue).
- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) (Lemma
  CMB).
- [bal-meter-506.md](bal-meter-506.md) (Lemma PM, BAL witness).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope
  lock).

## 2. Setup

Use Lemma PM/CMB notation [imported]. Fix `rho = 3307/3136`, `R = 59/56`,
`c_B = 1/52500`, `ln8192 := ln(8192)`, `p = 2`, `L >= 2`,
`m = p*floor((L-1)/p)`, `V2 = 1.0938656134488238...` (the common V2 value for
the four 3-pair complements on this channel, as certified in B84/B85/B90/B91),
and `H_floor^D3(L,p) := 9*ln8192*L/(2*m*c_B) = 2,133,094.4672291903...` for
`L=1000,p=2`.

**BAL-AC family.** [imported] For integers `w >= 2` and `1 <= t <= w-1`, let
`S_{w,t} := A^{t+1} C^{t+1} (AC)^{w-t-1}` (circular), `h=2w`, `r=w-t`.

**Run-singleton delta-precision class (B84/B91, imported).** `Q_run` is
`Q_{hat AA}={AC,CA,CC}` or `Q_{hat CC}={AA,AC,CA}`; on BAL-AC,
`delta_Q=-2t`, `eps_D=2t/(3*h^2)`, `V_Q(S) <= t^2/(h*m)`. The direct
bound-form delta-precision Lemma-CMB ratio is

`RD_run(h,t) := ((54*V2*h^4/(4*m*t^2) + 9*h^3/(2*m) + (3*R^2+1)*h^2/t) * ln8192) / (c_B*h^4/L)`.

The budget inequality is equivalent to
`D_D3(h,L,p)*t^2 - B_D3(h)*t - A_D3(h,m) >= 0`,
`D_D3(h,L,p)=c_B*h^4/(L*ln8192)-9*h^3/(2*m)`, `A_D3=54*V2*h^4/(4*m)`,
`B_D3=(3*R^2+1)*h^2`. Since `A_D3,B_D3>0`, this has no `t>=1` solution when
`D_D3<=0` (run floor obstruction). When `D_D3>0`, B84/B91-CERT gives the exact
upper tail `t >= t_star_run(h,L,p) := ceil((B_D3+sqrt(B_D3^2+4*A_D3*D_D3))/(2*D_D3))`.

**Cross-pair delta-precision class (B85/B90, imported formula).** `Q_cross` is
`Q_{hat AC}={AA,CA,CC}` or `Q_{hat CA}={AA,AC,CC}`; on BAL-AC,
`delta_Q=2t`, `eps_D=2t/(3*h^2)`, `V_Q(S) <= r^2/(h*m)`, `r=w-t`. The direct
bound-form delta-precision Lemma-CMB ratio is

`RD_cross(h,t) := ((54*V2*h^4/(4*m*t^2) + 9*r^2*h^3/(2*m*t^2) + (3*R^2+1)*h^2/t) * ln8192) / (c_B*h^4/L)`.

Using `r^2/t^2=h^2/(4*t^2)-h/t+1`, the budget inequality is equivalent to
`D_D3(h,L,p)*t^2 - C_hat(h,m)*t - A_hat(h,m) >= 0`,
`A_hat=54*V2*h^4/(4*m)+9*h^5/(8*m)`,
`C_hat=(3*R^2+1)*h^2-9*h^4/(2*m)`. When `D_D3>0`, B85/B90-CERT gives the
exact upper tail `t >= t_star_cross(h,L,p) := ceil((C_hat+sqrt(C_hat^2+4*A_hat*D_D3))/(2*D_D3))`.
When `D_D3<0` the quadratic opens downward and may still have a feasible
upper interval (the run-style "floor obstruction" argument does not apply
because `C_hat` is negative); the exact feasible set is then determined by the
two real roots when the discriminant is nonnegative.

## 3. Non-mirror shape (algebraic)

**Lemma B97-NM (delta-precision non-mirror).** [proved algebraically + finite
witness] The two delta-precision classes are not mirror tails in the route-A
sense of boundary96.

*Proof.* Substitute `t' := w-t`, `r' := w-t' = t` into `RD_cross(h,t')`: the V2
term becomes `54*V2*h^4/(4*m*(w-t)^2)` and the spatial term becomes
`9*t^2*h^3/(2*m*(w-t)^2)`, while `RD_run(h,t)` has the corresponding V2/linear
terms evaluated at `t` and a constant spatial term `9*h^3/(2*m)`. These are
different functions of `t` (the run spatial term is constant in `t`, the
cross-at-mirror spatial term is `t^2`-dependent), so there is no route-A-style
identity `RD_run(h,t)=RD_cross(h,w-t)`. Explicit finite mismatch witnesses:
`h=10000,t=100` gives `RD_run(h,t)=913.5098955027993` but
`RD_cross(h,w-t)=0.3845657353610024`; `h=10,000,000,t=100` gives
`RD_run(h,t)=700.2089160335504` but `RD_cross(h,w-t)=2.800988669401422e-07`
(verifier block B). QED.

**Corollary B97-TAIL (checked monotone upper-tail shape).** [imported
B84/B90 quadratic tails + finite monotonicity checks] On the checked `h` values
below, both `RD_run(h,t)` and `RD_cross(h,t)` are strictly decreasing in `t`
over `{1,...,w-1}`. Therefore on those checked `h` values the delta-precision
union is a (possibly empty) upper tail

`U_D(h,L,p) := {t in {1,...,w-1} : RD_run(h,t) <= 1 or RD_cross(h,t) <= 1} = {t_star_union(h,L,p), ..., w-1}`

when non-empty, where `t_star_union` is the smaller certified threshold of the
two classes, and the common gap is `{1,...,t_star_union-1}`.

## 4. Exact cross-class delta-precision union boundary

**Proposition B97 (cross-class delta-precision union boundary on BAL-AC).**
[proved by Lemma B97-NM + imported B84/B91 run-floor/quadratic facts + finite
arithmetic] Let `S_{w,t}` be BAL-AC, `h=2w`, `L>=2`, `p=2`.

1. *No route-A-style mirror.* By B97-NM, the cross-pair delta class is not the
   mirror image of the run-singleton delta class (unlike B96 route-A).

2. *Run floor obstruction; cross not floor-obstructed in the same way.*
   For `D_D3(h,L,p)<=0` (`h<=H_floor^D3(L,p)`, `H_floor^D3=2,133,094.4672291903...`
   for `L=1000`), the run-singleton quadratic has no `t>=1` solution (B84/B91:
   `A_D3,B_D3>0`). The cross-pair quadratic is downward-opening when `D_D3<0`
   and can still be feasible because `C_hat<0`; e.g. at `h=2,133,094` (`D_D3<0`)
   the cross class still certifies the upper interval `t>=533,277` (endpoint
   witness `RD_cross(2,133,094,533,277)=0.9999985816961207`,
   `RD_cross(2,133,094,533,276)=1.000006082462794`), while run is empty
   (`RD_run(2,133,094,w-1)=1.0000063731576907`).

3. *Just-above-floor asymmetry (run empty, cross non-empty upper tail).* At
   `h=2,133,096` (`w=1,066,548`, just above `H_floor^D3`), `t_star_run=3,121,461 > w-1`
   (run-singleton delta empty on the family) but `t_star_cross=533,278 <= w-1`
   (cross-pair delta non-empty). Thus
   `U_D = {533,278, ..., 1,066,547}` and the common small-`t` gap
   `{1,...,533,277}` remains. Explicit witnesses:
   `RD_run(h,w-1)=1.0000054355416361` (fail), `RD_cross(h,533,277)=1.0000013944639479` (fail),
   `RD_cross(h,533,278)=0.9999938937394705` (pass).

4. *Large-`h` crossover (run better, common small-`t` gap persists).* For
   `h=3,000,000; 5,000,000; 8,532,376; 10,000,000` both classes are non-empty
   upper tails but `t_star_run < t_star_cross`, so the union is the run tail and
   the common gap is `{1,...,t_star_run-1}`:
   - `h=3,000,000`: run `4922`, cross `686,213`, union starts `4922`; witnesses
     `RD_run(h,4921)=1.0000919251635898` (fail), `RD_run(h,4922)=0.9999744806090013` (pass),
     `RD_cross(h,4921)=65631.49545033599` (fail).
   - `h=5,000,000`: run `3495`, cross `987,748`, union starts `3495`.
   - `h=8,532,376`: run `3056`, cross `1,422,065`, union starts `3056`.
   - `h=10,000,000`: run `2983`, cross `1,579,689`, union starts `2983`; witnesses
     `RD_run(h,2982)=1.0005003008690179` (fail), `RD_run(h,2983)=0.9999726046541053` (pass),
     `RD_cross(h,2982)=598986.7415025068` (fail).

*Proof.* (1) is Lemma B97-NM. (2) is the run quadratic sign argument plus
finite root/endpoint evaluation for the cross quadratic. (3)-(4) are finite
evaluations of the two explicit ratio formulas and the exact quadratic/root
thresholds (verifier blocks C-E). QED.

## 5. What this does not show

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No global theorem for every `h` about which delta class is better, and no
  global theorem that the common small-`t` gap is non-empty for every `h`
  (only checked witnesses / imported floor+t_star formulas).
- No lower bound or impossibility for non-delta certificates, route-A
  certificates, other concentration inequalities, or any actual algorithm.
- No claim that route-A and delta unions together cover BAL-AC (that combined
  union is a separate question).
- No claim about 1/2-pair sets, larger pair sets, mixed statistics, non-BAL-AC
  words, different run words `P != AC`, larger alphabets, `L!=1000`, or other
  noise rates.
- The comparison uses the same placement-independent spatial bounds as
  B84/B85/B90/B91 (not actual-variance certificates).
- No Lean proof.

## 6. Verifier

[verify_506_bal_pairmeter_boundary97.py](verify_506_bal_pairmeter_boundary97.py)
(stdlib, `python3 -I`). It checks: [A] constants and finite
`V2` values for the four 3-pair complements and D_D3 floor; [B] BAL-AC family
identities and the algebraic non-mirror difference identity on sampled points
including the explicit mismatch witness; [C] common floor obstruction
(`h=100,1000,2,133,094`); [D] just-above-floor asymmetry (`h=2,133,096`) with
exact thresholds and witnesses; [E] large-`h` crossover/union witnesses and
checked monotonicity of both ratios in `t`; [L] local links and the no-closure
marker.

## 7. Ledger

- Question: pick one concrete remaining BAL pair-meter gap/boundary not yet
  certified on optimal-noisy (B96 left the cross-class delta-precision union
  boundary open); give an exact certified subclass or fail-closed obstruction
  with explicit witness/constants (#506 M2).
- Result: on BAL-AC `S_{w,t}` (`h=2w`), the two delta-precision 3-pair
  complement classes are not mirror tails (structural non-mirror argument plus
  witnesses `h=10000,t=100`: `RD_run=913.5098955027993` vs
  `RD_cross(h,w-t)=0.3845657353610024`; `h=10,000,000,t=100`:
  `700.2089160335504` vs `2.800988669401422e-07`). Run-singleton delta has the
  true `D_D3` floor obstruction (`D_D3<=0 =>` no `t>=1`), but cross-pair delta
  is not floor-obstructed in the same way: at `h=2,133,094` (`D_D3<0`) run is
  empty (`RD_run(w-1)=1.0000063731576907`) while cross certifies
  `t>=533,277` (`RD_cross(533,277)=0.9999985816961207`,
  `RD_cross(533,276)=1.000006082462794`). Just-above-floor asymmetry:
  `h=2,133,096` gives run empty (`t_star_run=3,121,461>w-1`) but cross upper
  tail `{533,278,...,1,066,547}`. Large-`h` crossover: at
  `h=3,000,000/5,000,000/8,532,376/10,000,000` run is better
  (`t_star_run=4922/3495/3056/2983`, `t_star_cross=686,213/987,748/1,422,065/1,579,689`),
  so union = run tail but the common small-`t` gap `{1,...,t_star_run-1}`
  remains (explicit boundary witnesses checked).
- Epistemic class: proved algebraic non-mirror identity plus imported B84/B85/
  B90/B91 upper-tail characterizations plus finite numerical witness
  evaluation / monotonicity checks.
- Assumptions: scope lock of #506 M2; imported B84/B85/B90/B91/PM/CMB
  identities and B96 context.
- Evidence: this note, `python3 -I docs/research/verify_506_bal_pairmeter_boundary97.py`.
- Failed approaches: none (comparison/boundary note; no closure attempted).
- Recommended next packet: if a concrete gap remains, certify the combined
  route-A + delta-precision union boundary across the two 3-pair-complement
  classes on BAL-AC (B96 union vs B97 union) with explicit gap/coverage
  witnesses, or give a fail-closed obstruction showing the combined union still
  misses an explicit BAL-AC region at a named `h`.
- Branch and commit: `506-bal-pairmeter-boundary97-20270102` (this commit)
