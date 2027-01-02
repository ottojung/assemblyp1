# BAL pair-meter boundary 94: exact route-A vs delta-precision comparison boundary for the 3-pair complement Q={AA,AC,CC} on the BAL-AC family (#506 M2, epsilon=1/20)

**Status (BOUNDARY-94).** Exact small checked step (explicit comparison
boundary between two already-certified certificate forms for one fixed 3-pair
complement, with explicit witness constants). No closure claim for milestone 2.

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

[bal-pairmeter-boundary89-506.md](bal-pairmeter-boundary89-506.md) certified
the exact route-A complement-reduced boundary for
`Q_{hat CA}={AA,AC,CC}` on the BAL-AC family, and
[bal-pairmeter-boundary90-506.md](bal-pairmeter-boundary90-506.md) certified
the exact delta-precision complement-reduced boundary for the same
`Q_{hat CA}`. B93 recommended certifying the route-A vs delta-precision
comparison for a cross-pair complement, starting with `Q_{hat CA}` (B89/B90).
The comparison boundary (which form certifies which explicit BAL-AC points, and
how the two certified thresholds relate) for `Q_{hat CA}` was not yet
certified as an explicit note/verifier on optimal-noisy.

This note gives that exact comparison boundary on the BAL-AC family `S_{w,t}`,
as a checked upper-tail comparison with explicit gap witnesses. No closure
claim.

## 1. Sources

- [bal-pairmeter-boundary89-506.md](bal-pairmeter-boundary89-506.md) (route-A
  boundary for Q_hat_CA; imported as B89-CERT).
- [bal-pairmeter-boundary90-506.md](bal-pairmeter-boundary90-506.md) (delta-
  precision boundary formula for Q_hat_CA; imported as B90-FORM for the
  algebraic ratio/quadratic identity and the D_D3>0 upper-tail boundary; the
  present note does not use B90 Proposition 1's "all-t floor obstruction"
  wording, because the direct quadratic remains feasible on the BAL-AC range
  even when `D_D3<=0` for this cross-pair complement, as checked below).
- [bal-pairmeter-boundary83-506.md](bal-pairmeter-boundary83-506.md) (3-pair
  complement reduction identities).
- [bal-pairmeter-boundary92-506.md](bal-pairmeter-boundary92-506.md),
  [bal-pairmeter-boundary93-506.md](bal-pairmeter-boundary93-506.md)
  (same-tail/opposite-tail comparison-boundary shape for run-singleton
  complements).
- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) (Lemma
  CMB).
- [bal-meter-506.md](bal-meter-506.md) (Lemma PM, BAL witness).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope
  lock).

## 2. Setup

Use Lemma PM/CMB notation [imported]. Fix `rho = 3307/3136`, `R = 59/56`,
`c_B = 1/52500`, `ln8192 := ln(8192)`, `p = 2`, `L >= 2`,
`m = p*floor((L-1)/p)`, `Q := Q_{hat CA} = {AA,AC,CC}`, `|Q|=3`,
`n_Q=1`, `V2(Q)=1.0938656134488238...` (max over `r in {A,C,G,T}^2`,
attained at `(A,A)`; finite channel evaluation, verifier block A).

**BAL-AC family.** [imported] For integers `w >= 2` and `1 <= t <= w-1`, let
`S_{w,t} := A^{t+1} C^{t+1} (AC)^{w-t-1}` (circular), `h=2w`, `r=w-t`, with
`f_Q = h-r = w+t`, `delta_Q = 2t`, `V_Q(S)=V_CA(S) <= r^2/(h*m)`.

**Route-A certificate (B89, imported).** Precision `eps_A(Q)=f_Q/(3*h^2)`.
The bound-form route-A Lemma-CMB certificate is within budget `c_B*h^4/L` iff
`Qpoly(h,L,p; f_Q) := A2(h,L,p)*f_Q^2 + B2(h,m)*f_Q + C2(h,m) >= 0`, with
`A2=c_B*h^4/L - 18*ln8192*h^3/m`,
`B2=36*ln8192*h^4/m - 2*(3*R^2+1)*ln8192*h^2`,
`C2=-ln8192*(54*V2(Q)*h^4/m + 18*h^5/m)`. Equivalently in ratio form,
`R_A_route(h,t) <= 1` for the direct B89 ratio (verifier). Define
`R_A(h,L,p) := {t in {1,...,w-1} : R_A_route(h,t) <= 1}`.

**Delta-precision certificate (B90 formula, imported algebraically).**
Precision `eps_D(Q)=|delta_Q|/(3*h^2)=2t/(3*h^2)`. The direct bound-form
delta-precision Lemma-CMB ratio is

`R_D_delta(h,t) := ((54*V2(Q)*h^4/(4*m*t^2) + 9*r^2*h^3/(2*m*t^2) + (3*R^2+1)*h^2/t) * ln8192) / (c_B*h^4/L)`.

It is within budget iff `R_D_delta(h,t) <= 1`, equivalently iff
`D_D3(h,L,p)*t^2 - C_hatCA(h,m)*t - A_hatCA(h,m) >= 0` where
`D_D3=c_B*h^4/(L*ln8192)-9*h^3/(2*m)`,
`A_hatCA=54*V2(Q)*h^4/(4*m)+9*h^5/(8*m)`,
`C_hatCA=(3*R^2+1)*h^2-9*h^4/(2*m)`. Define
`R_D(h,L,p) := {t in {1,...,w-1} : R_D_delta(h,t) <= 1}`.

## 3. Exact comparison boundary

**Proposition B94 (route-A vs delta-precision comparison boundary for
`Q_{hat CA}` on BAL-AC).** [proved by imported B89/B90 algebra + finite
arithmetic] Let `S_{w,t}` be BAL-AC, `h=2w`, `L>=2`, `p=2`, `Q={AA,AC,CC}`.

1. *Imported exact boundaries.* `R_A(h,L,p)` is exactly the B89 route-A
   certified subclass and `R_D(h,L,p)` is exactly the B90 delta-precision
   certified subclass (bound-form Lemma-CMB certificates for the same `Q`).

2. *Same-direction upper-tail structure on the checked family.* On every
   checked point below, both certificates are feasible only on an upper tail
   in `t` (larger `t` is easier): route-A passes at and above its threshold and
   fails below it, and delta-precision passes at and above its threshold and
   fails below it (verifier blocks C/E). This is the opposite direction from
   the run-singleton complements B92/B93, where route-A and delta had opposite
   tails.

3. *Checked strict containment (route-A easier than delta, no opposite
   crossing found).* On every checked `h` in
   `{2,133,094; 2,133,096; 3,000,000; 5,000,000; 8,532,376; 8,532,378; 10,000,000}`,
   the route-A threshold is strictly below the delta-precision threshold, hence
   `R_D(h,L,p) subset R_A(h,L,p)` strictly on that checked `h`. Explicit gap
   witnesses (route-A pass, delta fail) include:
   - `h=2,133,094, t=355,520` (route-A `0.9999957822141764`, delta
     `3.999909995919926`; note `D_D3(2,133,094)=-9,585,876,592 <= 0` but the
     direct delta ratio is still an upper-tail threshold at `t=533,277`, not an
     all-t obstruction);
   - `h=2,133,096, t=355,520` (route-A `0.9999962510093213`, delta
     `3.999917496558239`);
   - `h=3,000,000, t=383,289` (route-A `0.9999997770756891`, delta
     `6.035609592058405`);
   - `h=5,000,000, t=332,048` (route-A `0.9999993032697791`, delta
     `18.186083817431324`);
   - `h=8,532,376, t=2` (route-A `0.9999998822624246`, delta
     `1.1375234358119783e12`);
   - `h=10,000,000, t=1` (route-A `0.8532382243024357`, delta
     `5.332741034934786e12`);
   - `h=10,000,000, t=1,579,688` (route-A `0.23056434409685572`, delta
     `1.0000002706896662`).

4. *Fail-closed no-opposite-crossing check.* No `t` with delta pass and
   route-A fail was found on the checked grid
   `h in {2,133,096; 3,000,000; 5,000,000; 8,532,376; 10,000,000; 20,000,000}`,
   `t in {1,2,10,100,1000,w/4,w/2,w-1}`. This is a finite fail-closed check
   only, not a global dominance proof.

*Proof.* (1) is B89-CERT and B90-FORM. (2) is finite evaluation of the two
direct ratio formulas around the certified thresholds on the displayed points
(verifier blocks C/E). (3) is finite evaluation: at each displayed `h` the
route-A threshold is below the delta threshold and the listed gap point has
route-A ratio `<=1` and delta ratio `>1`. The `h=2,133,094` row additionally
checks the direct delta quadratic/ratio at `D_D3<=0` and finds an upper-tail
threshold at `t=533,277` (ratio `0.9999985816961207`) with failure at
`533,276` (`1.000006082462794`), while route-A's threshold is `355,520`.
(4) is the finite grid check in verifier block D. QED.

## 4. Corollary (checked comparison boundary, fail-closed)

**Corollary B94-COMP.** [proved by Proposition B94] For `Q_{hat CA}` on
BAL-AC, on every checked `h` in the proposition the delta-precision certified
subclass is a strict subset of the route-A certified subclass. The note gives
explicit gap witnesses and an explicit checked no-opposite-crossing grid;
it does **not** claim a global dominance theorem for all `h,L,t` and does not
claim that no crossing exists outside the checked grid.

*Proof.* Immediate from Proposition B94(3,4). QED.

## 5. What this does not show

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No global dominance theorem (`R_D subseteq R_A` for all admissible
  `h,L,t`) and no global incomparability theorem.
- No claim that delta-precision is useless for Q_hat_CA: it is a certified
  upper-tail subclass on the checked points, just strictly weaker there than
  route-A.
- No lower bound or impossibility for any statistic or algorithm beyond these
  two explicit certificate forms.
- No claim about Q_hat_AA, Q_hat_CC, Q_hat_AC, 1/2-pair sets, non-pair
  statistics, other concentration inequalities, or different channels.
- No claim about non-BAL-AC words, different run words `P != AC`, larger
  alphabets, `L=2`, or other noise rates.
- The comparison uses the same placement-independent spatial bounds as B89/B90
  (not actual-variance certificates).
- No Lean proof.

## 6. Verifier

[verify_506_bal_pairmeter_boundary94.py](verify_506_bal_pairmeter_boundary94.py)
(stdlib, `python3 -I`). It checks: [A] constants and finite
`V2({AA,AC,CC})` evaluation (with value sanity check against Q_hat_AC); [B]
BAL-AC family and complement identities (`f_Q=w+t`, `delta_Q=2t`, `V_Q=V_CA`);
[C] imported B89 route-A and B90 delta-precision boundary witnesses/ratios;
[D] checked strict containment (`R_D subset R_A` on checked `h`), explicit
gap witnesses, the `D_D3<=0` direct-form upper-tail check for `h=2,133,094`,
and the finite no-opposite-crossing grid; [E] upper-tail threshold sanity on
sampled points; [L] local links and the no-closure marker.

## 7. Ledger

- Question: pick one concrete remaining BAL pair-meter gap/boundary not yet
  certified on optimal-noisy (B93 left the Q_hat_CA route-A vs delta-precision
  comparison open); give an exact certified subclass or fail-closed
  obstruction with explicit witness/constants (#506 M2).
- Result: for `Q_{hat CA}={AA,AC,CC}` on BAL-AC `S_{w,t}` (`h=2w`, `r=w-t`),
  route-A (B89) and delta-precision (B90 formula) are both upper-tail-in-`t`
  certificates on the checked family. On every checked
  `h in {2,133,094; 2,133,096; 3,000,000; 5,000,000; 8,532,376; 8,532,378; 10,000,000}`
  the route-A threshold is strictly below the delta threshold (strict
  containment `R_D subset R_A` on that checked `h`), with explicit gap
  witnesses including `h=2,133,094,t=355,520` (route-A `0.9999957822141764`,
  delta `3.999909995919926`), `h=2,133,096,t=355,520` (route-A
  `0.9999962510093213`, delta `3.999917496558239`), `h=10,000,000,t=1`
  (route-A `0.8532382243024357`, delta `5.332741034934786e12`), and
  `h=10,000,000,t=1,579,688` (route-A `0.23056434409685572`, delta
  `1.0000002706896662`). The `D_D3<=0` point `h=2,133,094` is not a delta
  all-t obstruction by the direct formula (delta upper-tail threshold
  `533,277`). No delta-pass/routeA-fail point was found on the checked grid
  (fail-closed; no global dominance claim).
- Epistemic class: proved algebraic reduction to imported B89/B90 formulas
  plus finite numerical witness evaluation.
- Assumptions: scope lock of #506 M2; imported B89/B90/B83/PM/CMB identities.
- Evidence: this note, `python3 -I docs/research/verify_506_bal_pairmeter_boundary94.py`.
- Failed approaches: none (comparison/boundary note; no closure attempted).
- Recommended next packet: give the symmetric route-A vs delta-precision
  comparison boundary for the remaining cross-pair complement
  `Q_{hat AC}={AA,CA,CC}` (B86 route-A / B85 delta, certify explicitly with
  its own witnesses), or test the checked `R_D subset R_A` containment on a
  denser `h` grid for Q_hat_CA as a fail-closed stress check (no global
  dominance claim).
- Branch and commit: (filled at commit time)
