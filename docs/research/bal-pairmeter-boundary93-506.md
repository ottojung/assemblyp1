# BAL pair-meter boundary 93: exact route-A vs delta-precision comparison boundary for the 3-pair complement Q={AC,CA,CC} on the BAL-AC family (#506 M2, epsilon=1/20)

**Status (BOUNDARY-93).** Exact small checked step (explicit comparison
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

[bal-pairmeter-boundary87-506.md](bal-pairmeter-boundary87-506.md) certified
the exact route-A complement-reduced boundary for
`Q_{hat AA}={AC,CA,CC}` on the BAL-AC family, and
[bal-pairmeter-boundary84-506.md](bal-pairmeter-boundary84-506.md) certified
the exact delta-precision complement-reduced boundary for the same
`Q_{hat AA}`. Boundary92 gave the analogous route-A vs delta-precision
comparison for the symmetric run-singleton complement `Q_{hat CC}` and
recommended certifying the `Q_{hat AA}` comparison explicitly with its own
witnesses (same coefficient shape, but certify explicitly). The comparison
boundary (which form certifies which explicit BAL-AC points, and whether
either dominates the other) for `Q_{hat AA}` was not yet certified as an
explicit note/verifier on optimal-noisy.

This note gives that exact comparison boundary on the BAL-AC family `S_{w,t}`,
as a fail-closed non-dominance obstruction with explicit witnesses (and
explicit regime points), certified directly from the Q_hat_AA formulas. No
closure claim.

## 1. Sources

- [bal-pairmeter-boundary84-506.md](bal-pairmeter-boundary84-506.md) (delta-
  precision boundary for Q_hat_AA; imported as B84-CERT).
- [bal-pairmeter-boundary87-506.md](bal-pairmeter-boundary87-506.md) (route-A
  boundary for Q_hat_AA; imported as B87-CERT).
- [bal-pairmeter-boundary83-506.md](bal-pairmeter-boundary83-506.md) (3-pair
  complement reduction identities).
- [bal-pairmeter-boundary92-506.md](bal-pairmeter-boundary92-506.md) (symmetric
  Q_hat_CC comparison; same numeric boundary shape, different complement).
- [bal-pairmeter-combined-exact-boundary-506.md](bal-pairmeter-combined-exact-boundary-506.md)
  (exact quadratic-boundary method).
- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) (Lemma
  CMB).
- [bal-meter-506.md](bal-meter-506.md) (Lemma PM, BAL witness).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope
  lock).

## 2. Setup

Use Lemma PM/CMB notation [imported]. Fix `rho = 3307/3136`, `R = 59/56`,
`c_B = 1/52500`, `ln8192 := ln(8192)`, `p = 2`, `L >= 2`,
`m = p*floor((L-1)/p)`, `Q := Q_{hat AA} = {AC,CA,CC}`, `|Q|=3`,
`V2(Q)=1.0938656134488238...` (max over `r in {A,C,G,T}^2`, attained at
`(A,C)`; finite channel evaluation, verifier block A), `n_Q=2`.

**BAL-AC family.** [imported] For integers `w >= 2` and `1 <= t <= w-1`, let
`S_{w,t} := A^{t+1} C^{t+1} (AC)^{w-t-1}` (circular), `h=2w`, with
`f_Q=h-t`, `delta_Q=-2t`, `V_Q(S)=V_AA(S) <= t^2/(h*m)`.

**Route-A certificate (B87, imported).** Precision `eps_A(Q)=f_Q/(3*h^2)`.
The bound-form route-A Lemma-CMB certificate is within budget `c_B*h^4/L` iff
`Qpoly_AAhat(h,L,p;t) := A2(h,L,p)*t^2 + B2t(h,L)*t + C2t(h,L,m) >= 0`, with
`A2=c_B*h^4/L - 18*ln8192*h^3/m`,
`B2t=2*(3*R^2+1)*ln8192*h^2 - 2*c_B*h^5/L`,
`C2t=c_B*h^6/L - ln8192*(54*V2(Q)*h^4/m + 2*(3*R^2+1)*h^3)`. Define
`R_A(h,L,p) := {t in {1,...,w-1} : Qpoly_AAhat(h,L,p;t) >= 0}`.

**Delta-precision certificate (B84, imported).** Precision
`eps_D(Q)=|delta_Q|/(3*h^2)=2t/(3*h^2)`. The bound-form delta-precision
Lemma-CMB certificate is within budget `c_B*h^4/L` iff
`D_D3(h,L,p) := c_B*h^4/(L*ln8192) - 9*h^3/(2*m) > 0` and
`t >= t_star_D3(h,L,p) := ceil((B_D3(h)+sqrt(B_D3(h)^2+4*A_D3(h,m)*D_D3(h,L,p)))/(2*D_D3(h,L,p)))`,
with `A_D3=54*V2(Q)*h^4/(4*m)`, `B_D3=(3*R^2+1)*h^2`. Define
`R_D(h,L,p) := {t in {1,...,w-1} : D_D3(h,L,p)>0 and t >= t_star_D3(h,L,p)}`
(empty when `D_D3<=0`).

**Checked numeric-coefficient identity.** The displayed `V2(Q_{hat AA})` and
`V2(Q_{hat CC})` are equal (both `1.0938656134488238...`, attained at
`(A,C)`), and the Q_hat_AA spatial/precision formulas have the same
`t,h,m,V2` coefficient shape as Q_hat_CC (B84/B87 vs B91/B88). Therefore the
Q_hat_AA route-A and delta bound-form ratios are numerically identical to the
Q_hat_CC ratios on the same `(h,t)`. This is a checked arithmetic identity
(verifier block A), not a name-substitution proof step.

## 3. Exact comparison boundary

**Proposition B93 (route-A vs delta-precision comparison boundary for
`Q_{hat AA}` on BAL-AC).** [proved by imported B84/B87 + finite arithmetic]
Let `S_{w,t}` be BAL-AC, `h=2w`, `L>=2`, `p=2`, `Q={AC,CA,CC}`.

1. *Imported exact boundaries.* `R_A(h,L,p)` is exactly the B87 route-A
   certified subclass and `R_D(h,L,p)` is exactly the B84 delta-precision
   certified subclass (bound-form Lemma-CMB certificates for the same `Q`).

2. *Opposite-tail structure on the checked family.* `R_D` is an upper tail in
   `t` when non-empty (B84). `R_A` is a lower-tail/interval condition in `t`
   on the displayed BAL-AC regime (B87: the spatial penalty grows as `t^2` and
   the precision worsens as `f_Q=h-t` shrinks), and on every checked point
   below its unique boundary it passes and above it fails (verifier block E).
   Consequently the two forms test opposite `t` directions.

3. *Fail-closed non-dominance (explicit witnesses, both directions).* Neither
   certificate form dominates the other on the whole BAL-AC family:
   - *route-A passes, delta-precision fails:* for every checked
     `h in {2,133,096; 3,000,000; 5,000,000; 8,532,376; 10,000,000}` and
     `t=1`, route-A is within budget (ratio `< 0.01`, e.g. `2.800024039331982e-07`
     at `h=10^7`) while delta-precision is fail-closed (ratio `> 1000`, e.g.
     `8.897979052476147e6` at `h=10^7`).
   - *delta-precision passes, route-A fails:* explicit witnesses
     `(h,t) = (3,000,000, 1,116,712)` (delta ratio `1.9425767965071457e-05`,
     route-A ratio `1.0000026300100366`),
     `(5,000,000, 2,167,953)` (delta `2.5975459033153238e-06`, route-A
     `1.0000009319990317`),
     `(8,532,376, 4,266,187)` (delta `5.1281622085918788e-07`, route-A
     `1.00000081986722`),
     `(8,532,378, 4,266,188)` (delta `5.1281594037856133e-07`, route-A
     `1.0000005854656453`).

4. *Regime witnesses (not a global dominance claim).*
   - At `L=1000,p=2,h=2,133,096` (`w=1,066,548`), `R_D` is empty
     (`t_star_D3=3,121,461 > w-1`) while `R_A={1,...,711,028}` is non-empty
     (route-A boundary tight: `711,028` passes, ratio
     `0.9999962510093213`; `711,029` fails, ratio `1.0000004701932292`).
   - At `L=1000,p=2,h=10,000,000` (`w=5,000,000`), `R_A={1,...,w-1}` is the
     whole BAL-AC range (route-A ratio `2.800024039331982e-07` at `t=1`,
     `0.8532382243024357` at `t=w-1`) while `R_D={2,983,...,w-1}` is a proper
     upper tail (delta ratio `1.0006359563700179` at `2,982`, `0.9999651764645503`
     at `2,983`); on this point `R_D subset R_A` strictly.

*Proof.* (1) is B87-CERT and B84-CERT. (2) is the B84 upper-tail theorem and
the B87 quadratic direction together with the checked unique-boundary
evaluations in verifier block E. (3) is finite evaluation of the two explicit
Q_hat_AA ratio formulas at the displayed points: a route-A pass means ratio
`<=1` and a delta fail means ratio `>1` (and conversely), using the same
V2/spatial constants as B84/B87. (4) is finite evaluation at the two displayed
`h` values (verifier blocks C/D). QED.

## 4. Corollary (comparison boundary, fail-closed)

**Corollary B93-COMP.** [proved by Proposition B93] For `Q_{hat AA}` on
BAL-AC, route-A and delta-precision are certificate-form incomparable: there
is no whole-family inclusion `R_A subseteq R_D` and no whole-family inclusion
`R_D subseteq R_A`. The comparison is regime-dependent (delta-empty/routeA-
nonempty at `h=2,133,096`; routeA-whole-range/delta-upper-tail at
`h=10^7`; strict overlap with both difference directions at `h=3,000,000`
where `R_A={1,...,1,116,711}`, `R_D={4,922,...,1,499,999}`).

*Proof.* The two non-inclusion witnesses are given by Proposition B93(3). The
regime examples are Proposition B93(4) and the `h=3,000,000` boundary values
(route-A max `1,116,711`, ratio `0.9999997770756891` at `1,116,711` and
`1.0000026300100366` at `1,116,712`; delta `t_star_D3=4,922`, ratio
`1.00031811481222` at `4,921` and `0.9999116879866357` at `4,922`). QED.

## 5. What this does not show

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No global dominance theorem beyond the explicit checked points/regimes.
- No claim that route-A dominates delta-precision for every large `h` (only
  the displayed `h=10^7` whole-range point is certified here).
- No claim that the two forms are incomparable for every fixed `h`; at
  `h=2,133,096` delta is empty and at `h=10^7` route-A covers the whole range.
- No lower bound or impossibility for any statistic or algorithm beyond these
  two explicit certificate forms.
- No claim about Q_hat_CC, Q_hat_AC, Q_hat_CA, 1/2-pair sets, non-pair
  statistics, other concentration inequalities, or different channels.
- No claim about non-BAL-AC words, different run words `P != AC`, larger
  alphabets, `L=2`, or other noise rates.
- The comparison uses the same placement-independent spatial bounds as B84/B87
  (not actual-variance certificates); actual-variance W-point ratios differ
  slightly between Q_hat_AA and Q_hat_CC (B84/B91), though bound-form ratios
  coincide here by the checked coefficient identity.
- No Lean proof.

## 6. Verifier

[verify_506_bal_pairmeter_boundary93.py](verify_506_bal_pairmeter_boundary93.py)
(stdlib, `python3 -I`). It checks: [A] constants and finite
`V2({AC,CA,CC})` evaluation (with symmetry sanity check against Q_hat_CC) and
the Q_hat_AA/Q_hat_CC bound-form coefficient identity on representative
points; [B] BAL-AC family and complement identities (`f_Q=h-t`,
`delta_Q=-2t`, `V_Q=V_AA`) on representative words; [C] imported B87 route-A
and B84 delta-precision boundary witnesses/ratios evaluated through the
Q_hat_AA formulas; [D] explicit incomparability witnesses in both directions
and the two regime witnesses (`h=2,133,096`, `h=10^7`); [E] delta upper-tail /
route-A lower-tail boundary sanity on sampled points; [L] local links and the
no-closure marker.

## 7. Ledger

- Question: pick one concrete remaining BAL pair-meter gap/boundary not yet
  certified on optimal-noisy (B92 left the symmetric Q_hat_AA route-A vs
  delta-precision comparison open as an explicit note); give an exact
  certified subclass or fail-closed obstruction with explicit witness/constants
  (#506 M2).
- Result: for `Q_{hat AA}={AC,CA,CC}` on BAL-AC `S_{w,t}` (`h=2w`), route-A
  (B87, lower-tail/interval in `t`) and delta-precision (B84, upper tail when
  non-empty) are certificate-form incomparable on the whole family. Explicit
  witnesses (computed via Q_hat_AA formulas): route-A pass / delta fail at
  `t=1` (e.g. `h=10^7`: route-A `2.800024039331982e-07`, delta
  `8.897979052476147e6`); delta pass / route-A fail at
  `(h,t)=(3,000,000,1,116,712)` (delta `1.9425767965071457e-05`, route-A
  `1.0000026300100366`), `(5,000,000,2,167,953)`,
  `(8,532,376,4,266,187)`, `(8,532,378,4,266,188)`. Regime points:
  `h=2,133,096` gives `R_D` empty but `R_A={1,...,711,028}` non-empty;
  `h=10^7` gives `R_A` the whole range while `R_D={2,983,...,4,999,999}`.
  The `h=3,000,000` overlap is explicit (`R_A` up to `1,116,711`,
  `R_D` from `4,922`). The bound-form ratios coincide with the Q_hat_CC
  comparison by the checked V2/coefficient identity (verifier A), while the
  comparison is certified here from Q_hat_AA's own formulas.
- Epistemic class: proved algebraic reduction to imported B84/B87 boundaries
  plus finite numerical witness evaluation.
- Assumptions: scope lock of #506 M2; imported B84/B87/B83/PM/CMB identities.
- Evidence: this note, `python3 -I docs/research/verify_506_bal_pairmeter_boundary93.py`.
- Failed approaches: none (comparison/boundary note; no closure attempted).
- Recommended next packet: give the symmetric route-A vs delta-precision
  comparison boundary for a cross-pair complement, starting with
  `Q_{hat CA}={AA,AC,CC}` (B89 route-A / B90 delta, certify explicitly with
  its own witnesses), or for `Q_{hat AC}` (B86/B85); keep certificate-form and
  no-closure discipline.
- Branch and commit: (filled at commit time)
