# BAL pair-meter boundary 96: exact cross-class route-A union boundary for the two 3-pair complement classes on BAL-AC (#506 M2, epsilon=1/20)

**Status (BOUNDARY-96).** Exact small checked step (algebraic mirror identity
plus fail-closed union obstruction / checked union-coverage witnesses for two
explicit route-A certificate classes). No closure claim for milestone 2.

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

Boundaries 92--95 certified route-A vs delta-precision comparisons within each
3-pair-complement class on BAL-AC: B92/B93 for the run-singleton complements
`Q_{hat CC}={AA,AC,CA}` / `Q_{hat AA}={AC,CA,CC}` (identical route-A/delta
formulas by the checked V2/coefficient identity of B93), and B94/B95 for the
cross-pair complements `Q_{hat CA}={AA,AC,CC}` / `Q_{hat AC}={AA,CA,CC}`
(identical numeric boundary constants by the A<->C symmetry sanity check of
B95). The cross-class comparison -- which of these two route-A certificate
classes certifies which `t` region on BAL-AC, and whether their union covers
the BAL-AC range on explicit `h` values -- was not yet certified as an
explicit note/verifier on optimal-noisy.

This note gives that exact cross-class route-A comparison boundary on the
BAL-AC family `S_{w,t}`, as an algebraic mirror identity plus fail-closed
union-obstruction / checked union-coverage witnesses. No closure claim.

## 1. Sources

- [bal-pairmeter-boundary87-506.md](bal-pairmeter-boundary87-506.md) (route-A
  boundary for Q_hat_AA, run-singleton class; imported as B87-CERT).
- [bal-pairmeter-boundary88-506.md](bal-pairmeter-boundary88-506.md) (route-A
  boundary for Q_hat_CC, run-singleton class; same formula shape).
- [bal-pairmeter-boundary86-506.md](bal-pairmeter-boundary86-506.md) (route-A
  boundary for Q_hat_AC, cross-pair class; imported as B86-CERT).
- [bal-pairmeter-boundary89-506.md](bal-pairmeter-boundary89-506.md) (route-A
  boundary for Q_hat_CA, cross-pair class; same formula shape).
- [bal-pairmeter-boundary92-506.md](bal-pairmeter-boundary92-506.md),
  [bal-pairmeter-boundary93-506.md](bal-pairmeter-boundary93-506.md)
  (run-singleton route-A/delta comparison; B93 records the Q_hat_AA/Q_hat_CC
  V2/coefficient identity).
- [bal-pairmeter-boundary94-506.md](bal-pairmeter-boundary94-506.md),
  [bal-pairmeter-boundary95-506.md](bal-pairmeter-boundary95-506.md)
  (cross-pair route-A/delta comparison; B95 records the Q_hat_AC/Q_hat_CA
  symmetry sanity check).
- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) (Lemma
  CMB).
- [bal-meter-506.md](bal-meter-506.md) (Lemma PM, BAL witness).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope
  lock).

## 2. Setup

Use Lemma PM/CMB notation [imported]. Fix `rho = 3307/3136`, `R = 59/56`,
`c_B = 1/52500`, `ln8192 := ln(8192)`, `p = 2`, `L >= 2`,
`m = p*floor((L-1)/p)`, `V2 = 1.0938656134488238...` (the common V2 value for
the four 3-pair complements on this channel, as certified in B84--B91).

**BAL-AC family.** [imported] For integers `w >= 2` and `1 <= t <= w-1`, let
`S_{w,t} := A^{t+1} C^{t+1} (AC)^{w-t-1}` (circular), `h=2w`, `r=w-t`.

**Run-singleton complement class (B87/B88, imported).** `Q_run` is
`Q_{hat AA}={AC,CA,CC}` or `Q_{hat CC}={AA,AC,CA}`; on BAL-AC,
`f_{Q_run}=h-t`, `V_{Q_run}(S) <= t^2/(h*m)`. The route-A precision is
`eps_A(Q_run)=f_{Q_run}/(3*h^2)=(h-t)/(3*h^2)`. The direct bound-form route-A
Lemma-CMB ratio is

`R_run(h,t) := ((2*(3*V2/m + t^2/(h*m)) / eps_A(Q_run)^2 + 2*(3*R^2+1)/(3*eps_A(Q_run))) * ln8192) / (c_B*h^4/L)`.

Define `R_A^run(h,L,p) := {t in {1,...,w-1} : R_run(h,t) <= 1}`.

**Cross-pair complement class (B86/B89, imported).** `Q_cross` is
`Q_{hat AC}={AA,CA,CC}` or `Q_{hat CA}={AA,AC,CC}`; on BAL-AC,
`f_{Q_cross}=w+t = h-r`, `V_{Q_cross}(S) <= r^2/(h*m)`. The route-A precision
is `eps_A(Q_cross)=f_{Q_cross}/(3*h^2)=(w+t)/(3*h^2)`. The direct bound-form
route-A Lemma-CMB ratio is

`R_cross(h,t) := ((2*(3*V2/m + r^2/(h*m)) / eps_A(Q_cross)^2 + 2*(3*R^2+1)/(3*eps_A(Q_cross))) * ln8192) / (c_B*h^4/L)`.

Define `R_A^cross(h,L,p) := {t in {1,...,w-1} : R_cross(h,t) <= 1}`.

## 3. Mirror identity

**Lemma B96-MIRROR (route-A cross-class mirror).** [proved algebraically] For
every integer `w>=2`, `h=2w`, `1 <= t <= w-1`, and fixed `L,p,m,V2,R,c_B,ln8192`,

`R_run(h,t) = R_cross(h, w-t)`.

Consequently `t in R_A^run(h,L,p)` iff `w-t in R_A^cross(h,L,p)`.

*Proof.* Write `t' := w-t`. Then `f_{Q_cross}(h,t') = w + t' = 2w-t = h-t =
f_{Q_run}(h,t)`, so `eps_A(Q_cross)(h,t') = eps_A(Q_run)(h,t)`. Also
`r(h,t') = w-t' = t`, so the spatial bound `r(h,t')^2/(h*m) = t^2/(h*m)` equals
the run-singleton spatial bound. Every other constant in the ratio is the same.
Therefore the two ratios are identical. QED.

## 4. Exact cross-class comparison boundary

**Proposition B96 (cross-class route-A union boundary on BAL-AC).** [proved by
Lemma B96-MIRROR + finite arithmetic] Let `S_{w,t}` be BAL-AC, `h=2w`, `L>=2`,
`p=2`.

1. *Mirror reduction.* By B96-MIRROR, the cross-pair route-A class is exactly
   the mirror image of the run-singleton route-A class: `R_A^cross(h,L,p) =
   {w-t : t in R_A^run(h,L,p)}`. In particular the two classes have identical
   cardinalities on every `h`.

2. *Opposite-tail shape on the checked family.* On every checked `h` below,
   `R_A^run` is a lower-tail/interval in `t` (passes at small `t`, fails at
   large `t`) and `R_A^cross` is an upper-tail/interval in `t` (passes at
   large `t`, fails at small `t`), with the mirror threshold relation
   `t_cross_min(h) = w - t_run_max(h)` when both are non-empty.

3. *Fail-closed union obstruction (small `h`).* For `h=100` (`w=50`) and
   `h=1000` (`w=500`), neither route-A class certifies any `t in {1,...,w-1}`:
   `min_{t} R_run(h,t) = min_{t} R_cross(h,t) = 7003.76929060393 > 1` at
   `h=100` (min at `t=49` for cross / `t=1` for run, by mirror), and
   `= 32.16540639046805 > 1` at `h=1000` (min at `t=499` for cross / `t=1` for
   run). Thus the route-A 3-pair-complement union is empty on these explicit
   BAL-AC points.

4. *Fail-closed middle-gap obstruction (intermediate `h`).* For
   `h=10,000` (`w=5000`), `R_A^run` is `{1,...,278}` and `R_A^cross` is
   `{4722,...,4999}` (checked by threshold scan), so the union misses the
   middle gap `{279,...,4721}`. Explicit witnesses:
   - `t=278`: run `0.9981216656192007` (pass), cross `683.9540175469253` (fail);
   - `t=279`: run `1.0033558482537406` (fail), cross `683.4058019167161` (fail);
   - `t=3000`: run `157.2944221558657` (fail), cross `53.76997999466589` (fail);
   - `t=4721`: run `683.4058019167161` (fail), cross `1.0033558482537406` (fail);
   - `t=4722`: run `683.9540175469253` (fail), cross `0.9981216656192007` (pass).
   For `h=100,000` the checked middle gap is `{9754,...,40246}` (cross threshold
   `40247`, run threshold `9753`); for `h=500,000` the checked middle gap is
   `{97442,...,152558}`.

5. *Checked union-coverage witnesses (larger `h`).* On the checked
   `h in {1,000,000; 1,500,000; 2,000,000; 2,133,094; 2,133,096; 3,000,000; 5,000,000; 8,532,376; 10,000,000}`,
   the two route-A thresholds overlap or meet:
   `t_cross_min(h) <= t_run_max(h)+1`, hence
   `R_A^run(h,L,p) union R_A^cross(h,L,p) = {1,...,w-1}` on that checked `h`
   (by the checked tail shape and threshold scan). Explicit threshold witnesses
   include `h=1,000,000`: run up to `255,030`, cross from `244,970` (overlap);
   `h=2,133,096`: run up to `711,028`, cross from `355,520` (overlap);
   `h=10,000,000`: run up to `4,999,999`, cross from `1` (full overlap).

*Proof.* (1) is Lemma B96-MIRROR. (2)-(5) are finite evaluations / threshold
scans of the two explicit ratio formulas over the named `h` values and explicit
`t` witnesses (verifier blocks C-E). The threshold-scan check is exhaustive in
`t` for the small-`h` obstruction cases (`h<=1000`) and uses the monotone-tail
scan (with endpoint/witness checks) for the named larger `h` values; every
displayed gap/overlap witness is evaluated directly. QED.

## 5. What this does not show

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No global theorem that the two route-A 3-pair-complement classes fail to
  cover all BAL-AC `t` for every `h` below some threshold, and no global
  theorem that they cover for every `h` above some threshold (only checked
  witnesses).
- No lower bound or impossibility for non-route-A certificates, non-3-pair
  statistics, delta-precision certificates, other concentration inequalities,
  or any actual algorithm.
- No claim about 1/2-pair sets, larger pair sets, mixed statistics, or any
  combination of route-A with delta-precision.
- No claim about non-BAL-AC words, different run words `P != AC`, larger
  alphabets, `L!=1000`, or other noise rates.
- The comparison uses the same placement-independent spatial bounds as
  B86/B87/B88/B89 (not actual-variance certificates).
- No Lean proof.

## 6. Verifier

[verify_506_bal_pairmeter_boundary96.py](verify_506_bal_pairmeter_boundary96.py)
(stdlib, `python3 -I`). It checks: [A] constants and finite
`V2` values for the four 3-pair complements; [B] BAL-AC family identities and
the algebraic mirror identity `R_run(h,t)=R_cross(h,w-t)` on sampled points;
[C] small-`h` fail-closed empty-union obstruction (`h=100,1000`) by exhaustive
`t` scan; [D] middle-gap obstruction witnesses (`h=10,000;100,000;500,000`)
with threshold scans and explicit gap points; [E] checked union-coverage
threshold witnesses for larger `h`; [L] local links and the no-closure marker.

## 7. Ledger

- Question: pick one concrete remaining BAL pair-meter gap/boundary not yet
  certified on optimal-noisy (B92--B95 left the cross-class route-A comparison
  between run-singleton and cross-pair 3-pair-complement classes open); give an
  exact certified subclass or fail-closed obstruction with explicit
  witness/constants (#506 M2).
- Result: on BAL-AC `S_{w,t}` (`h=2w`), the route-A run-singleton-complement
  ratio and cross-pair-complement ratio satisfy the exact mirror identity
  `R_run(h,t)=R_cross(h,w-t)` (algebraic). Consequently the two route-A classes
  are mirror tails. Fail-closed union obstruction: for `h=100,1000` neither
  class certifies any `t` (`min ratio 7003.76929060393` / `32.16540639046805`).
  Middle-gap obstruction: `h=10,000` gives run tail `{1,...,278}`, cross tail
  `{4722,...,4999}`, gap `{279,...,4721}` (explicit witnesses at
  `278/279/3000/4721/4722`); `h=100,000` and `500,000` give checked middle gaps
  as recorded. Checked union-coverage: for
  `h in {1,000,000;1,500,000;2,000,000;2,133,094;2,133,096;3,000,000;5,000,000;8,532,376;10,000,000}`
  the mirror thresholds overlap/meet (e.g. `h=2,133,096` run up to `711,028`,
  cross from `355,520`; `h=10,000,000` cross from `1`).
- Epistemic class: proved algebraic mirror identity plus finite numerical
  witness evaluation / threshold scans.
- Assumptions: scope lock of #506 M2; imported B86/B87/B88/B89/PM/CMB
  identities and B93/B95 symmetry sanity checks.
- Evidence: this note, `python3 -I docs/research/verify_506_bal_pairmeter_boundary96.py`.
- Failed approaches: none (comparison/boundary note; no closure attempted).
- Recommended next packet: if a concrete gap remains, certify the analogous
  cross-class delta-precision union boundary (B84/B85/B90/B91 formulas) with the
  same mirror-identity + fail-closed gap/coverage discipline, or test the
  route-A union-coverage threshold `h` more densely as a fail-closed stress
  check (no global threshold theorem claim).
- Branch and commit: `506-bal-pairmeter-boundary96-20270102` (this commit)
