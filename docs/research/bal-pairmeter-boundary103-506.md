# BAL pair-meter boundary 103: proved odd-block bound certifies the B98/B99 middle-gap delta-precision margin for `Q={AA,AC,CC}` at `h=500000,t=125000` on BAL-AC (#506 M2, epsilon=1/20)

**Status (BOUNDARY-103).** Exact small checked step (proved generic
spatial-variance upper bound from B101, applied to the open delta-precision
margin for the same named CMB certificate instance at the same explicit B98/B99
middle-gap point). No closure claim for milestone 2.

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

Boundary 101 certified the `Q={AA,AC,CC}` (complement of `CA`) count-margin
instance at `h=500000,t=125000` by a proved odd-block range bound. Boundary 102
certified the symmetric `Q={AA,CA,CC}` (complement of `AC`) delta-precision
margin at the same point by a proved even-block range bound (B100). B102
recommended certifying or fail-closing the `h=500000,t=125000` delta-precision
margin for the symmetric `Q={AA,AC,CC}` complement-of-CA instance, using B101's
proved odd-block bound, by a proved non-actual-`V_Q` bound of the same
interval-intersection shape, or giving a fail-closed obstruction where no such
proved bound exists.

This note certifies the `Q={AA,AC,CC}` delta-precision margin at the same
explicit point by the same proved B101 odd-block range bound. No closure claim.

## 1. Sources

- [bal-pairmeter-boundary102-506.md](bal-pairmeter-boundary102-506.md)
  (AC-complement delta-precision certificate at the same point; B102
  recommendation).
- [bal-pairmeter-boundary101-506.md](bal-pairmeter-boundary101-506.md)
  (CA-complement count-margin proved odd-block bound at the same point; imported
  as the proved `V_Q` bound used here).
- [bal-pairmeter-boundary100-506.md](bal-pairmeter-boundary100-506.md)
  (AC-complement count-margin proved even-block bound at the same point).
- [bal-pairmeter-boundary99-506.md](bal-pairmeter-boundary99-506.md) (all-subset
  actual-`V_Q` CMB obstruction at `h=10000,t=3000`, and the
  `h=500000,t=125000` actual-`V_Q` contrast/witness values).
- [bal-pairmeter-boundary98-506.md](bal-pairmeter-boundary98-506.md) (combined
  route-A + delta-precision four-certificate union boundary; B98 middle-gap
  witness at `h=500000,t=125000`, delta-precision cross-pair ratio
  `4.2666369971960325`).
- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) (Lemma
  CMB Bernstein formula shape).
- [bal-meter-506.md](bal-meter-506.md) (Lemma PM, `V_Q` definition, BAL
  witness).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope
  lock).

## 2. Setup

Use Lemma PM/CMB notation [imported]. Fix `rho = 3307/3136`, `R = 59/56`,
`c_B = 1/52500`, `ln8192 := ln(8192)`, `p = 2`, `L >= 2`,
`m = p*floor((L-1)/p) = 998`.

**BAL-AC family.** [imported] For integers `w >= 2` and `1 <= t <= w-1`, let
`S_{w,t} := A^{t+1} C^{t+1} (AC)^{w-t-1}` (circular), `h=2w`, `r=w-t`. Pair
counts are `f_AA=f_CC=t`, `f_AC=f_CA=w-t`. Deltas are
`delta_AA=delta_CC=2t`, `delta_AC=delta_CA=-2t` [B99/B98].

**Named certificate instance.** `Q := {AA,AC,CC}` (complement of `CA`),
`|Q|=3`, `f_Q = h - f_CA = w+t = 375000`, signed delta
`delta_Q = delta_AA + delta_AC + delta_CC = 2t - 2t + 2t = 2t = 250000`,
delta-precision margin
`eps_delta(Q) := |delta_Q|/(3*h^2) = 2t/(3*h^2) = 1/3000000`.
The finite channel constant is `V2(Q)=1.0938656134488238` [B84/B91/B99 finite
evaluation, exact for this 3-complement class; equals the A<->C-symmetric
AC-complement value].

The direct Lemma-CMB Bernstein sufficient count is

`N(Q,eps;S) := (2*(3*V2(Q)/m + V_Q(S))/eps^2 + 2*(|Q|*R^2+1)/(3*eps)) * ln8192`,

and the M2 budget is `B := c_B*h^4/L`.

**Actual spatial variance.** [imported definition] For window length `m`,
`V_Q(S) := (1/h) sum_{s=0}^{h-1} (cnt_Q(s,m)/m - f_Q/h)^2`,
where `cnt_Q(s,m)` counts window positions whose cyclic pair lies in `Q`.

## 3. Proved spatial-variance bound at the middle-gap point (imported from B101)

Fix the explicit B98/B99 point
`h=500000, w=250000, t=125000, r=w-t=125000, L=1000, m=998`.

**Proposition B101 (imported, proved odd-block range bound for `V_Q` at
`h=500000,t=125000`).** [proved combinatorial bound, B101]
For `S=S_{250000,125000}` and `Q={AA,AC,CC}`,

`V_Q(S) <= (m/2 - 0.5)^2 / m^2 = (249.5)^2 / 998^2 = 0.0625`.

In particular `V_Q(S) <= 0.0625`, stronger than the B98 generic spatial bound
`V_Q <= r^2/(h*m) = 31.312625250501002` by a factor `> 501`.

*Proof reference.* B101 Proposition B101: the CA positions are the contiguous
odd block `Aset_CA = {2t+1,2t+3,...,h-1}` of size `r`; for a window of even
length `m` the centered count is `D(s)=e_bad(s)-m*r/h in [-249.5,249.5]`
(integer intersection-range bound, with `e_bad(s)` the intersection count with
the complementary odd block `{1,3,...,2t-1}`). The structural identities are
reproduced by this note's verifier.

## 4. Certified point (delta-precision margin)

**Proposition B103-Cert (B98/B99 middle-gap point certified by a proved bound,
CA-complement delta-precision margin).** [proved bound + finite arithmetic] For
`S=S_{250000,125000}`, `h=500000`, `L=1000`, `m=998`, `Q={AA,AC,CC}`,
delta-precision margin `eps=2t/(3*h^2)=1/3000000`, the imported proved bound of
Proposition B101 gives

`N(Q,eps;S) <= (2*(3*V2(Q)/m + (249.5)^2/m^2)/eps^2 + 2*(|Q|*R^2+1)/(3*eps)) * ln8192
 = 10670685536703.24`,

while the M2 budget is `B = c_B*h^4/L = 1190476190476190.5`, so the proved
bound ratio is `N/B <= 0.008963375850830721 <= 1`.

For comparison (imported/checked): B98's generic bound gave delta-precision
ratio `4.2666369971960325 > 1` for the same point/instance (the cross-pair
delta form), while the actual-`V_Q` evaluation gives ratio
`0.008940713855210915...` for this same certificate instance. The proved bound
here closes that bound-form gap at this explicit point for the CA-complement
delta-precision margin without using the actual-`V_Q` window-sum evaluation as
the certificate input.

*Proof.* Substitute the constants above. The spatial-variance term dominates in
this bound (`(249.5)^2/m^2 = 0.0625`, while `3*V2(Q)/m = 0.003288173...`), but
the total is still far below the budget. The finite arithmetic is checked by
the verifier. QED.

## 5. What this does not show

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No certification of any other middle-gap point, and no general formula
  covering all `h,t` (this is one explicit point; the argument uses its
  arithmetic, e.g. `t=w/2` and `m` even, and imports B101's bound for this
  point).
- No claim that the estimator knows this bound or `V_Q(S)`; this is a
  mathematical certificate bound for the named point/instance.
- No claim for the count margin (certified in B101), for the symmetric
  `Q={AA,CA,CC}` delta-precision margin at this point (certified in B102), for
  other Q/margins, for non-BAL-AC words, for other run words `P != AC`, for
  larger alphabets, for `L!=1000`, or for other noise rates.
- No obstruction claim (this is a positive certificate for one point/instance).
- No Lean proof.

## 6. Verifier

[verify_506_bal_pairmeter_boundary103.py](verify_506_bal_pairmeter_boundary103.py)
(stdlib, `python3 -I`). It checks: [A] the structural identities for
`S_{250000,125000}` (`h,w,t,r`, pair counts, `f_Q`, `delta_Q`, `eps_delta`,
`V2(Q)`); [B] the imported B101 odd-block range bound
(`V_Q <= (249.5)^2/m^2`) and that it is stronger than the B98 generic bound;
[C] the proved-bound CMB delta-precision certificate ratio `<= 1` for the named
point/instance; [D] the B98 generic bound-form delta ratio is reproduced as
`> 1` and the proved bound is strictly stronger (and the actual-`V_Q` window-sum
is `<=` proved bound and gives ratio consistent with the B99 actual-`V_Q`
contrast class); [E] exact structural sanity (`D(s)` range, mean zero);
[L] local links and no-closure markers.

## 7. Ledger

- Question: pick one concrete remaining BAL pair-meter gap/boundary not yet
  certified on optimal-noisy (B102 recommended certifying the
  `h=500000,t=125000` delta-precision margin for the symmetric `Q={AA,AC,CC}`
  complement-of-CA instance, using B101's proved odd-block bound, at this same
  point, by a proved non-actual-`V_Q` bound of the same interval-intersection
  shape, or giving a fail-closed obstruction where no such proved bound exists);
  give an exact certified subclass or fail-closed obstruction with explicit
  witness/constants (#506 M2).
- Result: certified the explicit B98/B99 middle-gap point
  `S_{250000,125000}` (`h=500000,t=125000`, `L=1000`, `m=998`) for
  `Q={AA,AC,CC}` (complement of `CA`), delta-precision margin
  `eps_delta=|delta_Q|/(3*h^2)=2t/(3*h^2)=1/3000000` (`delta_Q=2t=250000`),
  by the imported B101 proved odd-block range bound
  `V_Q(S) <= (249.5)^2/m^2 = 0.0625` (stronger than B98's generic
  `r^2/(h*m)=31.312625250501002`). The resulting direct Lemma-CMB bound-form
  ratio is `<= 0.008963375850830721 <= 1` (budget
  `B=c_B*h^4/L=1190476190476190.5`, proved-bound `N<=10670685536703.24`),
  while B98's generic bound gave `4.2666369971960325 > 1` for the same
  point/instance. The actual `V_Q` is `0.06233366733466961...` (window-sum
  consistency check only).
- Epistemic class: proved combinatorial range bound imported from B101 plus
  finite arithmetic evaluation for the delta-precision margin; actual-`V_Q`
  window-sum used only as a consistency check.
- Assumptions: scope lock of #506 M2; imported Lemma-PM/CMB formula shape,
  B98/B99 middle-gap point context, and B101 proved odd-block bound.
- Evidence: this note, `python3 -I docs/research/verify_506_bal_pairmeter_boundary103.py`.
- Failed approaches: none (certified point note; no closure attempted).
- Recommended next packet: certify or fail-close another explicit B98/B99
  middle-gap point/certificate-form still open (e.g. a non-middle-gap point, or
  a different margin/certificate form at a point where no proved non-actual-`V_Q`
  bound is yet recorded) by a proved non-actual-`V_Q` bound of the same
  interval-intersection shape, or give a fail-closed obstruction where no such
  proved bound exists; keep the actual-vs-proved-bound distinction explicit.
- Branch and commit: `506-s51-bal-pairmeter-boundary103-20270102` (this commit)
