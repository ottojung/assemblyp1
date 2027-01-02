# BAL pair-meter boundary 110: proved range bound certifies the B98/B99 middle-gap point `h=500000,t=125000` for the run-pair set `Q={AC,CA}` delta-precision margin on BAL-AC (#506 M2, epsilon=1/20)

**Status (BOUNDARY-110).** Exact small checked step (proved generic spatial-variance upper bound by the trivial 0/1 window-count range, certifying one explicit B98/B99 middle-gap point for one explicit named CMB certificate instance). No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of common length L, the estimator receives neither h nor B, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. Only the M2 BAL pair-meter budget question below is in scope.

"BAL" here means the balanced-letter dominant-run single-letter-obstructed family in the XREP-RM sense ([bal-meter-506.md](bal-meter-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)): `P=AC`, `p=2`, `delta_A=delta_C=0`.

## 0. Question

Boundary 98 left a fail-closed middle-gap witness at `h=500000,t=125000` for the four route-A/delta 3-pair-complement bound-form certificates (all four ratios `1.896..., 1.896..., 4.267..., 4.267... > 1` under the generic bound `V_Q <= r^2/(h*m)` or `t^2/(h*m)`). Boundaries 100-107 certified each of the four 3-pair-complement classes (count and delta margins) at that same point by proved non-actual-`V_Q` bounds. Boundary 99 showed that the bound-form gap is not an actual-`V_Q` obstruction at that point (best actual ratio `0.003973604736898166...` for `Q={AA,CA,CC}`, count margin).

The run-pair 2-set `Q={AC,CA}` (and its complement `{AA,CC}`) was not yet certified at that point by any proved non-actual-`V_Q` bound. Boundary 99 recorded it as the best delta-margin instance at the B98 middle-gap point `h=10,000,t=3,000` (ratio `12.419479191...`), and at `h=500000,t=125000` its actual-`V_Q` delta ratio is `0.008606570324727612`. This note certifies that instance by a proved range bound. No closure claim.

## 1. Sources

- [bal-pairmeter-boundary99-506.md](bal-pairmeter-boundary99-506.md) (all-subset actual-`V_Q` CMB obstruction at `h=10000,t=3000`, and the `h=500000,t=125000` actual-`V_Q` contrast/witness values, including the `Q={AC,CA}` delta instance).
- [bal-pairmeter-boundary98-506.md](bal-pairmeter-boundary98-506.md) (combined route-A + delta-precision four-certificate union boundary; B98 middle-gap witness at `h=500000,t=125000`).
- [bal-pairmeter-boundary100-506.md](bal-pairmeter-boundary100-506.md) (proved-bound certificate template for the same point).
- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) (Lemma CMB Bernstein formula shape).
- [bal-meter-506.md](bal-meter-506.md) (Lemma PM, `V_Q` definition, BAL witness).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock).

## 2. Setup

Use Lemma PM/CMB notation [imported]. Fix `rho = 3307/3136`, `R = 59/56`, `c_B = 1/52500`, `ln8192 := ln(8192)`, `p = 2`, `L >= 2`, `m = p*floor((L-1)/p) = 998`.

**BAL-AC family.** [imported] For integers `w >= 2` and `1 <= t <= w-1`, let `S_{w,t} := A^{t+1} C^{t+1} (AC)^{w-t-1}` (circular), `h=2w`, `r=w-t`. Pair counts are `f_AA=f_CC=t`, `f_AC=f_CA=w-t`; deltas are `delta_AA=delta_CC=2t`, `delta_AC=delta_CA=-2t`.

**Named certificate instance.** `Q := {AC, CA}` (the run-pair 2-set, complement of `{AA, CC}`), `|Q|=2`, `f_Q = f_AC + f_CA = 2*(w-t) = 250000`, signed delta `delta_Q = delta_AC + delta_CA = -2t - 2t = -4t = -500000`, so `|delta_Q| = 500000`, delta-precision margin `eps_delta(Q) := |delta_Q|/(3*h^2) = 500000/(3*500000^2) = 6.666666666666667e-07`. The finite channel constant is `V2(Q)=1.1130441254945858` [B99 finite evaluation].

The direct Lemma-CMB Bernstein sufficient count is

`N(Q,eps;S) := (2*(3*V2(Q)/m + V_Q(S))/eps^2 + 2*(|Q|*R^2+1)/(3*eps)) * ln8192`,

and the M2 budget is `B := c_B*h^4/L`.

**Actual spatial variance.** [imported definition] For window length `m`, `V_Q(S) := (1/h) sum_{s=0}^{h-1} (cnt_Q(s,m)/m - f_Q/h)^2`, where `cnt_Q(s,m)` counts window positions whose cyclic pair lies in `Q`.

## 3. Proved spatial-variance bound at the middle-gap point

Fix the explicit B98/B99 point `h=500000, w=250000, t=125000, r=w-t=125000, L=1000, m=998`.

**Proposition B110 (proved 0/1 range bound for `V_Q` at `h=500000,t=125000`).** [proved combinatorial bound] For `S=S_{250000,125000}` and `Q={AC,CA}`,

`V_Q(S) <= 1/4`.

*Proof.* `Q` has density `f_Q/h = 250000/500000 = 1/2`. For any window of length `m`, the count `cnt_Q(s,m)` is an integer between `0` and `m`, so the deviation from the mean window count `m/2` satisfies `|cnt_Q(s,m) - m/2| <= m/2`. Hence each squared deviation is at most `(m/2)^2`, and averaging over `s` gives `V_Q(S) <= (m/2)^2/m^2 = 1/4`. The bound uses only the 0/1 nature of the pair indicator and the density `1/2`; it does not evaluate window sums. QED.

*Remark.* The actual `V_Q` is `0.2493326693386758...` (consistency check, verifier), which lies just below the proved range bound `1/4`, so the bound is essentially tight for this instance.

## 4. Certified point

**Proposition B110-Cert (B98/B99 middle-gap point certified by a proved bound, run-pair delta-precision margin).** [proved bound + finite arithmetic] For `S=S_{250000,125000}`, `h=500000`, `L=1000`, `m=998`, `Q={AC,CA}`, delta-precision margin `eps=|delta_Q|/(3*h^2)=500000/(3*500000^2)=6.666666666666667e-07`, the proved bound of Proposition B110 gives

`N(Q,eps;S) <= (2*(3*V2(Q)/m + 1/4)/eps^2 + 2*(|Q|*R^2+1)/(3*eps)) * ln8192
 = 1.0272976717681443e13`,

while the M2 budget is `B = c_B*h^4/L = 1.1904761904761905e15`, so the proved bound ratio is `N/B <= 0.008629300442852412 <= 1`.

For comparison (imported/checked): Boundary 99's actual-`V_Q` evaluation gave ratio `0.008606570324727612` for this same certificate instance, which sits just below the proved bound. The proved bound here closes the certification of this instance at this explicit point without using the actual-`V_Q` window-sum evaluation as the certificate input.

*Proof.* Substitute the constants above. The finite arithmetic is checked by the verifier. QED.

## 5. What this does not show

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No certification of any other middle-gap point, and no general formula covering all `h,t` (this is one explicit point; the argument uses its density `1/2` and the trivial 0/1 range).
- No claim that the estimator knows this bound or `V_Q(S)`; this is a mathematical certificate bound for the named point/instance.
- No claim for the count margin at this point, for other Q/margins, for non-BAL-AC words, for other run words `P != AC`, for larger alphabets, for `L!=1000`, or for other noise rates.
- No obstruction claim (this is a positive certificate for one point/instance).
- No Lean proof.

## 6. Verifier

[verify_506_bal_pairmeter_boundary110.py](verify_506_bal_pairmeter_boundary110.py) (stdlib, `python3 -I`). It checks: [A] the structural identities for `S_{250000,125000}` (`h,w,t,r`, pair counts, `f_Q`, `delta_Q`, `eps_delta`, `V2(Q)`); [B] the proved 0/1 range bound `V_Q <= 1/4` and that it is the squared half-range; [C] the proved-bound CMB delta-precision certificate ratio `<= 1` for the named point/instance; [D] the actual-`V_Q` window-sum is `<=` the proved bound and gives ratio `0.008606570324727612` consistent with B99; [E] exact structural sanity (`D(s)` range within `[-m/2,m/2]`, mean zero); [L] local links and no-closure markers.

## 7. Ledger

- Question: pick one concrete remaining BAL pair-meter gap/boundary not yet certified on optimal-noisy (the run-pair 2-set `Q={AC,CA}` delta-precision margin at the B98/B99 middle-gap point `h=500000,t=125000` was open, with only actual-`V_Q` evidence recorded); give an exact certified subclass with explicit witness/constants (#506 M2).
- Result: certified the explicit B98/B99 middle-gap point `S_{250000,125000}` (`h=500000,t=125000`, `L=1000`, `m=998`) for `Q={AC,CA}` (complement of `{AA,CC}`), delta-precision margin `eps_delta=|delta_Q|/(3*h^2)=500000/(3*500000^2)=6.666666666666667e-07` (`|delta_Q|=500000`, `f_Q=250000`) by the proved 0/1 range bound `V_Q(S) <= 1/4`. The resulting direct Lemma-CMB bound-form ratio is `<= 0.008629300442852412 <= 1` (budget `B=c_B*h^4/L=1.1904761904761905e15`, proved-bound `N<=1.0272976717681443e13`), while the actual `V_Q` gives ratio `0.008606570324727612`. The bound is essentially tight (actual `V_Q=0.2493326693386758...`).
- Epistemic class: proved combinatorial range bound (0/1 window-count range) plus finite arithmetic evaluation for the delta-precision margin; actual-`V_Q` window-sum used only as a consistency check.
- Assumptions: scope lock of #506 M2; imported Lemma-PM/CMB formula shape, B98/B99 middle-gap point context.
- Evidence: this note, `python3 -I docs/research/verify_506_bal_pairmeter_boundary110.py`.
- Failed approaches: none (certified point note; no closure attempted).
- Recommended next packet: certify or fail-close another explicit middle-gap point/certificate-form still open (e.g. the count margin for `Q={AC,CA}`, or a singleton/mixed 2-set margin) by a proved non-actual-`V_Q` bound, or give a fail-closed obstruction where no such proved bound exists; keep the actual-vs-proved-bound distinction explicit.
- Branch and commit: `506-s51-bal-pairmeter-boundary110-20270102` (this commit).
