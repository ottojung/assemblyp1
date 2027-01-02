# BAL pair-meter boundary 79: exact balanced-placement combined AC+CA route-D boundary at the h=2,133,096 comparison point, with explicit fail-closed witness at r=1,064,973 (#506 M2, epsilon=1/20)

**Status (BOUNDARY-79).** Exact small checked step: at the boundary31/32 comparison instance `L=1000`, `m=998`, `h=2,133,096=2w` (`w=1,066,548`), the boundary76 ADJACENT-MAX formula gives the exact balanced-placement maximum `V_balmax(h,m,r)` for the combined `AC+CA` route-D variance over the whole fixed-`(h,r)` BAL P=AC class. The resulting exact combined criterion (Proposition COMBINED-BAL-CERT, boundary75/76) certifies `1<=r<=1,064,972` (`t=w-r >= 1,576`) and is fail-closed at `r=1,064,973` (`t=1,575`) with explicit balanced adjacent-long-gap witness `W_{w,1064973}` (gap vector `(T,T,1,...,1)`, `T=t+1=1,576`). This turns the V_union sufficient bound of boundary78 at the same point into an exact combined-channel boundary with an explicit balanced-word witness; the pass/fail r-threshold is the same as boundary78's V_union bound at this instance, while the ratio/variance values are exact here. No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of common length L, the estimator receives neither h nor B, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. Only the M2 BAL pair-meter budget question below is in scope.

"BAL" here means the balanced-letter dominant-run single-letter-obstructed family in the XREP-RM sense ([bal-meter-506.md](bal-meter-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)): `P=AC`, `p=2`, `delta_A=delta_C=0`.

## 0. Question

[bal-pairmeter-boundary78-506.md](bal-pairmeter-boundary78-506.md) gave the full fixed-`(h,r)` scan at `h=2,133,096` for the exact singleton placement-uniform criterion and for the V_union combined sufficient criterion, and found the V_union bound fails at `r=1,064,973` (`t=1,575`) but noted that this V_union failure is a bound failure only, not an explicit balanced-word fail-closed witness for the exact combined certificate. Its recommended next packet was to derive the exact balanced-placement maximum for `V_trans` at `h=2,133,096` (analogous to boundary75/76) to turn the V_union bound failure into an exact combined-channel boundary.

[bal-pairmeter-boundary76-506.md](bal-pairmeter-boundary76-506.md) already proved the general adjacent-offset maximum (Lemma ADJACENT-MAX, no parameter region): for every balanced extreme gap vector `g^(a)` the ordered-arc sum is maximized at the adjacent endpoint, with exact formula `S_adj(h,m,r)=H(Lr)+2*sum_{j=0}^{Lr}(m-T-j)_+ + sum_{j=0}^{Lr-1}(j+1)*(m-2*T-j)_+`, `Lr=2r-2`, `T=w-r+1`, `H(x)=sum_{k=1}^{x}(x-k+1)*(m-k)_+`. This note instantiates that exact formula at `h=2,133,096` and gives the corresponding exact combined-channel fail-closed boundary and witness. No closure claim.

## 1. Sources

- [bal-pairmeter-boundary76-506.md](bal-pairmeter-boundary76-506.md) (Lemma ADJACENT-MAX, exact `S_adj` formula, exact combined criterion; proved generally).
- [bal-pairmeter-boundary75-506.md](bal-pairmeter-boundary75-506.md) (balanced two-simplex extreme structure and Proposition COMBINED-BAL-CERT form).
- [bal-pairmeter-boundary74-506.md](bal-pairmeter-boundary74-506.md) (V_union sufficient bound and transition-count identity).
- [bal-pairmeter-boundary78-506.md](bal-pairmeter-boundary78-506.md) (V_union scan at `h=2,133,096`; the bound-failure gap this note closes).
- [bal-pairmeter-boundary30-506.md](bal-pairmeter-boundary30-506.md), [bal-pairmeter-boundary31-506.md](bal-pairmeter-boundary31-506.md), [bal-pairmeter-boundary32-506.md](bal-pairmeter-boundary32-506.md) (route-D domain and BAL P=AC exhaustion).
- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) (Lemma CMB / combined budget).
- [bal-meter-506.md](bal-meter-506.md) (Lemma PM, BAL witness).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock).

## 2. Setup

Use Lemma PM/CMB notation [imported]. Fix `P=AC`, `p=2`, `rho = 3307/3136`, `R = 59/56`, `c_B = 1/52500`, `ln8192 := ln(8192)`, `L = 1000`, `m = p*floor((L-1)/p) = 998`, `h = 2,133,096 = 2*w`, `w = 1,066,548`. The budget is `B(h,L) := c_B*h^4/L`.

By Lemma BAL-PAC-EXH [imported, boundary32], every BAL P=AC word `S` of length `h` is A/C-only with `f_AA=f_CC=t`, `f_AC=f_CA=r=w-t` for some `0 <= t <= w-1`; for `1<=r<=w-1` the combined AC+CA route-D applies (`delta_Q = -4t != 0`, `V_{AC+CA}=V_{AA+CC}=V_trans`).

For a fixed-`(h,r)` balanced placement, boundary75/76 identify the exact balanced-placement maximum of the ordered-arc sum as `S_adj(h,m,r)` (adjacent long gaps, offset `d=1` / endpoint `a=0`), with

`S_adj(h,m,r) = H(2r-2) + 2*sum_{j=0}^{2r-2}(m-T-j)_+ + sum_{j=0}^{2r-3}(j+1)*(m-2*T-j)_+`,

`H(x) := sum_{k=1}^{min(x,m-1)} (x-k+1)*(m-k)`, `T := t+1 = w-r+1`,

and

`V_balmax(h,m,r) := 2r/(h*m) + 2*S_adj(h,m,r)/(h*m^2) - (2r)^2/h^2`.

Define the exact combined route-D Bernstein count (Lemma CMB, route D, `eps_comb := 4*t/(3*h^2)`)

`N_comb_bal(h,L,r) := ln8192 * (2*(3*V2_comb/m + V_balmax(h,m,r))/eps_comb^2 + 2*(2*R^2+1)/(3*eps_comb))`,

with `V2_comb := V2({AC,CA}) = V2({AA,CC}) = 1.1130441254945858...` [imported, boundary30].

The adjacent-long-gap balanced witness is the word `W_{w,r}` with gap vector `(T,T,1,...,1)` of length `2r` (two adjacent long gaps of size `T`, remaining `2r-2` unit gaps), which is BAL with pair counts `f_AA=f_CC=t`, `f_AC=f_CA=r`.

## 3. Exact combined balanced-placement boundary at h=2,133,096

**Proposition B79 (exact combined balanced-placement scan and fail-closed witness at h=2,133,096).** [finite arithmetic + imported boundary76 ADJACENT-MAX and boundary75/76 Proposition COMBINED-BAL-CERT]

At `L=1000,m=998,h=2,133,096,w=1,066,548`:

1. *Exact combined criterion (exact over BAL placements).* By boundary76 Lemma ADJACENT-MAX and boundary75/76 Proposition COMBINED-BAL-CERT(1), the whole fixed-`(h,r)` BAL P=AC class is certified by the combined `AC+CA` route-D Bernstein certificate using its exact `V_trans` iff `N_comb_bal(h,L,r) <= B(h,L)`. The full scan over `r=1..w-1` gives:
   - pass exactly for `1 <= r <= 1,064,972` (equivalently `1,576 <= t <= 1,066,547`);
   - maximum pass ratio `0.9995601004414018` at `r=1,064,972`, `t=1,576`, `T=1,577`, `S_adj = 1,059,487,363,830`, `V_balmax = 0.0013190578723042412`;
   - first fail at `r=1,064,973`, `t=1,575`, `T=1,576`, `S_adj = 1,059,488,358,836`, `V_balmax = 0.001318123038045682`, ratio `1.0006292214523622 > 1`.

2. *Explicit fail-closed balanced witness at the first failing r.* The adjacent-long-gap word `W_{1,066,548,1,064,973}` has gap vector `(1576,1576,1,...,1)` (length `2,129,946`, with `2,129,944` unit gaps), pair counts `f_AA=f_CC=1,575`, `f_AC=f_CA=1,064,973`, and exact `V_trans(W_{1,066,548,1,064,973}) = V_balmax(2,133,096,998,1,064,973) = 0.001318123038045682` (by boundary76 ADJACENT-MAX attainment). Therefore its exact combined `AC+CA` route-D Bernstein certificate ratio is `1.0006292214523622 > 1`, and it is fail-closed for that certificate form.

3. *Relation to boundary78's V_union bound.* Boundary78's V_union sufficient scan gave the same threshold (`pass 1<=r<=1,064,972`, first V_union-bound fail `r=1,064,973`) but with slightly looser ratios (`0.9996604516087018` / `1.0007297000901698`) and no explicit balanced-word fail-closed witness at the V_union failure. The exact balanced maximum confirms the same r-threshold and supplies the missing exact-boundary/witness status: the first exact-combined failure is also `r=1,064,973`, witnessed by `W_{1,066,548,1,064,973}`.

4. *Context (imported).* The parametric boundary30 combined class-level threshold was empty at this point (`t_star_combD = 1,574,312 > w-1`), while boundary78's singleton exact criterion certifies `1<=r<=1,063,635` and fails at `r=1,063,636`.

*Proof.* (1) is a finite scan of the explicit `S_adj`/`V_balmax`/`N_comb_bal` formulas over `r=1..w-1` (verifier block C), with the exactness/attainment imported from boundary76 Lemma ADJACENT-MAX and Proposition COMBINED-BAL-CERT. (2) is the adjacent-gap witness realization plus direct window-count verification of `V_trans` on the constructed word (verifier block D). (3),(4) are comparisons with cited boundary78/30/73 values. QED.

## 4. What this does not show

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No lower bound or impossibility for any statistic or algorithm; "fail-closed" is only for the exact combined `AC+CA` route-D Bernstein certificate form at the displayed witness.
- The singleton exact criterion is stricter at this point (`r<=1,063,635`); this note does not combine singleton and combined certificates into a larger certified class beyond taking their union as separate certified subclasses.
- No claim about other channels, non-pair statistics, below-floor small-`t` impossibility, other noise rates, `L=2`, larger alphabets, different run words `P != AC`, or other `h` except the general per-instance criteria.
- No uniform-in-`h` theorem beyond the cited finite scans/points.
- No Lean proof.

## 5. Verifier

[verify_506_bal_pairmeter_boundary79.py](verify_506_bal_pairmeter_boundary79.py) (stdlib, `python3 -I`). It checks: [A] constants and finite channel `V2` (`V2({AC,CA})=V2({AA,CC})=1.1130441254945858...`); [B] small-model checks of the `S_adj` formula against direct gap-sum computation, adjacency maximality over balanced extreme offsets, and direct word/window-count `V_trans` for adjacent balanced witnesses; [C] the full exact combined balanced scan at `h=2,133,096` (pass `1<=r<=1,064,972`, max pass ratio `0.9995601004414018` at `r=1,064,972`, first fail `r=1,064,973` ratio `1.0006292214523622`) and sampled context points including the boundary78 V_union comparison values; [D] explicit adjacent-long-gap witness at `r=1,064,973` (`W_{1,066,548,1,064,973}` pair counts and exact `V_trans=V_balmax`, ratio `>1`); [L] local links and the no-closure marker.

## 6. Ledger

- Question: pick one concrete remaining BAL pair-meter gap/boundary not yet certified on optimal-noisy (boundary78 left the exact balanced-placement maximum for `V_trans` at `h=2,133,096` open, with V_union only a sufficient bound and no explicit balanced fail-closed witness at the V_union failure); give an exact certified subclass or fail-closed obstruction with explicit witness/constants (#506 M2).
- Result: at `L=1000,m=998,h=2,133,096` the exact balanced-placement combined `AC+CA` route-D criterion (boundary76 ADJACENT-MAX + COMBINED-BAL-CERT) certifies the whole fixed-`(h,r)` BAL P=AC class exactly for `1<=r<=1,064,972` (`t>=1,576`) and is fail-closed at `r=1,064,973` (`t=1,575`, ratio `1.0006292214523622`) with explicit balanced adjacent-long-gap witness `W_{1,066,548,1,064,973}` (`V_trans=V_balmax=0.001318123038045682`). The r-threshold matches boundary78's V_union bound but the status is upgraded from sufficient-bound-only to exact combined boundary with explicit witness.
- Epistemic class: exact algebraic criterion (boundary75/76) instantiated by finite arithmetic/full scan and cited witness identities, plus direct window-count verification on the explicit witness.
- Assumptions: scope lock of #506 M2; imported Lemma ADJACENT-MAX / Proposition COMBINED-BAL-CERT (boundary75/76), Lemma PM/CMB route-D machinery, and BAL P=AC exhaustion.
- Evidence: this note, `python3 -I docs/research/verify_506_bal_pairmeter_boundary79.py`.
- Failed approaches: none new; boundary78's V_union bound gave the same threshold but was only sufficient and lacked an explicit balanced fail-closed witness.
- Recommended next packet: combine the exact singleton and exact combined certified subclasses into an explicit per-r union certificate map at `h=2,133,096` (or another comparison point), or move to a non-pair-indicator statistic / different channel on a below-floor BAL instance where both exact pair-meter channels fail.
- Branch and commit: branch `506-s51-bal-pairmeter-boundary79-20270102`, commit `research: BAL pair-meter boundary79 (#506 M2)`.
