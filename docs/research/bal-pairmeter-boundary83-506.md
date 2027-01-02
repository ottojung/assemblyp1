# BAL pair-meter boundary 83: three-pair complements reduce to singleton meters; on W route-A passes and delta-precision is fail-closed (split) (#506 M2, epsilon=1/20)

**Status (BOUNDARY-83).** Exact small checked step: on the whole BAL P=AC class (`P=AC`, `p=2`, `h=2w`, A/C-only, balanced, `r=f_{AC}=f_{CA}`, `t=w-r=f_{AA}=f_{CC}`) every 3-pair subset of `{AA,AC,CA,CC}` is the pointwise complement of a singleton and therefore reduces algebraically to that singleton meter (`cnt_{Q^c}=m-cnt_q`, `V_{Q^c}=V_q`, `f_{Q^c}=h-f_q`, `delta_{Q^c}=-delta_q`, `n_{Q^c}=2-n_q`). The 4-pair total is degenerate (`cnt=m`, `delta=0`). On the boundary80/81 union-fail witness `W_{1,066,548,1,064,973}` (`L=1000,m=998,h=2,133,096,w=1,066,548,r=1,064,973,t=1,575`) the route-A Lemma-CMB certificate is within budget for all four 3-pair complements, while the delta-precision Bernstein certificate is fail-closed for all four. Thus the 3-pair complement sets do not form an independent BAL pair-meter gap beyond the singleton meters already treated by boundary81/80; the remaining gap is not in 3-pair complements but in non-complement certificate/statistic choices. No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of common length L, the estimator receives neither h nor B, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. Only the M2 BAL pair-meter budget question below is in scope.

"BAL" here means the balanced-letter dominant-run single-letter-obstructed family in the XREP-RM sense ([bal-meter-506.md](bal-meter-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)): `P=AC`, `p=2`, `delta_A=delta_C=0`.

## 0. Question

[bal-pairmeter-boundary82-506.md](bal-pairmeter-boundary82-506.md) closed the four mixed start/end letter-collapsing 2-pair sets as signal-dead and recommended testing a mixed pair set that does NOT collapse to a single-letter count, e.g. a three-pair set such as `{AA,AC,CC}`. Since all 1-pair and 2-pair subsets of `{AA,AC,CA,CC}` are now treated (boundary80/81/82) and the 4-pair total is trivially degenerate on A/C-only words, the 3-pair subsets are the next concrete remaining pair-set gap. This note checks all four 3-pair complements. No closure claim.

## 1. Sources

- [bal-pairmeter-boundary82-506.md](bal-pairmeter-boundary82-506.md) (start/end collapse; recommendation).
- [bal-pairmeter-boundary81-506.md](bal-pairmeter-boundary81-506.md) (AA/CC/AA+CC obstruction on W).
- [bal-pairmeter-boundary80-506.md](bal-pairmeter-boundary80-506.md) (union-fail witness `W`).
- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) (Lemma CMB / route-A and delta-precision Bernstein shape).
- [bal-meter-506.md](bal-meter-506.md) (Lemma PM, BAL witness, delta definition).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock).

## 2. Setup

Use Lemma PM/CMB notation [imported]. Fix `P=AC`, `p=2`, so `n_{AA}=n_{CC}=0`, `n_{AC}=n_{CA}=1`. For a pair set `Q`, `f_Q := sum_{q in Q} f_q`, `n_Q := sum_{q in Q} n_q`, `delta_Q := p*f_Q - n_Q*h = sum_{q in Q} delta_q`.

Let `S` be any BAL P=AC word of length `h=2w` (A/C-only, balanced: `f_A=f_C=w`), with `r = f_{AC}=f_{CA}` and `t = f_{AA}=f_{CC}=w-r`, `0 <= r <= w-1`.

Name the four 3-pair complements

- `Q_{\\hat{CA}} := {AA,AC,CC}` (complement of `CA`),
- `Q_{\\hat{AC}} := {AA,CA,CC}` (complement of `AC`),
- `Q_{\\hat{CC}} := {AA,AC,CA}` (complement of `CC`),
- `Q_{\\hat{AA}} := {AC,CA,CC}` (complement of `AA`).

Write `B(h,L) := c_B*h^4/L` for the M2 budget and use the boundary81 certificate forms on A/C-only words: route-A precision `eps_A(Q)=f_Q/(3*h^2)`, delta-precision `eps_D(Q)=|delta_Q|/(3*h^2)`, and
`N(Q,W;eps,V2) := ln8192 * (2*(3*V2(Q)/m + V_Q(W))/eps^2 + 2*(|Q|*R^2+1)/(3*eps))`.

## 3. Complement reduction and witness split

**Proposition B83 (3-pair complement reduction; route-A/delta-precision split on W).** [algebraic identities + pointwise window-count identity + finite arithmetic on an explicit word]

Let `S` be any BAL P=AC word of length `h=2w`.

1. *4-pair degeneracy (whole class, A/C-only).* `cnt_{ALL4}(S,s,m)=m` for every start `s` and `m>=1`, `f_{ALL4}=h`, and `delta_{ALL4}=p*h-2*h=0`. The 4-pair set is signal-dead.

2. *3-pair complement identity (whole class).* For every singleton `q in {AA,AC,CA,CC}` and `Q^c = ALL4 \\ {q}`,
   `cnt_{Q^c}(S,s,m)=m-cnt_q(S,s,m)`,
   `V_{Q^c}(S)=V_q(S)`,
   `f_{Q^c}=h-f_q`,
   `n_{Q^c}=2-n_q`,
   `delta_{Q^c}=p*f_{Q^c}-n_{Q^c}*h = -delta_q`.
   In particular
   `f_{Q_{\\hat{CA}}}=f_{Q_{\\hat{AC}}}=w+t`, `delta_{Q_{\\hat{CA}}}=delta_{Q_{\\hat{AC}}}=2t`,
   `f_{Q_{\\hat{CC}}}=f_{Q_{\\hat{AA}}}=w+r`, `delta_{Q_{\\hat{CC}}}=delta_{Q_{\\hat{AA}}}=-2t`.

3. *Witness split on `W=W_{1,066,548,1,064,973}` (`L=1000,m=998,h=2,133,096,r=1,064,973,t=1,575`).* For all four 3-pair complements the route-A certificate is within budget and the delta-precision certificate is fail-closed:
   - `Q_{\\hat{CA}}={AA,AC,CC}` (`f=1,068,123`, `delta=3150`, `V2=1.0938656134488238`, `V=V_{CA}(W)`): `N_A/B = 2.700167195674858e-05`, `N_D/B = 3.104549326309636`.
   - `Q_{\\hat{AC}}={AA,CA,CC}` (`f=1,068,123`, `delta=3150`, `V2=1.0938656134488238`, `V=V_{AC}(W)`): `N_A/B = 2.700341796578984e-05`, `N_D/B = 3.104750082023273`.
   - `Q_{\\hat{CC}}={AA,AC,CA}` (`f=2,131,521`, `delta=-3150`, `V2=1.0938656134488238`, `V=V_{CC}(W)`): `N_A/B = 7.253736345707895e-06`, `N_D/B = 3.321196991243578`.
   - `Q_{\\hat{AA}}={AC,CA,CC}` (`f=2,131,521`, `delta=-3150`, `V2=1.0938656134488238`, `V=V_{AA}(W)`): `N_A/B = 7.253736345483888e-06`, `N_D/B = 3.321196991141009`.

4. *Boundary consequence (structural, no closure).* The 3-pair complements do not form an independent pair-meter gap: their window statistics are pointwise complements of singleton statistics (same spatial variance), and on `W` their delta-precision Bernstein form fails for the same magnitude reason as the corresponding singleton/AC-CA delta (`|delta|=2t`) while route-A is non-fail-closed because `f_{Q^c}` is macroscopically large (`w+t` or `w+r`). This is a certificate-form split on an explicit witness, not a closure of any class.

*Proof.* (1) On an A/C-only word every cyclic adjacent pair is one of `AA,AC,CA,CC`, so the window count is identically `m`; `f_{ALL4}=h`, `n_{ALL4}=2`, `delta_{ALL4}=2h-2h=0`. (2) Pointwise complement in every length-`m` window gives `cnt_{Q^c}=m-cnt_q` and hence equal variance; the count/delta identities are linear in the pair set. The specializations use `f_AA=f_CC=t`, `f_AC=f_CA=r`, `h=2w`. (3) Finite arithmetic and direct window-count evaluation on the explicit word `W` (verifier block C). (4) is the immediate reading of (2)-(3): complement reduction removes the spatial degree of freedom, and the displayed ratios show route-A pass / delta-precision fail on `W`. QED.

## 4. What this does not show

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No lower bound or impossibility for any statistic or algorithm beyond the named certificate forms on the named witness.
- No whole-class route-A certification claim for 3-pair complements (the route-A pass is reported only on `W` here; a whole-class route-A statement would need a separate budget argument).
- No claim that delta-precision fails for 3-pair complements on every BAL word; only the explicit witness `W` is certified here.
- No claim about non-pair statistics, other concentration inequalities, different channels, non-A/C-only words, `P != AC`, larger alphabets, `L=2`, or other noise rates.
- No Lean proof.

## 5. Verifier

[verify_506_bal_pairmeter_boundary83.py](verify_506_bal_pairmeter_boundary83.py) (stdlib, `python3 -I`). It checks: [A] constants; [B] whole-word 4-pair degeneracy and 3-pair complement identities (f/n/delta and pointwise window complement) on representative BAL words; [C] direct window variances, V2 values, and route-A/delta-precision ratios on `W` for all four 3-pair complements and reference singletons/pairs; [D] small exhaustive balanced A/C gap-vector family (pointwise complement and delta identities); [E] route-A<budget / delta-precision>budget split on `W` and the large-`f_Q`/small-`delta` precision reason; [L] local links and the no-closure marker.

## 6. Ledger

- Question: pick one concrete remaining BAL pair-meter gap/boundary not yet certified on optimal-noisy (boundary82 left 3-pair non-collapsing mixed pair sets such as `{AA,AC,CC}` unchecked); give an exact certified subclass or fail-closed obstruction with explicit witness/constants (#506 M2).
- Result: on the whole BAL P=AC class the 4-pair set is degenerate and every 3-pair set is the pointwise complement of a singleton (`cnt_{Q^c}=m-cnt_q`, `V_{Q^c}=V_q`, `delta_{Q^c}=-delta_q`, `f_{Q^c}=h-f_q`). On the boundary80/81 witness `W_{1,066,548,1,064,973}` all four 3-pair complements have route-A ratio `<7.3e-6` (within budget) but delta-precision ratio in `[3.104549326309636, 3.321196991243578]` (fail-closed); the split is explained by large `f_{Q^c}` (`w+t` or `w+r`) versus small `|delta_{Q^c}|=2t`. This is a structural reduction plus an explicit witness certificate-form split, not an independent new gap.
- Epistemic class: algebraic/pointwise identity on the whole stated class, with direct window-count and finite arithmetic on an explicit witness.
- Assumptions: scope lock of #506 M2; imported Lemma PM/CMB identities and BAL P=AC exhaustion.
- Evidence: this note, `python3 -I docs/research/verify_506_bal_pairmeter_boundary83.py`.
- Failed approaches: none new; this is a structural reduction/split packet over the 3-pair complement sets named as the next gap by boundary82.
- Recommended next packet: since all 1/2/3/4-pair subsets of `{AA,AC,CA,CC}` are now either degenerate/collapsing, singleton/combined-obstructed on W, or singleton-complement-reducible with the displayed split, move to a non-pair-indicator statistic (or a non-Bernstein certificate form) on the same `W`/BAL P=AC obstruction class and give either an exact certified subclass or an explicit fail-closed obstruction with constants; do not claim closure.
- Branch and commit: branch `506-s51-bal-pairmeter-boundary83-20270102`, commit `research: BAL pair-meter boundary83 (#506 M2)`.
