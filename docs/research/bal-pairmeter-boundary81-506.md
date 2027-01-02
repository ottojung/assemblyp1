# BAL pair-meter boundary 81: complementary AA/CC route-A and delta-precision certificates fail-closed on the boundary80 union-fail witness (#506 M2, epsilon=1/20)

**Status (BOUNDARY-81).** Exact small checked step: at the boundary80 union-fail witness `W_{1,066,548,1,064,973}` (`L=1000`, `m=998`, `h=2,133,096=2w`, `r=1,064,973`, `t=1,575`, gap vector `(1576,1576,1,...,1)`) the remaining natural complementary-pair certificate forms on `{AA,CC}` also fail the route-A / delta-precision Bernstein budget. The route-A Lemma-CMB certificates (precision `f_Q/(3*h^2)`) fail with ratios `13.472216351758576` (`AA`), `13.472216351758513` (`CC`), `4.002516673094611` (`AA+CC`). The delta-precision Bernstein certificates (same shape, precision `|delta_Q|/(3*h^2)`) fail with ratios `3.3680541575833445` (`AA`), `3.368054157583329` (`CC`), `1.0006292214142067` (`AA+CC`, direct `V_{AA+CC}`; formula `V_balmax` gives `1.0006292214523622`, identical to `AC+CA` by the A/C-only complement). Together with boundary80 (which fails `AC`, `CA`, `AC+CA` on the same witness), all six natural singleton/pair-combination route-A or delta-precision Bernstein certificate forms on the BAL P=AC pair alphabet `{AA,AC,CA,CC}` are fail-closed on `W_{1,066,548,1,064,973}`. No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of common length L, the estimator receives neither h nor B, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. Only the M2 BAL pair-meter budget question below is in scope.

"BAL" here means the balanced-letter dominant-run single-letter-obstructed family in the XREP-RM sense ([bal-meter-506.md](bal-meter-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)): `P=AC`, `p=2`, `delta_A=delta_C=0`.

## 0. Question

[bal-pairmeter-boundary80-506.md](bal-pairmeter-boundary80-506.md) gave the per-r union map of the two exact pair-meter route-D certificate forms (singleton AC/CA uniform and combined AC+CA balanced) and a common fail-closed witness `W_{1,066,548,1,064,973}` at the first union-fail point `r=1,064,973`. It checked only the run-word pairs `AC,CA,AC+CA`. The remaining small gap is to check the complementary natural pair-meter certificate forms on the same explicit witness: singleton `AA`, singleton `CC`, and combined `AA+CC`, under both the route-A Lemma-CMB precision and the delta-precision Bernstein shape. No closure claim.

## 1. Sources

- [bal-pairmeter-boundary80-506.md](bal-pairmeter-boundary80-506.md) (union map and common witness `W`).
- [bal-pairmeter-boundary79-506.md](bal-pairmeter-boundary79-506.md) (exact combined balanced formula / `V_balmax`).
- [bal-pairmeter-boundary78-506.md](bal-pairmeter-boundary78-506.md) (exact singleton scan).
- [bal-pairmeter-boundary76-506.md](bal-pairmeter-boundary76-506.md) (Lemma ADJACENT-MAX / exact `S_adj` formula).
- [bal-pairmeter-boundary73-506.md](bal-pairmeter-boundary73-506.md) (Lemma PLACEMENT-MAX).
- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) (Lemma CMB / route-A precision and Bernstein shape).
- [bal-meter-506.md](bal-meter-506.md) (Lemma PM, BAL witness).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock).

## 2. Setup

Use Lemma PM/CMB notation [imported]. Fix `P=AC`, `p=2`, `rho = 3307/3136`, `R = 59/56`, `c_B = 1/52500`, `ln8192 := ln(8192)`, `L = 1000`, `m = p*floor((L-1)/p) = 998`, `h = 2,133,096 = 2*w`, `w = 1,066,548`, `r = 1,064,973`, `t = w-r = 1,575`, `T=t+1=1,576`. Budget `B(h,L) := c_B*h^4/L`.

For the witness `W = W_{w,r}` (gap vector `(T,T,1,...,1)`, boundary79/80), the pair counts are `f_AA=f_CC=t`, `f_AC=f_CA=r` and the deltas are `delta_AA=delta_CC=p*t=2*t`, `delta_AC=delta_CA=p*r-h=-2*t`, `delta_{AA+CC}=4*t`, `delta_{AC+CA}=-4*t`.

For a pair set `Q` with spatial variance `V_Q(W) = Var_s(cnt_Q(W,s,m)/m)` and channel second moment `V2(Q)`, define two Bernstein certificate forms on this A/C-only word:

- *Route-A (Lemma CMB):* precision `eps_A(Q)=f_Q/(3*h^2)`,
  `N_A(Q,W) := ln8192 * (2*(3*V2(Q)/m + V_Q(W))/eps_A(Q)^2 + 2*(|Q|*R^2+1)/(3*eps_A(Q)))`.
- *Delta-precision (same Bernstein shape):* precision `eps_D(Q)=|delta_Q|/(3*h^2)`,
  `N_D(Q,W) := ln8192 * (2*(3*V2(Q)/m + V_Q(W))/eps_D(Q)^2 + 2*(|Q|*R^2+1)/(3*eps_D(Q)))`.

For pairs not in the run word (`n_q=0`, here `AA,CC`) one has `delta_q=p*f_q=2*f_q`, so the delta-precision form is the stronger (larger-epsilon) of the two; for pairs in the run word (`AC,CA`) it is the boundary80 route-D form.

## 3. Complementary-pair obstruction on W

**Proposition B81 (AA/CC route-A and delta-precision fail-closed on W).** [finite arithmetic + direct window-count on an explicit word + imported CMB/Bernstein shape]

At `L=1000,m=998,h=2,133,096,r=1,064,973`, for `W=W_{1,066,548,1,064,973}`:

1. *Direct variances on W.* `V_AA(W)=0.0005818635189864377`, `V_CC(W)=0.0005818635189864188`, `V_AC(W)=0.00032964796000551467`, `V_CA(W)=0.00032941402867002847`, `V_{AA+CC}(W)=V_{AC+CA}(W)=0.0013181230378678387` (direct window count; within `1.8e-13` of the boundary79 formula `V_balmax=0.001318123038045682`).

2. *Route-A certificates fail (all complementary forms).* `N_A({AA},W)/B = 13.472216351758576`, `N_A({CC},W)/B = 13.472216351758513`, `N_A({AA,CC},W)/B = 4.002516673094611`.

3. *Delta-precision certificates fail (all complementary forms).* `N_D({AA},W)/B = 3.3680541575833445`, `N_D({CC},W)/B = 3.368054157583329`, `N_D({AA,CC},W)/B = 1.0006292214142067` (direct `V_{AA+CC}`; `1.0006292214523622` using `V_balmax`).

4. *Complement identity (A/C-only).*. On every A/C-only cyclic word, `G_{AA+CC}+G_{AC+CA}=1` pointwise, hence `V_{AA+CC}=V_{AC+CA}` and (since `V2({AA,CC})=V2({AC,CA})` and `|delta_{AA+CC}|=|delta_{AC+CA}|`) the AA+CC delta-precision certificate is algebraically identical to the AC+CA delta-precision certificate. In particular it fails on W exactly as boundary80's combined AC+CA certificate fails.

5. *All six natural singleton/pair-combination forms on {AA,AC,CA,CC} fail on W.* Combining (2)-(4) with boundary80's `N_D({AC},W)/B = 3.1516072483630873`, `N_D({CA},W)/B = 3.1514064926494423`, `N_D({AC,CA},W)/B = 1.0006292214523622`, every singleton and same-role pair-combination route-A or delta-precision Bernstein certificate on `{AA,AC,CA,CC}` has ratio `> 1` on `W`.

*Proof.* (1) is direct window-count evaluation on the explicit word. (2)-(3) are finite evaluation of the displayed Bernstein formulas with the displayed `V2` constants (`V2({AA})=V2({CC})=V2({AC})=V2({CA})=rho^2`, `V2({AA,CC})=V2({AC,CA})=1.1130441254945858`). (4) is the pointwise complement on an A/C-only word (`AA+AC+CA+CC` is every cyclic adjacent pair) plus equality of the two channel/ delta parameters. (5) is (2)-(4) together with boundary80. QED.

## 4. What this does not show

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No lower bound or impossibility for any statistic or algorithm; "fail-closed" is only for these six explicit route-A / delta-precision Bernstein certificate forms on this explicit witness.
- No claim about mixed pair sets beyond those listed (e.g. `{AA,AC}`), other window choices, other concentration inequalities, non-pair statistics, or different channels.
- No claim about other words in the `r=1,064,973` class except this witness; no uniform-in-`h` theorem.
- No claim about below-floor small-`t` regions, other noise rates, `L=2`, larger alphabets, different run words `P != AC`, or other `h`.
- No Lean proof.

## 5. Verifier

[verify_506_bal_pairmeter_boundary81.py](verify_506_bal_pairmeter_boundary81.py) (stdlib, `python3 -I`). It checks: [A] constants and finite channel `V2` values; [B] explicit `W_{1,066,548,1,064,973}` pair counts and deltas; [C] direct window-count variances, route-A ratios, delta-precision ratios, the AA+CC/AC+CA complement identity, the formula-value cross-check, and the boundary80 AC/CA/AC+CA reference ratios; [D] a sanity check that at the combined-certified point `r=1,064,972` the AA/CC route-A forms still fail while AC+CA delta-precision passes; [L] local links and the no-closure marker.

## 6. Ledger

- Question: pick one concrete remaining BAL pair-meter gap/boundary not yet certified on optimal-noisy (boundary80 left the complementary AA/CC natural pair-meter certificate forms unchecked on the union-fail witness); give an exact certified subclass or fail-closed obstruction with explicit witness/constants (#506 M2).
- Result: on the boundary80 union-fail witness `W_{1,066,548,1,064,973}` (`h=2,133,096,r=1,064,973,t=1,575`) the complementary route-A certificates fail with ratios `AA 13.472216351758576`, `CC 13.472216351758513`, `AA+CC 4.002516673094611`, and the delta-precision certificates fail with ratios `AA 3.3680541575833445`, `CC 3.368054157583329`, `AA+CC 1.0006292214142067` (formula `1.0006292214523622`, identical to `AC+CA` by A/C-only complement); together with boundary80 all six natural singleton/pair-combination route-A or delta-precision Bernstein certificate forms on `{AA,AC,CA,CC}` fail on `W`.
- Epistemic class: direct window-count verification on an explicit word plus finite arithmetic evaluation of imported Bernstein certificate formulas.
- Assumptions: scope lock of #506 M2; imported boundary79/80 witness and formula values, Lemma PM/CMB route-A/delta Bernstein shape, and BAL P=AC exhaustion.
- Evidence: this note, `python3 -I docs/research/verify_506_bal_pairmeter_boundary81.py`.
- Failed approaches: none new; this is a complementary-form obstruction packet over the boundary80 witness.
- Recommended next packet: on the same union-fail witness/class (`r>=1,064,973`), test a non-pair-indicator statistic or a different certificate form not reducible to these six pair-indicator Bernstein forms, and give either an exact certified subclass or an explicit fail-closed obstruction with constants; do not claim closure.
- Branch and commit: branch `506-s51-bal-pairmeter-boundary81-20270102`, commit `research: BAL pair-meter boundary81 (#506 M2)`.
