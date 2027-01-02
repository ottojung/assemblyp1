# BAL pair-meter boundary 80: exact per-r union map for the two exact pair-meter route-D certificates at h=2,133,096, with a common balanced fail-closed witness at the union boundary r=1,064,973 (#506 M2, epsilon=1/20)

**Status (BOUNDARY-80).** Exact small checked step: at the boundary31/32 comparison instance `L=1000`, `m=998`, `h=2,133,096=2w` (`w=1,066,548`), the boundary78 singleton exact placement-uniform route-D certificate and the boundary79 exact balanced-placement combined `AC+CA` route-D certificate give an explicit per-r union map on the fixed-`(h,r)` BAL P=AC class: singleton certifies `1<=r<=1,063,635`, combined certifies `1<=r<=1,064,972`, hence the union of these two exact pair-meter certificate forms certifies `1<=r<=1,064,972` and is empty (both fail) for `1,064,973 <= r <= w-1`. At the first union-fail point `r=1,064,973` (`t=1,575`), the explicit balanced adjacent-long-gap word `W_{1,066,548,1,064,973}` (gap vector `(1576,1576,1,...,1)`) is a common fail-closed witness: it fails the combined `AC+CA` certificate (ratio `1.0006292214523622`, boundary79) and also fails the singleton-`AC` and singleton-`CA` certificates (ratios `3.1516072483630873` and `3.1514064926494423`, using its own window-count variances). No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of common length L, the estimator receives neither h nor B, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. Only the M2 BAL pair-meter budget question below is in scope.

"BAL" here means the balanced-letter dominant-run single-letter-obstructed family in the XREP-RM sense ([bal-meter-506.md](bal-meter-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)): `P=AC`, `p=2`, `delta_A=delta_C=0`.

## 0. Question

[bal-pairmeter-boundary78-506.md](bal-pairmeter-boundary78-506.md) gave the exact singleton placement-uniform route-D scan at `h=2,133,096` (certifies `r<=1,063,635`, fail-closed at `r=1,063,636` with witnesses `T_{w,r}, S_{w,r}`) and the V_union combined sufficient scan. [bal-pairmeter-boundary79-506.md](bal-pairmeter-boundary79-506.md) upgraded the combined side to the exact balanced-placement boundary (certifies `r<=1,064,972`, fail-closed at `r=1,064,973` with witness `W_{w,r}`). The remaining small gap is to state the resulting per-r union status of these two exact pair-meter certificate forms and to give an explicit common witness at the first point where the union fails. No closure claim.

## 1. Sources

- [bal-pairmeter-boundary79-506.md](bal-pairmeter-boundary79-506.md) (exact combined balanced-placement boundary and witness `W_{w,r}`).
- [bal-pairmeter-boundary78-506.md](bal-pairmeter-boundary78-506.md) (exact singleton placement-uniform scan and witnesses `T_{w,r}, S_{w,r}`).
- [bal-pairmeter-boundary76-506.md](bal-pairmeter-boundary76-506.md) (Lemma ADJACENT-MAX / exact `S_adj` formula).
- [bal-pairmeter-boundary73-506.md](bal-pairmeter-boundary73-506.md) (Lemma PLACEMENT-MAX / Proposition UNIFORM-PLACEMENT-CERT).
- [bal-pairmeter-boundary30-506.md](bal-pairmeter-boundary30-506.md), [bal-pairmeter-boundary31-506.md](bal-pairmeter-boundary31-506.md), [bal-pairmeter-boundary32-506.md](bal-pairmeter-boundary32-506.md) (route-D domain and BAL P=AC exhaustion).
- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) (Lemma CMB / combined budget).
- [bal-meter-506.md](bal-meter-506.md) (Lemma PM, BAL witness).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock).

## 2. Setup

Use Lemma PM/CMB notation [imported]. Fix `P=AC`, `p=2`, `rho = 3307/3136`, `R = 59/56`, `c_B = 1/52500`, `ln8192 := ln(8192)`, `L = 1000`, `m = p*floor((L-1)/p) = 998`, `h = 2,133,096 = 2*w`, `w = 1,066,548`. The budget is `B(h,L) := c_B*h^4/L`.

By Lemma BAL-PAC-EXH [imported, boundary32], every BAL P=AC word `S` of length `h` is A/C-only with `f_AA=f_CC=t`, `f_AC=f_CA=r=w-t` for some `0 <= t <= w-1`; for `1<=r<=w-1` the singleton AC/CA route-D and combined AC+CA route-D apply.

Singleton uniform criterion (boundary73/78): `V_max(h,m,r)` is the exact placement-uniform maximum of `V_AC=V_CA` over the fixed-`(h,r)` class, `eps_AC := 2*t/(3*h^2)`,
`N_uniform(h,L,r) := ln8192 * (2*(3*rho^2/m + V_max(h,m,r))/eps_AC^2 + 2*(R^2+1)/(3*eps_AC))`.

Combined exact balanced criterion (boundary76/79): `V_balmax(h,m,r)` is the exact balanced-placement maximum of `V_trans = V_{AC+CA}=V_{AA+CC}` over the fixed-`(h,r)` class, `eps_comb := 4*t/(3*h^2)`, `V2_comb = 1.1130441254945858...`,
`N_comb_bal(h,L,r) := ln8192 * (2*(3*V2_comb/m + V_balmax(h,m,r))/eps_comb^2 + 2*(2*R^2+1)/(3*eps_comb))`.

For a specific balanced word `S`, the singleton-`AC` and singleton-`CA` route-D Bernstein certificates use its actual variances `V_AC(S), V_CA(S)`:
`N_AC(S) := ln8192 * (2*(3*rho^2/m + V_AC(S))/eps_AC^2 + 2*(R^2+1)/(3*eps_AC))`, and similarly `N_CA(S)`.

The adjacent-long-gap witness is `W_{w,r}` with gap vector `(T,T,1,...,1)`, `T=t+1=w-r+1` (boundary79).

## 3. Union map and common fail-closed witness

**Proposition B80 (union map and common witness at h=2,133,096).** [finite arithmetic + imported boundary73/76/78/79]

At `L=1000,m=998,h=2,133,096,w=1,066,548`:

1. *Exact singleton class certificate.* `N_uniform(h,L,r) <= B(h,L)` iff `1 <= r <= 1,063,635` (`2,913 <= t <= 1,066,547`); the first fail is `r=1,063,636` (`t=2,912`) with ratio `1.0003028123700946` (boundary78).

2. *Exact combined balanced class certificate.* `N_comb_bal(h,L,r) <= B(h,L)` iff `1 <= r <= 1,064,972` (`1,576 <= t <= 1,066,547`); the first fail is `r=1,064,973` (`t=1,575`) with ratio `1.0006292214523622` (boundary79).

3. *Union map.* Therefore the union of these two exact pair-meter route-D certificate forms certifies the whole fixed-`(h,r)` BAL P=AC class for `1 <= r <= 1,064,972` (by singleton for `r<=1,063,635`, by combined for `1,063,636<=r<=1,064,972`, by both for `r<=1,063,635`). For `1,064,973 <= r <= w-1` both certificate forms fail (the singleton class certificate fails since it already fails at `r=1,063,636`, and the combined balanced class certificate fails by (2)).

4. *Common explicit fail-closed witness at the union boundary.* At `r=1,064,973`, `t=1,575`, `T=1,576`, the word `W_{1,066,548,1,064,973}` (gap vector `(1576,1576,1,...,1)`, pair counts `f_AA=f_CC=1,575`, `f_AC=f_CA=1,064,973`) has
   - `V_trans(W) = V_balmax(h,m,r) = 0.001318123038045682`, `N_comb_bal` ratio `1.0006292214523622 > 1` (boundary79, combined fail);
   - `V_AC(W) = 0.00032964796000551467`, singleton-`AC` ratio `3.1516072483630873 > 1`;
   - `V_CA(W) = 0.00032941402867002847`, singleton-`CA` ratio `3.1514064926494423 > 1`.
   Hence `W_{1,066,548,1,064,973}` is an explicit balanced word that fails both exact pair-meter route-D certificate forms at the first union-fail point.

*Proof.* (1),(2) are imported from boundary78/79 (full scans). (3) is the logical union of (1),(2). (4) is direct window-count evaluation on the explicit word for `V_AC,V_CA,V_trans` together with the exact combined formula for `V_balmax` (boundary76/79) and the certificate formulas; the verifier checks the word, counts, variances and ratios. QED.

## 4. What this does not show

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No lower bound or impossibility for any statistic or algorithm; "fail-closed" is only for these two exact pair-meter route-D Bernstein certificate forms.
- The singleton side is a class-uniform (placement-uniform) certificate; (4) gives a common explicit word witness, but does not claim W is the worst singleton witness (the worst singleton witnesses are `T_{w,r}, S_{w,r}` by boundary73).
- No claim that no other pair statistic, non-pair statistic, or different channel certifies `r>=1,064,973` at this point.
- No claim about other channels, below-floor small-`t` impossibility, other noise rates, `L=2`, larger alphabets, different run words `P != AC`, or other `h` except the general per-instance criteria.
- No uniform-in-`h` theorem beyond the cited finite scans/points.
- No Lean proof.

## 5. Verifier

[verify_506_bal_pairmeter_boundary80.py](verify_506_bal_pairmeter_boundary80.py) (stdlib, `python3 -I`). It checks: [A] constants and finite channel `V2` (`rho^2`, `V2({AC,CA})`); [B] the per-r union map at sampled points and the boundary points `r=1,063,635/6` and `r=1,064,972/3`, including the imported singleton/combined ratios; [C] explicit word construction of `W_{1,066,548,1,064,973}`, pair counts, direct window-count `V_AC,V_CA,V_trans`, and the four certificate ratios (combined exact, singleton-AC, singleton-CA, singleton-uniform class); [D] a small sanity check that `W_{w,r}` fails singleton AC/CA certificates for sampled `r` in the union-fail region and passes combined for sampled `r` in the combined-certified-only region; [L] local links and the no-closure marker.

## 6. Ledger

- Question: pick one concrete remaining BAL pair-meter gap/boundary not yet certified on optimal-noisy (boundary78/79 left the per-r union status of the two exact pair-meter route-D certificate forms and a common fail-closed witness at the union boundary unstated at `h=2,133,096`); give an exact certified subclass or fail-closed obstruction with explicit witness/constants (#506 M2).
- Result: at `L=1000,m=998,h=2,133,096` the union of the exact singleton placement-uniform and exact combined balanced-placement route-D certificates certifies the fixed-`(h,r)` BAL P=AC class exactly for `1<=r<=1,064,972` and is fail-closed for both forms for `r>=1,064,973`; the explicit balanced word `W_{1,066,548,1,064,973}` fails combined (ratio `1.0006292214523622`) and singleton AC/CA (ratios `3.1516072483630873`, `3.1514064926494423`) at the first union-fail point.
- Epistemic class: exact algebraic criteria (boundary73/76) instantiated by finite arithmetic/full scans (boundary78/79) plus direct window-count verification on an explicit word.
- Assumptions: scope lock of #506 M2; imported boundary73/76/78/79 results, Lemma PM/CMB route-D machinery, and BAL P=AC exhaustion.
- Evidence: this note, `python3 -I docs/research/verify_506_bal_pairmeter_boundary80.py`.
- Failed approaches: none new; this is a synthesis/witness packet over boundary78/79 exact criteria.
- Recommended next packet: on a union-fail BAL instance at `h=2,133,096` (e.g. `r=1,064,973`), test a non-pair-indicator statistic or a different channel/certificate form and give either an exact certified subclass or an explicit fail-closed obstruction with constants; do not claim closure.
- Branch and commit: branch `506-s51-bal-pairmeter-boundary80-20270102`, commit `research: BAL pair-meter boundary80 (#506 M2)`.
