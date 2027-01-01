# BAL pair-meter boundary 74: transition-count placement bound for combined AC+CA route-D, whole-placement certified `r<=135` subclass at `h=5558`, and explicit `r=140` fail-closed witness (#506 M2, epsilon=1/20)

**Status.** Exact small checked step: a proved placement-independent transition-count compression bound for the combined `AC+CA` route-D channel on the whole BAL P=AC class, an explicit whole-placement certified subclass of all BAL P=AC words of length `h=5558` with `1<=r<=135`, a new certified value at the boundary31/32 comparison point where the boundary30 combined-channel bound was empty, and an explicit fail-closed witness at `h=5558,r=140`. No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of common length L, the estimator receives neither h nor B, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. Only the M2 BAL pair-meter budget question below is in scope.

"BAL" here means the balanced-letter dominant-run single-letter-obstructed family in the XREP-RM sense ([bal-meter-506.md](bal-meter-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)): `P=AC`, `p=2`, `delta_A=delta_C=0`.

## 0. Question

[bal-pairmeter-boundary73-506.md](bal-pairmeter-boundary73-506.md) proved the exact placement-independent worst-case singleton `AC`/`CA` variance `V_max(h,m,r)` over all BAL P=AC transition placements at fixed `(h,m,r)` and left as a next packet the extension to the combined `AC+CA` channel (or another mixed channel). [bal-pairmeter-boundary30-506.md](bal-pairmeter-boundary30-506.md) gave the combined `AC+CA` route-D certificate using the coarse complement bound `V_{AC+CA}=V_{AA+CC} <= 4t^2/(h*m)`; at the boundary31/32 comparison point `L=1000,h=2,133,096` that combined criterion is empty (`t_star_combD=1,574,312>w-1=1,066,547`), and at `h=5558` it certifies no `r` at all near the singleton boundary.

This note does one small exact step on that named combined-channel gap. It proves a placement-independent variance bound for the transition indicator `I_trans=I_AC+I_CA` over all BAL P=AC words at fixed `(h,m,r)` using the `2r`-point convex compression argument with minimum gap `1` (not `2`), derives the resulting uniform combined `AC+CA` route-D Bernstein criterion, certifies **every** BAL P=AC word of length `h=5558` with `1<=r<=135` in the combined `AC+CA` channel (a strict enlargement over boundary73's numerical `r=33` singleton class), certifies `r=33` at `h=2,133,096` where boundary30's combined criterion was empty, and gives an explicit balanced fail-closed witness at `h=5558,r=140`. The bound is exact over all `2r`-point transition sets but may be strict over BAL because of the equal `AA`/`CC` balance constraint; this strictness is shown explicitly and no closure is claimed.

## 1. Sources

- [bal-pairmeter-boundary73-506.md](bal-pairmeter-boundary73-506.md) (singleton placement-max lemma, `V_max(h,m,r)`, r=33 whole-placement boundary).
- [bal-pairmeter-boundary72-506.md](bal-pairmeter-boundary72-506.md) and [bal-pairmeter-boundary71-506.md](bal-pairmeter-boundary71-506.md) (clumped/one-gap exact structures and placement swaps).
- [bal-pairmeter-boundary30-506.md](bal-pairmeter-boundary30-506.md) (combined `AC+CA` route-D boundary with coarse `V_{AA+CC}<=4t^2/(h*m)`).
- [bal-pairmeter-boundary31-506.md](bal-pairmeter-boundary31-506.md) and [bal-pairmeter-boundary32-506.md](bal-pairmeter-boundary32-506.md) (singleton route-D; BAL P=AC alphabet exhaustion; comparison point `h=2,133,096`).
- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) (Lemma CMB / combined channel `V2` and route-D form).
- [bal-meter-506.md](bal-meter-506.md) (Lemma PM, BAL witness).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock).

## 2. Setup

Use Lemma PM/CMB notation [imported]. Fix `P=AC`, `p=2`, `rho = 3307/3136`, `R = 59/56`, `c_B = 1/52500`, `ln8192 := ln(8192)`, `L >= 3`, `m = p*floor((L-1)/p) >= 2`. By Lemma BAL-PAC-EXH [imported, boundary32], every BAL P=AC word `S` of length `h=2w` is A/C-only with `f_AA=f_CC=t`, `f_AC=f_CA=r=w-t` for some `0 <= t <= w-1`; for `t>=1` (equivalently `1<=r<=w-1`) one has `n_AC=n_CA=1` and `delta_AC = p*f_AC - n_AC*h = -2t != 0` [imported, boundary31/32].

For any integer `delta`, define the circular overlap count

`f(h,m,delta) := max(0,m-delta0) + max(0,m-(h-delta0))`, `delta0 := min(delta mod h, (-delta) mod h)`.

For an A/C-only window write `I_AC(s) := cnt_AC(s,m)`, `I_CA(s) := cnt_CA(s,m)`, and define the transition indicator

`I_trans(s) := I_AC(s) + I_CA(s) = cnt_{AC+CA}(s,m)`.

Because every adjacent pair over `{A,C}` is `AA,AC,CA,CC`, one has `I_trans(s) = m - cnt_{AA+CC}(s,m)` and therefore

`V_trans := Var_s(I_trans(s)/m) = V_{AC+CA} = V_{AA+CC}`.

For the combined pair set `Q={AC,CA}` on BAL P=AC words (`1<=r<=w-1`, `t=w-r>=1`):

- `n_Q = 2`, `f_Q = f_AC+f_CA = 2r`, `delta_Q = p*f_Q - n_Q*h = 4r - 4w = -4t != 0`;
- route A does not apply (`n_Q != 0`); route D applies;
- the finite channel constant is `V2_comb := V2({AC,CA}) = 1.1130441254945858...` [imported, boundary30];
- the singleton precision target is replaced by `eps_comb := |delta_Q|/(3*h^2) = 4t/(3*h^2)`.

## 3. Transition-count compression bound

**Lemma UNION-TRANS-BOUND (placement-independent variance bound for `I_AC+I_CA`).** [proved] Let `S` be any circular word over `{A,C}` of length `h>=2` with exactly `2r` transitions (`f_AC+f_CA = 2r`, `1<=r<=w=h/2`), and let `1<=m<h`. Then

`V_trans = V_{AC+CA} = V_{AA+CC} <= V_union(h,m,r)`,

where

`S_union(h,m,r) := sum_{k=1}^{2r-1} (2r-k) f(h,m,k)`,

`V_union(h,m,r) := 2r/(h*m) + 2*S_union(h,m,r)/(h*m^2) - (2r)^2/h^2`.

Moreover, `V_union(h,m,r)` is the exact maximum of `V_trans` over all sets of `2r` distinct circular positions with cyclic gaps at least `1` (`sum g_i = h`), attained at the cluster gap vector `g^* = (1,...,1,h-2r+1)`.

*Proof.* Let `p_1,...,p_{2r}` be the transition positions in cyclic order and let `g_i := p_{i+1}-p_i (mod h) >= 1`, `sum_i g_i = h`, be the cyclic gaps. With `n:=2r`, `I_trans(s) = sum_{i=1}^n 1_{p_i in [s,s+m)}`. For two positions at cyclic distance `delta`, the number of window starts containing both is `f(h,m,delta)`. Hence

`V_trans = n/(h*m) + 2/(h*m^2) * sum_{unordered {i,j}} f(h,m,delta_{ij}) - n^2/h^2`.

For ordered pairs `i != j`, let `L_{ij} in {1,...,h-1}` be the clockwise arc from `p_i` to `p_j`. Then `sum_{unordered {i,j}} f(h,m,delta_{ij}) = sum_{i != j} (m - L_{ij})_+` with `(x)_+ := max(x,0)`. An ordered pair at cyclic index difference `k` has `L_{ij}` equal to the sum of `k` consecutive gaps, so

`sum_{i != j} (m - L_{ij})_+ = S(g) := sum_{k=1}^{n-1} sum_{i=1}^n (m - (g_i + g_{i+1} + ... + g_{i+k-1}))_+`.

The function `phi(t) := (m-t)_+` is convex, so each term and hence `S(g)` is convex on the compact convex polytope `P := {g_i >= 1, sum_i g_i = h}`. A convex function on a compact polytope attains a maximum at an extreme point. At an extreme point at least `n-1` inequalities `g_i >= 1` are tight, so `g` is a permutation/cyclic shift of `g^* = (1,...,1,h-2r+1)` (valid because `h>=2r`). At `g^*`, the `n` positions are consecutive; for each `k=1,...,n-1` there are `n-k` ordered pairs with clockwise arc `k` and `n-k` with clockwise arc `h-k`, so

`S(g^*) = sum_{k=1}^{n-1} (n-k) [ (m-k)_+ + (m-(h-k))_+ ] = sum_{k=1}^{n-1} (n-k) f(h,m,k) = S_union(h,m,r)`.

Substituting `S(g) <= S(g^*)` into the variance identity gives the bound, and the cluster set attains equality. QED.

*Remark (strictness over BAL).* For a BAL P=AC word, the `2r` transitions alternate `AC,CA` and the balance `f_AA=f_CC=t` restricts the gap vector: summing the `r` gaps of each transition parity gives `w=h/2` (equivalently, for each parity the `r` positive gaps sum to `w`). The compression maximum `g^*` has all non-transition edges of one letter, so it is not balanced when `2r<h`; thus `V_union` is a proved upper bound over the BAL class, not claimed to be its exact maximum. At `h=5558,m=998,r=136` the balanced adjacent-gap word from §4 has `V_trans=0.0096468548... < V_union=0.0097312518...`, exhibiting strictness. This does not affect the validity of the certified subclass below.

## 4. Uniform combined `AC+CA` route-D criterion and explicit small-`h` certified subclass

For `h=2w`, `1<=r<=w-1`, put `t:=w-r>=1` and `eps_comb := 4t/(3*h^2)`. Define

`N_comb_uniform(h,L,r) := ln8192 * ( 2*(3*V2_comb/m + V_union(h,m,r)) / eps_comb^2 + 2*(2*R^2+1)/(3*eps_comb) )`,

and `B(h,L) := c_B*h^4/L`.

**Proposition COMBINED-TRANS-CERT (uniform combined `AC+CA` route-D certificate).** [proved algebra + Lemma UNION-TRANS-BOUND + finite arithmetic]

1. *Whole-placement sufficient criterion.* Fix `L>=3`, `p=2`, `m=p*floor((L-1)/p)`, `h=2w`, `1<=r<=w-1`, `t=w-r`. Every BAL P=AC circular word `S` of length `h` with `f_AC=f_CA=r` is certified by the combined `AC+CA` Lemma-CMB route-D Bernstein certificate using the placement-independent variance bound `V_trans<=V_union(h,m,r)` whenever

   `N_comb_uniform(h,L,r) <= B(h,L)`.

   *Proof.* Route D applies (`n_Q=2`, `delta_Q=-4t != 0`). The route-D spatial condition holds for every BAL word independently of the improved bound: Lemma AC-CA-SV of boundary30 gives `V_trans=V_{AC+CA}=V_{AA+CC} <= 4t^2/(h*m)`, hence `m*V_trans <= 4t^2 <= 16t^2 = delta_Q^2`. The Lemma CMB route-D Bernstein count for precision `eps_comb` is increasing in the variance bound, so substituting `V_union(h,m,r) >= V_trans` from Lemma UNION-TRANS-BOUND gives the displayed sufficient inequality. QED.

2. *Whole-placement certified subclass at `L=1000, p=2, m=998, h=5558` (`w=2779`).* For `r=1,...,135` (equivalently `2644 <= t <= 2778`), `N_comb_uniform(5558,1000,r) <= B(5558,1000)`; the maximum ratio over this range is at `r=135`, where `V_union = 0.00959745065557243` and `N_comb_uniform/B = 0.9947010459302557 <= 1`. Therefore **every** BAL P=AC word of length `h=5558` with `1<=f_AC=f_CA<=135` (all `2644<=f_AA=f_CC<=2778`) is certified in the combined `AC+CA` channel uniformly over all transition placements. At `r=136` the bound ratio is `1.005644401678853 > 1` (so the bound itself does not certify `r=136`), while at `h=5558` boundary73's singleton whole-placement certificate is stated numerically only for `r=33`; so `r=34,...,135` are new whole-placement certified subclasses at this `h`.
3. *Boundary31/32 comparison point `h=2,133,096` (`w=1,066,548`), `r=33` (`t=1,066,515`).* Boundary30's coarse combined bound gives ratio `1.0000008470788961 > 1` (consistent with boundary30's empty class-level threshold `t_star_combD=1,574,312 > w-1=1,066,547`). Lemma UNION-TRANS-BOUND gives `V_union(2,133,096,998,33) = 2.0001410925435916e-06` and `N_comb_uniform/B = 1.5665810057759453e-06 <= 1`. Hence every placement at this `(h,r)` is certified in the combined `AC+CA` channel, closing the named boundary30 combined-channel gap at this comparison point. (The same `(h,r)` was already covered in the singleton channels by boundary73; the improvement here is in the combined-channel criterion, not an enlargement beyond boundary73 at this point.)
4. *Explicit fail-closed balanced witness at `h=5558,r=140` (`t=2639`).* Consider the balanced adjacent-gap word `W_{2779,140}` of length `5558` whose `2r=280` transition positions have cyclic gaps `(T,T,1,...,1)` with `T=t+1=2640` and `278` gaps equal to `1`. It is a valid circular A/C word with `f_AC=f_CA=140` and `f_AA=f_CC=2639` (in particular BAL P=AC). Direct window counts at `m=998` give `V_trans(W)=0.010187844361178673` and combined-channel certificate ratio `N_comb(W)/B = 1.0435734992144823 > 1`. Thus `W_{2779,140}` is **fail-closed** for the exact combined `AC+CA` route-D Bernstein certificate, an explicit balanced witness (not only a bound failure). For comparison, at `r=136` the same balanced construction has `V_trans=0.009646854834593118` and ratio `0.9992143681089963 <= 1`, showing the strictness of `V_union` over BAL noted in §3.

*Proof.* (1) is Lemma UNION-TRANS-BOUND plus Lemma CMB route-D with `eps_comb`, `V2_comb`, range `2R^2+1`, and `c_B`; spatial condition as in the proof. (2),(3),(4) are finite arithmetic with exact integer overlap counts and direct window counts on the explicit witness (verifier blocks B/C/D). QED.

## 5. What this does not show

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No claim that `V_union` is the exact maximum of `V_{AC+CA}` over the BAL P=AC class; it is exact only over all `2r`-point transition sets with gaps `>=1`, and is shown strict over BAL at `h=5558,r=136`. A tighter balanced 2-simplex compression maximum is left open.
- No claim that the combined `AC+CA` certificate succeeds outside the certified subclass, nor that `r=136,...,139` at `h=5558` fail; only `r<=135` are certified by the bound and the explicit witness `r=140` fails the exact combined certificate. No uniform-in-`r` or monotone-in-`r` claim beyond the finite checked points is made.
- No claim that the combined `AC+CA` certificate enlarges the singleton boundary73 coverage at `h=2,133,096,r=33`; it closes the boundary30 combined-channel criterion there. At `h=5558`, `r=34,...,135` are presented as new whole-placement certified classes by the combined channel relative to the r=33 numerical class of boundary73.
- No claim about other mixed channels (e.g. `{AA,AC}`), non-pair statistics, below-floor small-`t` impossibility, other noise rates, `L=2` (`m=0` outside route-D meter domain), larger alphabets, or different run words `P != AC`.
- No Lean proof.

## 6. Verifier

[verify_506_bal_pairmeter_boundary74.py](verify_506_bal_pairmeter_boundary74.py) (stdlib, `python3 -I`). It checks: [A] constants and finite channel evaluation `V2({AC,CA})=V2({AA,CC})=1.1130441254945858...`; [B] Lemma UNION-TRANS-BOUND: exhaustive cyclic gap vectors for small `(h,n)` with all `m` against `S_union` including equality at the cluster gap vector, exhaustive balanced A/C circular words for small even `h` with direct window counts verifying `V_trans=V_{AA+CC}<=V_union`, direct cluster-word attainment of `V_union` for unrestricted transition sets, and sampled direct-vs-formula checks; [C] explicit numbers: `h=5558,r=1..135` all ratios `<=1` with max at `r=135` (`V_union=0.00959745065557243`, ratio `0.9947010459302557`), `r=136` bound ratio `1.005644401678853`, explicit balanced adjacent-gap word `W_{2779,140}` direct window counts (`f_AA=f_CC=2639`, `f_AC=f_CA=140`, `V_trans=0.010187844361178673`, ratio `1.0435734992144823>1`) and `r=136` balanced word ratio `0.9992143681089963`, and boundary comparison `h=2,133,096,r=33` (`V_union=2.0001410925435916e-06`, ratio `1.5665810057759453e-06`, coarse boundary30 ratio `1.0000008470788961>1`); [D] exact `AC` decomposition identity on sampled A/C-only words including cluster and balanced adjacent-gap words; [L] local links and the no-closure marker. `--mutate` makes a check fail and exits nonzero.

## 7. Ledger

- Question: pick one concrete remaining BAL pair-meter gap/boundary not yet certified on optimal-noisy (boundary73 recommended extending the exact worst-case-over-placements variance analysis to the combined `AC+CA` channel; boundary30's combined-channel certificate used only the coarse complement bound and was empty at the boundary31/32 comparison point); give an exact certified subclass or fail-closed obstruction with explicit witness/constants (#506 M2).
- Result: proved Lemma UNION-TRANS-BOUND, the placement-independent transition-count compression bound `V_trans=V_{AC+CA}=V_{AA+CC} <= V_union(h,m,r)=2r/(hm)+2 S_union/(hm^2)-(2r)^2/h^2` with `S_union=sum_{k=1}^{2r-1}(2r-k)f(h,m,k)`, exact over all `2r`-point transition sets; derived the uniform combined `AC+CA` route-D Bernstein criterion `N_comb_uniform<=c_B h^4/L`. At `L=1000,m=998,h=5558`, every BAL P=AC word with `1<=r<=135` is certified uniformly over placements (max ratio `0.9947010459302557` at `r=135`), extending beyond boundary73's numerical `r=33` singleton class; at `h=2,133,096,r=33` the new bound ratio is `1.5665810057759453e-06<=1` whereas boundary30's coarse combined bound ratio is `1.0000008470788961>1` (empty class-level threshold `1,574,312>w-1`); and the explicit balanced adjacent-gap witness `W_{2779,140}` (`f_AC=f_CA=140`, `f_AA=f_CC=2639`) is fail-closed for the combined `AC+CA` certificate (`V_trans=0.010187844361178673`, ratio `1.0435734992144823>1`). Strictness of `V_union` over BAL is shown at `r=136` (`V_trans=0.009646854834593118 < V_union=0.009731251818658929`, actual ratio `0.9992143681089963`).
- Epistemic class: proved combinatorial/convex identity and inequality, plus finite numerical instantiation/witness checks; fail-closed statement is for the explicit combined route-D Bernstein certificate at the explicit witness.
- Assumptions: scope lock of #506 M2; imported Lemma PM/CMB, BAL-PAC-EXH, boundary30 Lemma AC-CA-SV, and fixed `P=AC,p=2` route-D domain `1<=r<=w-1`.
- Evidence: this note, `python3 -I docs/research/verify_506_bal_pairmeter_boundary74.py`.
- Failed approaches: none attempted; the coarse complement bound of boundary30 is too loose near the route-D threshold because it scales as `t^2/(hm)` while the true transition variance at fixed `r` scales as `r^2`-type overlap terms. The unbalanced `2r`-point compression bound is valid and already useful but not tight over BAL due to the equal `AA`/`CC` constraint.
- Recommended next packet: derive the exact balanced two-simplex compression maximum of `V_{AC+CA}` over all BAL P=AC placements (one long gap in each transition parity, including the relative-offset comparison) and use it to close the `r=136..139` bound gap and determine exact uniform combined-channel failure windows, or move to another mixed channel / non-pair statistic on small-`t` below-floor BAL instances.
