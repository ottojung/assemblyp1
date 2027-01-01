# BAL pair-meter boundary 75: exact balanced two-simplex compression maximum for the combined AC+CA channel, whole-placement certification through `r=136` at `h=5558`, and explicit `r=137` fail-closed witness (#506 M2, epsilon=1/20)

**Status.** Exact small checked step: the exact maximum of the combined `AC+CA` spatial variance over all BAL P=AC transition placements at fixed `(h,m,r)`, proved by convexity on a product of two simplices; the resulting exact placement-uniform combined route-D Bernstein criterion; and the exact boundary at `L=1000,m=998,h=5558`, where every BAL P=AC word with `1<=r<=136` is certified uniformly over placements and every fixed-`(h,r)` class with `137<=r<=499` is fail-closed with explicit balanced witnesses (first failure `r=137`). No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of common length L, the estimator receives neither h nor B, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. Only the M2 BAL pair-meter budget question below is in scope.

"BAL" here means the balanced-letter dominant-run single-letter-obstructed family in the XREP-RM sense ([bal-meter-506.md](bal-meter-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)): `P=AC`, `p=2`, `delta_A=delta_C=0`.

## 0. Question

[bal-pairmeter-boundary74-506.md](bal-pairmeter-boundary74-506.md) proved the unbalanced `2r`-point compression bound `V_trans <= V_union(h,m,r)` for the combined `AC+CA` channel, certified `1<=r<=135` uniformly over placements at `L=1000,m=998,h=5558`, and gave an explicit fail-closed witness at `r=140`. It observed that `V_union` is strict over BAL because the balanced constraint `f_AA=f_CC` restricts the transition-gap vector, and recommended deriving the exact balanced two-simplex compression maximum and using it to close the `r=136..139` bound gap.

This note does that small exact step. It proves the exact maximum of `V_trans=V_{AC+CA}=V_{AA+CC}` over all BAL P=AC placements at fixed `(h,m,r)` is attained at one of the `2r` balanced extreme gap vectors (one long gap in each transition parity), gives a closed form for the maximum in the parameter region `T>m` and `2r-1<=m`, and derives the exact placement-uniform combined route-D certificate. At `L=1000,m=998,h=5558` this certifies **every** BAL P=AC word with `r=136` (ratio `0.9992143681090208 <= 1`, where boundary74's `V_union` bound stopped at `r=135` with `r=136` ratio `1.005644401678853 > 1`) and gives an explicit `r=137` fail-closed balanced witness (ratio `1.0101894212827789 > 1`), tightening boundary74's `r=140` witness. The finitely checked exact criterion passes exactly `1<=r<=136` and fails `137<=r<=499`. No closure is claimed.

## 1. Sources

- [bal-pairmeter-boundary74-506.md](bal-pairmeter-boundary74-506.md) (`V_union` transition-count compression bound, certified `r<=135` subclass at `h=5558`, balanced adjacent-gap witness `r=140`).
- [bal-pairmeter-boundary73-506.md](bal-pairmeter-boundary73-506.md) (singleton placement maximum `V_max`, exact singleton uniform criterion).
- [bal-pairmeter-boundary72-506.md](bal-pairmeter-boundary72-506.md) and [bal-pairmeter-boundary71-506.md](bal-pairmeter-boundary71-506.md) (clumped/one-gap exact structures).
- [bal-pairmeter-boundary30-506.md](bal-pairmeter-boundary30-506.md) (combined `AC+CA` spatial identity `V_{AC+CA}=V_{AA+CC}` and route-D channel).
- [bal-pairmeter-boundary31-506.md](bal-pairmeter-boundary31-506.md) and [bal-pairmeter-boundary32-506.md](bal-pairmeter-boundary32-506.md) (BAL P=AC alphabet exhaustion, `delta_AC=delta_CA=-2t`, `delta_Q=-4t`).
- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) (Lemma CMB / combined budget).
- [bal-meter-506.md](bal-meter-506.md) (Lemma PM, BAL witness).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock).

## 2. Setup

Use Lemma PM/CMB notation [imported]. Fix `P=AC`, `p=2`, `rho = 3307/3136`, `R = 59/56`, `c_B = 1/52500`, `ln8192 := ln(8192)`, `L >= 3`, `m = p*floor((L-1)/p) >= 2`. By Lemma BAL-PAC-EXH [imported, boundary32], every BAL P=AC word `S` of length `h=2w` is A/C-only with `f_AA=f_CC=t`, `f_AC=f_CA=r=w-t` for some `0 <= t <= w-1`; for `t>=1` (equivalently `1<=r<=w-1`) one has `n_Q=2` for `Q={AC,CA}`, `delta_Q = p*f_Q - n_Q*h = -4t != 0`, and the combined `AC+CA` route-D applies [imported, boundary30/32].

For any integer distance `delta`, define the circular overlap count

`f(h,m,delta) := max(0,m-delta0) + max(0,m-(h-delta0))`, `delta0 := min(delta mod h, (-delta) mod h)`.

Let the `n:=2r` transition positions of `S` in cyclic order be `p_1,...,p_n`, and let

`g_i := p_{i+1}-p_i (mod h) >= 1` (`i` modulo `n`), `sum_{i=1}^{n} g_i = h`.

The transitions alternate `AC,CA,AC,CA,...`. Label `p_1` as an `AC` transition and `p_2` as a `CA` transition. Then the gaps with odd index (`g_1,g_3,...`, following an `AC` transition and preceding a `CA` transition) contain the `CC` non-transition edges, while the gaps with even index (`g_2,g_4,...`, following a `CA` transition and preceding an `AC` transition) contain the `AA` non-transition edges. More precisely, `f_CC = sum_{i odd} (g_i-1) = sum_{i odd} g_i - r` and `f_AA = sum_{i even} (g_i-1) = sum_{i even} g_i - r`. Hence the BAL balance condition `f_AA=f_CC=t` is exactly

`sum_{i odd} g_i = sum_{i even} g_i = t + r = w`.

Conversely, any vector `g in Z_{>=1}^{2r}` satisfying these two parity-sum equations determines (by placing transitions at cumulative sums and alternating the letter) a valid circular BAL P=AC word with `f_AC=f_CA=r` and `f_AA=f_CC=w-r`, unique up to rotation. Thus the BAL P=AC placements at fixed `(h,m,r)` correspond exactly, modulo rotation, to the integral points of the product of two simplices

`P_bal(r,w) := { g in R^{2r} : g_i >= 1, sum_{i odd} g_i = w, sum_{i even} g_i = w }`.

The combined transition indicator is `I_trans(s):=I_AC(s)+I_CA(s)`, and `V_trans := Var_s(I_trans(s)/m) = V_{AC+CA}=V_{AA+CC}` [imported, boundary74 §2]. By the ordered-arc variance identity [boundary74 Lemma UNION-TRANS-BOUND],

`V_trans = 2r/(h*m) + 2*S(g)/(h*m^2) - (2r)^2/h^2`,

where

`S(g) := sum_{k=1}^{2r-1} sum_{i=1}^{2r} (m - (g_i + g_{i+1} + ... + g_{i+k-1}))_+`

(indices modulo `2r`, `(x)_+ := max(x,0)`), and each ordered pair at cyclic index difference `k` has clockwise arc equal to the sum of `k` consecutive gaps.

## 3. Exact balanced two-simplex compression maximum

Put `T := w-r+1 = t+1 >= 2` and `L_r := 2r-2`. For each odd `d in {1,3,...,2r-1}`, define the balanced extreme gap vector `g^{(d)}` with two long gaps at indices `1` and `1+d` (mod `2r`) and all other gaps `1`:

`g^{(d)}_1 = g^{(d)}_{1+d} = T`, and `g^{(d)}_i = 1` otherwise.

Its odd-index and even-index gaps each sum to `T + (r-1) = w`, so `g^{(d)}` lies in `P_bal(r,w)` and is realized by a BAL P=AC word; the adjacent-long-gap case `d=1` is the gap vector `(T,T,1,...,1)` of boundary74's balanced adjacent-gap word `W_{w,r}`. Reversal identifies `d` with `2r-d`, so there are `ceil(r/2)` distinct offset values of `S(g^{(d)})`.

**Lemma BAL-TWO-SIMPLEX-MAX (exact worst-case combined variance over all BAL P=AC placements).** [proved] Fix integers `h=2w`, `1<=r<=w-1` (so `t=w-r>=1`, `T=t+1`), and `1<=m<h`.

1. *Extreme balanced placements.* Define

   `S_bal^*(h,m,r) := max_{d odd, 1<=d<=2r-1} S(g^{(d)})`,

   `V_bal^*(h,m,r) := 2r/(h*m) + 2*S_bal^*(h,m,r)/(h*m^2) - (2r)^2/h^2`.

   Then for every BAL P=AC circular word `S` of length `h` with `f_AC=f_CA=r`,

   `V_trans = V_{AC+CA} = V_{AA+CC} <= V_bal^*(h,m,r)`,

   and the maximum is attained by at least one balanced extreme two-long-gap word with gap vector `g^{(d)}` (`d` odd; the adjacent-long-gap word `g^{(1)}=(T,T,1,...,1)` and its reversal `g^{(2r-1)}=(T,1,...,1,T)` are the attained offsets proved in part 2 below in the stated parameter region).

2. *Closed form in the region `T>m` and `2r-1<=m`.* Under these two inequalities, `S_bal^*` is attained at `d=1` (adjacent long gaps) and equals

   `S_bal(h,m,r) := (2r-2)(2r-1)(3m-2r)/6`,

   so

   `V_balmax(h,m,r) := 2r/(h*m) + 2*S_bal(h,m,r)/(h*m^2) - (2r)^2/h^2`.

   The unique value `S(g^{(d)})` as a function of the relative offset is `F(d-1)+F(2r-1-d)`, where `F(a):=a(a+1)(3m-a-2)/6` for `0<=a<=m-1`.

*Proof.* (1) Each summand `(m - arc)_+` of `S(g)` is the maximum of two affine functions of `g` (`0` and `m-arc`), hence is convex on `R^{2r}`; therefore `S` is convex on the compact convex polytope `P_bal(r,w)`. A convex function on a compact polytope attains a maximum at an extreme point. In each parity component `{g_i>=1, sum parity = w}`, an extreme point has `r-1` inequalities `g_i>=1` tight and the remaining coordinate equal to `w-(r-1)=T`; hence the extreme points of `P_bal(r,w)` are exactly the vectors with one coordinate `T` in the odd-index block, one coordinate `T` in the even-index block, and all other coordinates `1`. Up to cyclic rotation and reversal these are exactly the `g^{(d)}` with `d` odd. Since `S` is invariant under cyclic rotation of the gaps, `max_{g in P_bal} S(g) = max_{d odd} S(g^{(d)}) = S_bal^*`. Every integral balanced gap vector is realized by a BAL P=AC word as noted in §2, and any offset `d` attaining the maximum gives an extreme balanced witness; substituting into the variance identity gives the claim.

(2) Assume `T>m` and `L_r=2r-2<=m-1`. In `g^{(d)}`, the two long gaps split the circle into two runs of unit gaps of lengths `a:=d-1` and `b:=2r-1-d`, with `a+b=2r-2=L_r`, both in `{0,...,L_r}`. Any clockwise arc containing a long gap has length at least `T>m` and contributes `0` to `S(g^{(d)})`. An arc avoiding both long gaps lies wholly inside one unit run; in a run of `a` unit gaps, for each `k=1,...,a` there are `a-k+1` arcs of length `k`, and `k<=a<=L_r<=m-1` so each contributes `m-k`. Hence the contribution of that run is

`F(a) = sum_{k=1}^{a} (a-k+1)(m-k) = a(a+1)(3m-a-2)/6`.

Therefore `S(g^{(d)}) = F(a)+F(L_r-a)`. On `0<=a<=m-1`, `F''(a)=m-1-a>=0`, so `F` is convex on `[0,L_r]`, and `a -> F(a)+F(L_r-a)` is convex on `[0,L_r]`; a convex function on an interval attains its maximum at an endpoint `a=0` or `a=L_r`. Both endpoints have the same value `F(0)+F(L_r)=F(L_r)`, which is `d=1` (`a=0`) or its reversal `d=2r-1` (`a=L_r`). Evaluating `F(L_r)` gives `(2r-2)(2r-1)(3m-(2r-2)-2)/6 = (2r-2)(2r-1)(3m-2r)/6`. QED.

*Remark (relation to boundary74).* The unrestricted compression bound `V_union(h,m,r)` of boundary74 maximizes `S` over the single simplex `{g_i>=1, sum g_i=2w}`, whose extreme point has one long gap `2w-2r+1=2t+1` and `2r-1` unit gaps. The balanced polytope `P_bal(r,w)` forces one long gap `T=t+1` in each parity. Thus `V_bal^* <= V_union` always, and the inequality is strict in the parameter region of Lemma BAL-TWO-SIMPLEX-MAX(2) (for example at `h=5558,m=998,r=136`, `V_balmax=0.00964685483459344 < V_union=0.009731251818658929`).

## 4. Exact placement-uniform combined route-D criterion and boundary at `h=5558`

For `h=2w`, `1<=r<=w-1`, put `t:=w-r>=1` and `eps_comb := 4t/(3*h^2)`. Define, using the exact balanced maximum,

`N_comb_bal(h,L,r) := ln8192 * ( 2*(3*V2_comb/m + V_bal^*(h,m,r)) / eps_comb^2 + 2*(2*R^2+1)/(3*eps_comb) )`,

with `V2_comb := V2({AC,CA}) = 1.1130441254945858...` [imported, boundary30] and budget `B(h,L) := c_B*h^4/L`.

**Proposition COMBINED-BAL-CERT (exact whole-fixed-`(h,r)` placement-uniform combined route-D certificate).** [proved algebra + Lemma BAL-TWO-SIMPLEX-MAX + finite arithmetic]

1. *Exact uniform iff criterion.* Fix `L>=3`, `p=2`, `m=p*floor((L-1)/p)`, `h=2w`, `1<=r<=w-1`. Every BAL P=AC circular word `S` of length `h` with `f_AC=f_CA=r` is certified by the combined `AC+CA` Lemma-CMB route-D Bernstein certificate using its exact `V_trans` if and only if

   `N_comb_bal(h,L,r) <= c_B*h^4/L`.

   If the inequality holds, all placements pass; if it fails, every balanced extreme witness `g^{(d)}` attaining `S_bal^*(h,m,r)` fails the exact combined certificate (and in the closed-form region of Lemma BAL-TWO-SIMPLEX-MAX(2), the adjacent-long-gap witness `g^{(1)}=(T,T,1,...,1)` does).

   *Proof.* Route D applies (`n_Q=2`, `delta_Q=-4t != 0`), and the spatial condition `m*V_trans<=4t^2<=16t^2=delta_Q^2` holds for every BAL word [boundary30 Lemma AC-CA-SV]. The Lemma CMB route-D Bernstein count with precision `eps_comb` is increasing in the variance bound, and by Lemma BAL-TWO-SIMPLEX-MAX the exact worst-case variance over placements is `V_bal^*(h,m,r)`, attained by an extreme `g^{(d)}`. QED.

2. *Explicit balanced parameters `L=1000,p=2,m=998,h=5558` (`w=2779`).* Here `T=w-r+1=2780-r`. The closed-form hypotheses of Lemma BAL-TWO-SIMPLEX-MAX(2) hold for all `1<=r<=499` (`T>=2281>998=m` and `2r-1<=997<=998=m`). Over this range the exact ratio `N_comb_bal/B` is `<=1` for every `r=1,...,136` and `>1` for every `r=137,...,499`; thus:
   - **New whole-placement certified point `r=136` (`t=2643`, `T=2644`).** `S_bal=33,194,790`, `V_balmax=0.00964685483459344`, ratio `0.9992143681090208 <= 1`. Therefore every BAL P=AC word of length `h=5558` with `f_AC=f_CA=136` (and `f_AA=f_CC=2643`) is certified in the combined `AC+CA` channel uniformly over all placements. The ratio exceeds boundary74's unbalanced bound ratio `1.005644401678853` at the same point, so this closes the `r=136` bound gap.
   - **Explicit fail-closed witness at `r=137` (`t=2642`, `T=2643`).** The balanced adjacent-long-gap word `W_{2779,137}` with cyclic gap vector `(2643,2643,1,...,1)` (`274` gaps in total, `272` unit gaps) has direct pair counts `f_AA=f_CC=2642`, `f_AC=f_CA=137`. Its exact variance is `V_trans=0.009780921973262264` (`S_bal=33,662,720`), and its exact combined certificate ratio is `1.0101894212827789 > 1`. Thus `W_{2779,137}` is fail-closed for the exact combined `AC+CA` route-D Bernstein certificate, tightening boundary74's `r=140` witness. The next checked ratios are `1.021240998377166` (`r=138`), `1.0323690431894081` (`r=139`), and `1.0435734992144676` (`r=140`), all `>1` with their corresponding balanced adjacent-gap witnesses.

   *Proof.* (1) is Prop. 1 of Lemma BAL-TWO-SIMPLEX-MAX plus Lemma CMB route-D. (2) is the proved closed form for `1<=r<=499`, finite arithmetic over that range, and direct window counts on `W_{2779,137}` (verifier blocks B/C). QED.

## 5. What this does not show

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No lower bound or impossibility for any statistic or algorithm; "fail-closed" concerns only the exact combined `AC+CA` Lemma-CMB route-D Bernstein certificate form at the displayed witnesses.
- The closed-form Lemma BAL-TWO-SIMPLEX-MAX(2) is stated only in the parameter region `T>m` and `2r-1<=m`; outside that region the exact general statement is part (1) as the finite maximum over offsets `S_bal^*`, not the closed form. In particular the finite scan `r=137,...,499` at `h=5558` does not extend to `r>=500` by the closed form (at `r=500`, `2r-1=999>m=998`).
- No claim about other channels (e.g. singleton `AC`, singleton `CA`, `AA+CC`), non-pair statistics, below-floor small-`t` impossibility, other noise rates, `L=2` (`m=0` outside route-D meter domain), larger alphabets, different run words `P != AC`, or `h != 5558` except the general per-instance criterion.
- No Lean proof.

## 6. Verifier

[verify_506_bal_pairmeter_boundary75.py](verify_506_bal_pairmeter_boundary75.py) (stdlib, `python3 -I`). It checks: [A] constants and finite channel evaluation `V2({AC,CA})=V2({AA,CC})=1.1130441254945858...`; [B] Lemma BAL-TWO-SIMPLEX-MAX: exhaustive balanced gap-vector enumeration for small even `h` and selected `m` against the max-over-extreme-offsets value (including equality at the adjacent-long-gap vector), exhaustive balanced A/C circular words for small even `h` with direct window counts verifying `V_trans=V_{AA+CC}<=V_bal^*`, direct checks of the closed form `S_bal=(2r-2)(2r-1)(3m-2r)/6` and adjacent-offset attainment in its hypothesis region, and all-offset checks at `r=136,137`; [C] explicit numbers: exact scan `r=1..499` at `h=5558,m=998` (all `1<=r<=136` ratios `<=1`, max at `r=136` with `V_balmax=0.00964685483459344`, ratio `0.9992143681090208`; first fail `r=137` ratio `1.0101894212827789`), direct window counts on `W_{2779,137}` (`f_AA=f_CC=2642`, `f_AC=f_CA=137`, `V_trans=0.009780921973262264`, ratio `1.0101894212827789>1`), ratios for `r=138,139,140`, and boundary74 `V_union` comparison at `r=136` (`V_union=0.009731251818658929`, ratio `1.005644401678853>1`); [D] exact `AC`/`AA+CC` decomposition identity on sampled A/C-only words including `W_{2779,137}`; [L] local links and the no-closure marker. `--mutate` makes a check fail and exits nonzero.

## 7. Ledger

- Question: pick one concrete remaining BAL pair-meter gap/boundary not yet certified on optimal-noisy (boundary74 recommended the exact balanced two-simplex compression maximum for the combined `AC+CA` channel to resolve the `r=136..139` bound gap); give an exact certified subclass or fail-closed obstruction with explicit witness/constants (#506 M2).
- Result: proved Lemma BAL-TWO-SIMPLEX-MAX: all BAL P=AC transition gap vectors at fixed `(h,m,r)` form the product polytope `{g_i>=1, sum odd = sum even = w}`, whose extreme points have two long gaps `T=w-r+1` (one in each parity); convexity of `S(g)` gives exact placement-uniform maximum `V_bal^*(h,m,r)` over the offset extremes, and in the region `T>m, 2r-1<=m` the maximum is at adjacent long gaps with closed form `S_bal=(2r-2)(2r-1)(3m-2r)/6`, `V_balmax=2r/(hm)+2 S_bal/(hm^2)-4r^2/h^2`. This yields the exact uniform iff criterion `N_comb_bal(h,L,r)<=c_B h^4/L` for whole fixed-`(h,r)` classes in the combined `AC+CA` route-D channel. At `L=1000,m=998,h=5558`, exact scan `r=1..499` gives pass exactly for `1<=r<=136` and fail for `137<=r<=499`; `r=136` is newly certified uniformly over placements with `V_balmax=0.00964685483459344`, ratio `0.9992143681090208<=1` (boundary74 `V_union` ratio `1.005644401678853>1` there); `r=137` is fail-closed with explicit balanced adjacent-long-gap witness `W_{2779,137}` (`f_AA=f_CC=2642`, `f_AC=f_CA=137`, `V_trans=0.009780921973262264`, ratio `1.0101894212827789>1`), tightening boundary74's `r=140` witness; `r=138,139,140` also fail with explicit witnesses.
- Epistemic class: proved algebraic/combinatorial convexity identity and exact compression maximum in the stated parameter region, plus finite numerical instantiation/witness checks; fail-closed statement is for the exact combined route-D Bernstein certificate at explicit balanced witnesses.
- Assumptions: scope lock of #506 M2; imported Lemma PM/CMB, BAL-PAC-EXH, boundary30 Lemma AC-CA-SV, boundary74 ordered-arc variance identity, and fixed `P=AC,p=2` route-D domain `1<=r<=w-1`.
- Evidence: this note, `python3 -I docs/research/verify_506_bal_pairmeter_boundary75.py`.
- Failed approaches: none attempted; the unbalanced `V_union` bound of boundary74 has one long gap `2t+1` and overestimates the balanced class by giving ratio `1.005644401678853>1` at `r=136` where the exact balanced maximum ratio is `0.9992143681090208<=1`, so the two-simplex balanced compression is necessary for a sharp boundary there.
- Recommended next packet: extend the exact balanced compression / criterion to a combined channel outside the closed-form parameter region (`T<=m` or `2r-1>m`, e.g. `r>=500` at `h=5558`) using the general max-over-offsets or prove the adjacent-offset maximum in general; or derive the corresponding exact balanced placement maximum for the singleton `AC`/`CA` or `AA+CC` channel and compare with the combined channel; or move to a non-pair-indicator statistic on a below-floor BAL instance.
