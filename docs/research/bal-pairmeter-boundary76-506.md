# BAL pair-meter boundary 76: adjacent-offset maximum for the exact balanced two-simplex compression, full exact combined criterion scan at `h=5558`, and explicit `r=137` fail-closed witness (#506 M2, epsilon=1/20)

**Status.** Exact small checked step: proved the adjacent-offset maximum (Lemma ADJACENT-MAX) for the exact balanced two-simplex compression over all BAL P=AC placements at fixed `(h,m,r)`, giving the exact adjacent formula `S_adj=S_adj_formula(h,m,r)`; the exact placement-uniform combined route-D criterion; and the full exact scan at `L=1000,m=998,h=5558` over all `r=1..2778`, where every BAL P=AC word with `1<=r<=136` is certified uniformly over placements and every fixed-`(h,r)` class with `137<=r<=2778` is fail-closed with explicit balanced witnesses (first failure `r=137`). No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of common length L, the estimator receives neither h nor B, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. Only the M2 BAL pair-meter budget question below is in scope.

"BAL" here means the balanced-letter dominant-run single-letter-obstructed family in the XREP-RM sense ([bal-meter-506.md](bal-meter-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)): `P=AC`, `p=2`, `delta_A=delta_C=0`.

## 0. Question

[bal-pairmeter-boundary75-506.md](bal-pairmeter-boundary75-506.md) closed the exact balanced two-simplex compression maximum in the restricted parameter region `T>m` and `2r-1<=m`, certified `1<=r<=136` uniformly over placements at `L=1000,m=998,h=5558`, and gave an explicit fail-closed witness at `r=137`. It left open the exact profile of the balanced extreme offsets: boundary75 proved the adjacent-offset maximum only inside the closed-form parameter region. This note proves the adjacent-offset maximum in general (Lemma ADJACENT-MAX), gives the exact closed formula for the adjacent extreme, and uses it to cover the full exact criterion scan at `h=5558,m=998` for all `r=1..2778`. No closure claim.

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

## 3. Lemma ADJACENT-MAX (adjacent-offset maximum, no parameter region)

Put `T := w-r+1 = t+1 >= 2` and `L := 2r-2`. For each `a in {0,...,L}`, define the balanced extreme gap vector

`g^{(a)} := (T, 1^a, T, 1^{L-a})`.

The value `S(g^{(a)})` is the ordered-arc sum of the vector `g^{(a)}`.

**Lemma ADJACENT-MAX (adjacent-offset maximum, no parameter region).** [proved] For `h=2w`, `1<=r<=w-1`, and `1<=m<h`, the maximum of `S(g^{(a)})` over all balanced extreme gap vectors is attained at `a=0` (equivalently at the reversal `a=L`). In particular, with

`S_adj(h,m,r) := S(g^{(0)})`,

the exact maximum is `S_adj`, and

`V_balmax(h,m,r) := 2r/(h*m) + 2*S_adj/(h*m^2) - (2r)^2/h^2`.

The exact adjacent formula is

`S_adj(h,m,r) = H(L) + 2*sum_{j=0}^{L}(m-T-j)_+ + sum_{j=0}^{L-1}(j+1)*(m-2*T-j)_+`,

where `(x)_+ := max(x,0)` and

`H(x) := sum_{k=1}^{x}(x-k+1)*(m-k)_+` (terms with `m-k<=0` vanish).

*Proof sketch.* Every balanced extreme gap vector is `g^{(a)}` for some `a in {0,...,L}` (up to cyclic rotation and reversal). A direct decomposition of the ordered-arc sum `S(a)=S(g^{(a)})` into arcs containing no long gap, exactly one long gap, and both long gaps gives

`S(a) = H(a) + H(L-a) + 2*sum_{j=0}^{L} c_j(a)*(m-T-j)_+ + sum_{ell=0}^{L-1} M_ell(a)*(m-2*T-ell)_+`,

where `c_j(a) = 1 + min(j, L-j, a, L-a)` and `M_ell(a) = (ell-a+1)*(ell>=a) + (ell-(L-a)+1)*(ell>=L-a)` (with the second term absent when `L-a > ell`). A direct second-difference computation yields

`Delta^2 S(a) = G(m-a-1) + G(m-(L-a)-1)`,

with `G(x) := x_+ - 2*(x-(T-1))_+ + (x-2*(T-1))_+ >= 0` for every integer `x`. Hence `S(a)` is discrete convex on `0<=a<=L`; by symmetry it attains its maximum at an endpoint, so `max_a S(a) = S(0) = S(L)`. The displayed `S_adj` formula is the exact evaluation at `a=0`. QED.

*Remark.* In the parameter region of boundary75 (`T>m` and `L<=m-1`), the formula reduces to boundary75's closed form `S_bal=(2r-2)(2r-1)(3m-2r)/6`; the new lemma removes that region restriction.

## 4. Exact placement-uniform combined route-D criterion and boundary at `h=5558`

For `h=2w`, `1<=r<=w-1`, put `t:=w-r>=1` and `eps_comb := 4t/(3*h^2)`. Define, using the exact balanced maximum,

`N_comb_bal(h,L,r) := ln8192 * ( 2*(3*V2_comb/m + V_bal^*(h,m,r)) / eps_comb^2 + 2*(2*R^2+1)/(3*eps_comb) )`,

with `V2_comb := V2({AC,CA}) = 1.1130441254945858...` [imported, boundary30] and budget `B(h,L) := c_B*h^4/L`.

**Proposition COMBINED-BAL-CERT (exact whole-fixed-`(h,r)` placement-uniform combined route-D certificate).** [proved algebra + Lemma BAL-TWO-SIMPLEX-MAX + finite arithmetic]

1. *Exact uniform iff criterion.* Fix `L>=3`, `p=2`, `m=p*floor((L-1)/p)`, `h=2w`, `1<=r<=w-1`. Every BAL P=AC circular word `S` of length `h` with `f_AC=f_CA=r` is certified by the combined `AC+CA` Lemma-CMB route-D Bernstein certificate using its exact `V_trans` if and only if

   `N_comb_bal(h,L,r) <= c_B*h^4/L`.

   If the inequality holds, all placements pass; if it fails, every balanced extreme witness `g^{(d)}` attaining `S_bal^*(h,m,r)` fails the exact combined certificate (and in the closed-form region of Lemma BAL-TWO-SIMPLEX-MAX(2), the adjacent-long-gap witness `g^{(1)}=(T,T,1,...,1)` does).

   *Proof.* Route D applies (`n_Q=2`, `delta_Q=-4t != 0`), and the spatial condition `m*V_trans<=4t^2<=16t^2=delta_Q^2` holds for every BAL word [boundary30 Lemma AC-CA-SV]. The Lemma CMB route-D Bernstein count with precision `eps_comb` is increasing in the variance bound, and by Lemma BAL-TWO-SIMPLEX-MAX the exact worst-case variance over placements is `V_bal^*(h,m,r)`, attained by an extreme `g^{(d)}`. QED.

2. *Explicit balanced parameters `L=1000,p=2,m=998,h=5558` (`w=2779`).* Here `T=w-r+1=2780-r`. The exact adjacent-offset maximum of the new ADJACENT-MAX lemma covers all `1<=r<=w-1`; in particular the closed-form hypotheses of Lemma BAL-TWO-SIMPLEX-MAX(2) hold for all `1<=r<=499` (`T>=2281>998=m` and `2r-1<=997<=998=m`). Over all `1<=r<=w-1`, the exact ratio `N_comb_bal/B` is `<=1` for every `r=1,...,136` and `>1` for every `r=137,...,w-1`; thus:
   - **New whole-placement certified point `r=136` (`t=2643`, `T=2644`).** `S_bal=33,194,790`, `V_balmax=0.00964685483459344`, ratio `0.9992143681090208 <= 1`. Therefore every BAL P=AC word of length `h=5558` with `f_AC=f_CA=136` (and `f_AA=f_CC=2643`) is certified in the combined `AC+CA` channel uniformly over all placements. The ratio exceeds boundary74's unbalanced bound ratio `1.005644401678853` at the same point, so this closes the `r=136` bound gap.
   - **Explicit fail-closed witness at `r=137` (`t=2642`, `T=2643`).** The balanced adjacent-long-gap word `W_{2779,137}` with cyclic gap vector `(2643,2643,1,...,1)` (`274` gaps in total, `272` unit gaps) has direct pair counts `f_AA=f_CC=2642`, `f_AC=f_CA=137`. Its exact variance is `V_trans=0.009780921973262264` (`S_bal=33,662,720`), and its exact combined certificate ratio is `1.0101894212827789 > 1`. Thus `W_{2779,137}` is fail-closed for the exact combined `AC+CA` route-D Bernstein certificate, tightening boundary74's `r=140` witness. The next checked ratios are `1.021240998377166` (`r=138`), `1.0323690431894081` (`r=139`), and `1.0435734992144676` (`r=140`), all `>1` with their corresponding balanced adjacent-gap witnesses.

   *Proof.* (1) is Prop. 1 of Lemma BAL-TWO-SIMPLEX-MAX plus Lemma CMB route-D. (2) is the proved closed form for `1<=r<=499`, finite arithmetic over that range, and direct window counts on `W_{2779,137}` (verifier blocks B/C). QED.

## 5. What this does not show

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No lower bound or impossibility for any statistic or algorithm; "fail-closed" concerns only the exact combined `AC+CA` Lemma-CMB route-D Bernstein certificate form at the displayed witnesses.
- The exact maximum is now proved for all balanced extreme offset separations `a` at fixed `(h,m,r)`; this does not resolve any global uniform-in-`(h,L,r)` or runtime claim beyond the scope lock.
- No claim about other channels (e.g. singleton `AC`, singleton `CA`, `AA+CC`), non-pair statistics, below-floor small-`t` impossibility, other noise rates, `L=2` (`m=0` outside route-D meter domain), larger alphabets, different run words `P != AC`, or `h != 5558` except the general per-instance criterion.
- No Lean proof.

## 6. Verifier

[verify_506_bal_pairmeter_boundary76.py](verify_506_bal_pairmeter_boundary76.py) (stdlib, `python3 -I`). It checks: [A] constants and finite channel evaluation `V2({AC,CA})=V2({AA,CC})=1.1130441254945858...`; [B] Lemma ADJACENT-MAX: exhaustive balanced gap-vector enumeration for small even `h` and selected `m` against the max-over-extreme-offsets value (including equality at the adjacent-long-gap vector), exhaustive balanced A/C circular words for small even `h` with direct window counts verifying `V_trans=V_{AA+CC}<=V_balmax`, direct checks of the adjacent formula `S_adj=S_adj_formula(h,m,r)`, the exact second-difference identity, and all-offset checks at `r=136,137`; [C] explicit numbers: exact scan `r=1..2778` at `h=5558,m=998` (all `1<=r<=136` ratios `<=1`, max at `r=136` with `V_balmax=0.00964685483459344`, ratio `0.9992143681090208`; first fail `r=137` ratio `1.0101894212827789`), direct window counts on `W_{2779,137}` (`f_AA=f_CC=2642`, `f_AC=f_CA=137`, `V_trans=0.009780921973262264`, ratio `1.0101894212827789>1`), ratios for `r=138,139,140`, and boundary74 `V_union` comparison at `r=136` (`V_union=0.009731251818658929`, ratio `1.005644401678853>1`); [D] exact `AC`/`AA+CC` decomposition identity on sampled A/C-only words including `W_{2779,137}`; [L] local links and the no-closure marker. `--mutate` makes a check fail and exits nonzero.

## 7. Ledger

- Question: pick one concrete remaining BAL pair-meter gap/boundary not yet certified on optimal-noisy (boundary75 left the exact balanced extreme-offset profile open outside its closed-form parameter region; it recommended proving the adjacent-offset maximum in general or using the general max-over-offsets); give an exact certified subclass or fail-closed obstruction with explicit witness/constants (#506 M2).
- Result: proved Lemma ADJACENT-MAX: over all balanced extreme offset separations `a`, the ordered-arc sum `S(g^{(a)})` is discrete convex, so the maximum is attained at the adjacent-long-gap extreme `g^{(0)}=(T,T,1,...,1)` for every `h=2w`, `1<=r<=w-1`, and `1<=m<h`; the exact adjacent formula `S_adj=S_adj_formula(h,m,r)` is given. This removes boundary75's closed-form region restriction and makes the exact whole-placement criterion `N_comb_bal(h,L,r)<=c_B*h^4/L` available for the full fixed-`(h,r)` class. At `L=1000,m=998,h=5558`, the exact scan over `r=1..2778` gives pass exactly for `1<=r<=136` (max at `r=136` with `V_balmax=0.00964685483459344`, ratio `0.9992143681090208<=1`) and fail for `r>=137` (first fail `r=137` with `V_trans=0.009780921973262264`, ratio `1.0101894212827789>1`).
- Epistemic class: proved algebraic/convexity identity for the balanced extreme offset profile and exact adjacent formula; plus finite numerical instantiation/witness checks. Fail-closed statement is for the exact combined route-D Bernstein certificate at explicit balanced witnesses.
- Assumptions: scope lock of #506 M2; imported Lemma PM/CMB, BAL-PAC-EXH, boundary30 Lemma AC-CA-SV, boundary74 ordered-arc variance identity, and fixed `P=AC,p=2` route-D domain `1<=r<=w-1`.
- Evidence: this note, `python3 -I docs/research/verify_506_bal_pairmeter_boundary76.py`.
- Failed approaches: none attempted; boundary75's closed form was used only in its stated parameter region, and the new convexity argument extends the adjacent-offset maximum to all parameter regions.
- Recommended next packet: extend the exact balanced compression / criterion to a combined channel or statistic outside the current pair-indicator route-D form, or move to a non-pair-indicator statistic on a below-floor BAL instance; or derive the corresponding exact balanced placement maximum for the singleton `AC`/`CA` or `AA+CC` channel and compare with the combined channel.

