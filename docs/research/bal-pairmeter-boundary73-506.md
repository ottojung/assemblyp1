# BAL pair-meter boundary 73: placement-independent worst-case `(D,d)` variance over all BAL P=AC transition placements, exact uniform singleton-AC/CA route-D criterion, and r=33 whole-fixed-(h,r) certified subclass (#506 M2, epsilon=1/20)

**Status.** Exact small checked step (placement-independent worst-case variance theorem over all BAL P=AC transition placements at fixed `(h,m,r)`, exact uniform singleton-AC/CA route-D Bernstein criterion, explicit uniform certified subclass at `r=33,h=5558`, and explicit fail-closed obstructions at `r=33,h=5550..5556`). No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of common length L, the estimator receives neither h nor B, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. Only the M2 BAL pair-meter budget question below is in scope.

"BAL" here means the balanced-letter dominant-run single-letter-obstructed family in the XREP-RM sense ([bal-meter-506.md](bal-meter-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)): `P=AC`, `p=2`, `delta_A=delta_C=0`.

## 0. Question

[bal-pairmeter-boundary72-506.md](bal-pairmeter-boundary72-506.md) gave exact `(D,d)` structures for the clumped and one-gap families and showed at `L=1000,h=5550,r=33` that the singleton-AC route-D Bernstein threshold is not placement-uniform (`T_{2775,33}` fails AC while `S_{2775,33}` passes AC, and the CA ratios swap). Its recommendation asks for a uniform-in-placement statement or a third non-clumped pattern; [bal-pairmeter-boundary71-506.md](bal-pairmeter-boundary71-506.md) left arbitrary transition placements outside the clumped family uncovered.

This note proves the exact placement-independent worst-case variance bound over **all** BAL P=AC transition placements at fixed `(h,m,r)`: the maximum of `V_AC` is attained by the contiguous spacing-2 AC-transition cluster (`T_{w,r}`), and the maximum of `V_CA` is attained by the contiguous spacing-2 CA-transition cluster (`S_{w,r}`); both maxima equal the same value `V_max(h,m,r)`. This yields an exact iff criterion for certifying the entire fixed-`(h,r)` BAL P=AC placement class by the singleton-AC (or singleton-CA) route-D Bernstein certificate. At `L=1000,m=998,r=33` this gives explicit witnesses of uniform failure at `h=5550..5556` (`T_{2775,33}` for AC and `S_{2775,33}` for CA at `h=5550`) and an explicit uniform certified subclass over all placements at `h=5558` (ratio `0.999748106690982 <= 1`). This is a placement-uniform certificate for one fixed certificate form, not a closure of BAL or milestone 2.

## 1. Sources

- [bal-pairmeter-boundary72-506.md](bal-pairmeter-boundary72-506.md) (one-gap family `T_{w,r}`, clumped/one-gap duality, r=33 fail-closed witness).
- [bal-pairmeter-boundary71-506.md](bal-pairmeter-boundary71-506.md) (all-r clumped exact `(D,d)` structure; `S_{w,r}`).
- [bal-pairmeter-boundary31-506.md](bal-pairmeter-boundary31-506.md) and [bal-pairmeter-boundary32-506.md](bal-pairmeter-boundary32-506.md) (singleton AC/CA route-D, telescoping identities, BAL P=AC alphabet exhaustion).
- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) (Lemma CMB / combined budget).
- [bal-meter-506.md](bal-meter-506.md) (Lemma PM, BAL witness).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock).

## 2. Setup

Use Lemma PM/CMB notation [imported]. Fix `P=AC`, `p=2`, `rho = 3307/3136`, `R = 59/56`, `c_B = 1/52500`, `ln8192 := ln(8192)`, `L >= 3`, `m = p*floor((L-1)/p) >= 2`. By Lemma BAL-PAC-EXH [imported, boundary32], every BAL P=AC word `S` of length `h=2w` is A/C-only with `f_AA=f_CC=t`, `f_AC=f_CA=r=w-t` for some `0 <= t <= w-1`; for `t>=1` (equivalently `1<=r<=w-1`) one has `n_AC=n_CA=1`, `delta_AC = p*f_AC - n_AC*h = -2t != 0`, and the singleton AC/CA route-D applies [imported, boundary31/32].

For any integer `delta`, define the circular overlap count

`f(h,m,delta) := max(0,m-delta0) + max(0,m-(h-delta0))`, `delta0 := min(delta mod h, (-delta) mod h)`.

For an A/C-only window write `I_ac(s) := cnt_AC(s,m)`, `I_ca(s) := cnt_CA(s,m)`, and `V_AC := Var_s(I_ac(s)/m)`, `V_CA := Var_s(I_ca(s)/m)` over uniform window starts `s` in `Z_h`. We use the exact boundary72 clumped/one-gap values

`V_T_AC(h,m,r) = V_S_CA(h,m,r) = r/(h*m) + 2*S_max(h,m,r)/(h*m^2) - r^2/h^2`,

`V_T_CA(h,m,r) = V_S_AC(h,m,r) = r/(h*m) + 2*S_other(h,m,r)/(h*m^2) - r^2/h^2`,

where

`S_max(h,m,r) := sum_{k=1}^{r-1} (r-k) f(h,m,2k)`,

`S_other(h,m,r) := sum_{k=1}^{r-2} (r-1-k) f(h,m,2k) + sum_{j=0}^{r-2} f(h,m,w-r+2+2j)`

(empty sums are zero) [imported, Lemma T-JOINT and Lemma R-CLUMPED-JOINT].

## 3. Placement-independent worst-case variance over the whole BAL P=AC class

**Lemma PLACEMENT-MAX (exact worst-case-over-placements variance on BAL P=AC).** [proved] Let `S` be any BAL P=AC circular word of length `h=2w` with `f_AC=f_CA=r`, where `1<=r<=w` (the route-D domain is `1<=r<=w-1`, `t=w-r>=1`), and let `1<=m<h`. Define

`S_max(h,m,r) := sum_{k=1}^{r-1} (r-k) f(h,m,2k)`,

`V_max(h,m,r) := r/(h*m) + 2*S_max(h,m,r)/(h*m^2) - r^2/h^2`.

1. *Transition gaps.* The `r` AC transition positions `A = {p_1,...,p_r}` in cyclic order have positive cyclic gaps `g_i := p_{i+1}-p_i (mod h) >= 2`, with `sum_i g_i = h`; the same holds for the `r` CA transition positions. (Between two consecutive AC transitions the word must leave `A` and return to `A`, so at least one CA transition and one further position intervene.)

2. *Ordered-arc variance identity.* For AC transition positions, let `L_{ij} in {1,...,h-1}` be the clockwise distance from `p_i` to `p_j`, `i != j`, and write `(x)_+ := max(x,0)`. Then

   `V_AC = r/(h*m) + (2/(h*m^2)) * sum_{i != j} (m - L_{ij})_+ - r^2/h^2`.

   The same identity holds for `V_CA` with the CA transition positions in place of `A`.

3. *Compression bound and attainment.* For any gap vector `g=(g_1,...,g_r)` in the polytope `P := {g_i >= 2, sum_i g_i = h}`, put

   `S(g) := sum_{k=1}^{r-1} sum_{i=1}^{r} (m - (g_i + g_{i+1} + ... + g_{i+k-1}))_+`

   (indices modulo `r`). Then `sum_{i != j} (m - L_{ij})_+ = S(g)`. Since `phi(t) := (m-t)_+` is convex, `S(g)` is convex on the compact convex polytope `P`. Its maximum is attained at an extreme point of `P`, where at least `r-1` inequalities `g_i >= 2` are active; hence the extreme gap vectors are exactly of the form `g^* = (2,...,2,h-2(r-1))` up to permutation/cyclic rotation. Evaluating at `g^*` gives

   `S(g) <= S(g^*) = S_max(h,m,r)`.

   Consequently, for every BAL P=AC word of length `h` with `f_AC=f_CA=r`,

   `V_AC <= V_max(h,m,r)` and `V_CA <= V_max(h,m,r)`.

4. *Sharpness and witnesses.* The maximum `V_max(h,m,r)` is attained on the class:
   - For `2<=r<=w-1`, the one-gap word `T_{w,r} = A C^{t+1} A^{t+1} C (AC)^{r-2}` (`t=w-r`) has its `r` AC transitions in one spacing-2 cluster (one gap `2(t+1)` and `r-1` gaps `2`), so `V_AC(T_{w,r}) = V_max(h,m,r)`. For `r=1` every BAL word has empty pair sum and `V_AC = V_max = 1/(h*m)-1/h^2`.
   - For `1<=r<=w-1`, the clumped word `S_{w,r} = A^{t+1} C^{t+1} (AC)^{r-1}` has its `r` CA transitions in one spacing-2 cluster, so `V_CA(S_{w,r}) = V_max(h,m,r)`.
   - Thus `max` over all BAL P=AC placements with fixed `(h,r)` of `V_AC` and of `V_CA` are both equal to `V_max(h,m,r)`, attained by different words for `r>=2`; in boundary71/72 notation `V_max = V_T_AC = V_S_CA`, while `V_T_CA = V_S_AC <= V_max`.

*Proof.* (1) Consecutive AC transitions cannot be at cyclic distance `0` or `1`: an AC transition at `p` forces `S[p]=A,S[p+1]=C`, so the next AC transition must occur at some `q>=p+2` after at least one CA transition in between; summing gaps around the circle gives `h`. (2) Let `J_p` be the set of `m` window starts `s` for which the AC transition at `p` lies in the window `[s,s+m)`, so `I_ac(s) = sum_{p in A} 1_{s in J_p}`. For two transitions at cyclic distance `delta`, `|J_p cap J_q| = f(h,m,delta)`. Averaging `I_ac(s)^2` over the `h` starts and subtracting `(r*m/h)^2` gives `V_AC = r/(h*m) + 2/(h*m^2) * sum_{unordered {p,q}} f(h,m,delta_{pq}) - r^2/h^2`. For an ordered pair `(p_i,p_j)` with clockwise arc `L_{ij}`, the two arcs are `L_{ij}` and `h-L_{ij}`, so `f(h,m,delta_{ij}) = (m-L_{ij})_+ + (m-L_{ji})_+`; summing over unordered pairs is the same as summing `(m-L_{ij})_+` over ordered pairs `i != j`. (3) An ordered pair at cyclic index difference `k` has clockwise arc equal to the sum of `k` consecutive gaps, so `sum_{i != j} (m-L_{ij})_+ = S(g)`. `phi` is convex; `S` is a sum of convex compositions with affine linear sums, hence convex. A convex function on a compact convex polytope attains a maximum at an extreme point (a maximum point is a convex combination of extreme points, and convexity bounds its value by the maximum over the extreme points). Extreme points of `P`: if fewer than `r-1` inequalities `g_i>=2` are tight, then at least one free direction in `sum g_i=h` preserves all inequalities, so the point is not extreme; with `r-1` tight inequalities, `g_i=2` for `r-1` indices and the remaining gap is `h-2(r-1)`, which is `>=2` because `r<=h/2=w`. At `g^*` the positions are `p_0+2(i-1)` (`i=1..r`, with the single big gap from `p_r` back to `p_0+h`), so an unordered pair at index difference `k` has cyclic distance `min(2k,h-2k)` and `f` depends only on this min-wrap distance, giving `sum_{unordered} f = sum_{k=1}^{r-1}(r-k) f(h,m,2k) = S_max(h,m,r)`. (4) For `T_{w,r}` the AC positions are `{-2i mod h:0<=i<=r-1}` exactly a spacing-2 cluster; for `S_{w,r}` the CA positions are `2w-2r+1+2j (0<=j<=r-1)` exactly a spacing-2 cluster [imported, Lemmas T-JOINT / R-CLUMPED-JOINT]. Hence they attain the compression maximum; for `r=1` the pair sum is empty. QED.

**Remark (comparison with boundary72).** At `L=1000,m=998,r=33,h=5550`, `V_max = 0.00015692506603844528` equals boundary72's `V_T_AC = V_S_CA`; the smaller value `0.00014575249250668444` equals `V_T_CA = V_S_AC`. Thus the `V_AC` worst case is `T_{2775,33}` and the `V_CA` worst case is `S_{2775,33}`; the worst-case value is the same in both channels after optimizing over placements.

## 4. Exact uniform singleton-AC/CA route-D Bernstein criterion over placements

Fix `L>=3, p=2, m=p*floor((L-1)/p)`, `h=2w>m`, and `1<=r<=w-1`, so `t:=w-r>=1`. Put `eps := |delta_AC|/(3*h^2) = 2*t/(3*h^2)` and define the uniform worst-case count

`N_uniform(h,L,r) := ln8192 * (2*(3*rho^2/m + V_max(h,m,r))/eps^2 + 2*(R^2+1)/(3*eps))`,

with budget `B(h,L) := c_B*h^4/L`.

**Proposition UNIFORM-PLACEMENT-CERT (exact whole-fixed-(h,r) placement-uniform route-D certificate).** [proved algebra + Lemma PLACEMENT-MAX + finite arithmetic]

1. *Exact uniform iff criterion (fixed h,L,r, both channels).* For the class of all BAL P=AC circular words of length `h` with `f_AC=f_CA=r`, every word is certified by the singleton-AC Lemma-CMB route-D Bernstein certificate using its exact `V_AC` if and only if `N_uniform(h,L,r) <= c_B*h^4/L`. The same iff criterion holds for the singleton-CA certificate using exact `V_CA`, and with the same value `N_uniform` because both channels have the same placement maximum `V_max`.
   - If `N_uniform <= B`, then `V_AC <= V_max` and `V_CA <= V_max` on every word in the class, so every word passes in both channels.
   - If `N_uniform > B`, then for `2<=r<=w-1` the one-gap witness `T_{w,r}` fails the AC certificate (`V_AC=V_max`) and the clumped witness `S_{w,r}` fails the CA certificate (`V_CA=V_max`); for `r=1` every word fails in both channels. Hence no all-word uniform certification of this fixed-`(h,r)` class by the exact singleton route-D Bernstein certificate holds at that point.

   In particular the exact certified whole-placement subclass for this certificate form is

   `{ BAL P=AC words S of length h=2w : 1<=f_AC=f_CA=r<=w-1, N_uniform(h,L,r) <= c_B*h^4/L }`

   (for fixed `L,p,m`), and outside it the uniform class property is fail-closed with the displayed witnesses.

2. *Explicit r=33 uniform fail-closed boundary and first whole-placement certified point (`L=1000,m=998,p=2`).* At `r=33`:
   - `h=5550` (`w=2775,t=2742`): `V_max = 0.00015692506603844528`, `ratio := N_uniform/budget = 1.0027334508238446 > 1`. Uniform certification fails for both channels; the explicit witnesses are `T_{2775,33} = A C^{2743} A^{2743} C (AC)^{31}` for AC and `S_{2775,33} = A^{2743} C^{2743} (AC)^{32}` for CA, each with exact certificate ratio `1.0027334508238446 > 1`. (At the same point the non-maximal pairs `S_{2775,33}` AC and `T_{2775,33}` CA have `V = 0.00014575249250668444`, ratio `0.9995700155620392 <= 1`, explaining why checking one placement alone can pass while the class is not uniform.)
   - `h=5552,5554,5556`: uniform ratios `1.0019858672088724`, `1.0012391161356013`, `1.0004931963726691`, all `> 1`.
   - `h=5558` (`w=2779,t=2746`): `V_max = 0.00015675000784397367`, ratio `0.999748106690982 <= 1`; therefore **every** BAL P=AC word of length `h=5558` with `r=33` is certified in both singleton-AC and singleton-CA channels, over all transition placements.
   - Finite scan `1000<=h<=9002` even, `h>m=998`: the uniform ratio is `>1` for all even `h<=5556` and `<=1` for all even `h>=5558`; uniform last fail `5556`, first pass `5558` (same boundary for AC and CA). All sampled larger even `h` (`6000,10000,50000,100000,10^6,10^7`) have ratio `<=1` (at `h=10^7`: `2.8466249952360106e-07`). At the boundary31 comparison point `h=2,133,096` the uniform ratio is `6.257385728712161e-06 <= 1`.

*Proof.* (1) is Lemma PLACEMENT-MAX plus the Lemma CMB route-D Bernstein inequality `N_needed_exact(V_pair) <= c_B*h^4/L` with `N_needed_exact` increasing in `V_pair`. (2) is finite arithmetic with the displayed constants (verifier block C), and direct window-count checks on `T_{2775,33}` and `S_{2775,33}` confirm the exact variances and both witness ratios. QED.

## 5. What this does not show

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No lower bound or impossibility for any statistic or algorithm; uniform failure at `h=5550..5556` is only for the exact singleton-AC/CA Lemma-CMB route-D Bernstein certificate form on the fixed-`(h,r)` class, with explicit witness words.
- No global `(h,L,r)` certification theorem beyond the exact per-instance criterion; no claim that `r=33` has a uniform monotone threshold for all arbitrarily large even `h` beyond the finite scan and sampled points listed (though the criterion itself applies at every `(h,L,r)`).
- No claim about other channels (e.g. combined AC+CA, AA+CC, mixed pairs), other statistics, or below-floor instances, and no claim that the explicit families `S_{w,r}, T_{w,r}` exhaust the possible `(D,d)` structures: they attain the worst-case variance extrema for fixed `(h,m,r)`, but arbitrary placements can have different joint `(D,d)` behavior.
- No claim for `L=2` (degenerate `m=0`), larger alphabets, or different run words `P != AC`.
- No Lean proof.

## 6. Verifier

[verify_506_bal_pairmeter_boundary73.py](verify_506_bal_pairmeter_boundary73.py) (stdlib, `python3 -I`). It checks: [A] constants and finite singleton V2 evaluations for AC/CA/AA; [B] Lemma PLACEMENT-MAX: exhaustive cyclic gap vectors for even `4<=h<=20` and all `r<=h/2` with selected `m` against `S_max` (including equality at the cluster gap vector), exhaustive balanced A/C circular words for small even `h` with direct window counts verifying `V_AC,V_CA <= V_max`, direct T/S checks `V_AC(T)=V_max`, `V_CA(S)=V_max`, `V_CA(T)=V_AC(S)<=V_max`, duality values, and direct-vs-formula checks; [C] explicit r=33 uniform boundary at `h=5550..5558` including direct window computations on `T_{2775,33}` and `S_{2775,33}` (max ratios `1.0027334508238446` fail, non-max ratios `0.9995700155620392` pass, `h=5558` uniforms `0.999748106690982` pass), small-h scan `1000<=h<=9002` with uniform last fail `5556`/first pass `5558` for both channels, sampled larger `h` through `10^7`, and the `h=2,133,096` value; [D] exact AC decomposition identity on sampled A/C-only words including T, clumped, arbitrary-gap and pure-alternation words; [L] local links and the no-closure marker. `--mutate` makes one block fail and exits 1.

## 7. Ledger

- Question: pick one concrete remaining BAL pair-meter gap/boundary not yet certified on optimal-noisy (boundary72 named non-clumped placements / uniform-in-placement statement or third pattern; boundary71 left arbitrary placements uncovered): give an exact certified subclass or fail-closed obstruction with explicit witness/constants (#506 M2).
- Result: exact placement-independent worst-case variance theorem over all BAL P=AC transition placements at fixed `(h,m,r)`: AC-transition gaps are `>=2` summing to `h`, the ordered-arc identity writes `V_AC = r/(hm)+2/(hm^2) sum_{i!=j}(m-L_ij)_+ - r^2/h^2`, and convexity of `(m-t)_+` bounds the pair sum by the extreme cluster value `S_max(h,m,r)=sum_{k=1}^{r-1}(r-k)f(h,m,2k)`, so `V_AC,V_CA <= V_max(h,m,r)` with equality attained by `T_{w,r}` for AC and `S_{w,r}` for CA. This gives exact uniform iff criterion `N_uniform(h,L,r)<=c_B h^4/L` for whole-fixed-(h,r) classes in both singleton channels, and explicit r=33 witnesses: at `L=1000,m=998,h=5550` uniform ratio `1.0027334508238446>1` with fail-closed `T_{2775,33}` (AC) and `S_{2775,33}` (CA), while non-max pairs pass (`0.9995700155620392`); at `h=5558` ratio `0.999748106690982<=1` certifies every BAL P=AC word of length 5558 with `r=33` in both channels over all placements; even scan `1000<=h<=9002` gives uniform last fail `5556`/first pass `5558`, and sampled larger even `h` through `10^7` pass. So the boundary72 non-uniformity is resolved in the exact worst-case-over-placements sense: uniform certification of the whole fixed-`(h,r)` class is possible exactly when the worst-case cluster variance fits the budget.
- Epistemic class: proved algebraic/combinatorial identities and convex compression bound, plus finite numerical instantiation/boundary checks.
- Assumptions: scope lock of #506 M2; imported Lemma PM/CMB, BAL-PAC-EXH, boundary31/32 AC spatial identities, and boundary71/72 clumped/one-gap formulas; fixed `P=AC,p=2` and route-D domain `1<=r<=w-1`.
- Evidence: this note, `python3 -I docs/research/verify_506_bal_pairmeter_boundary73.py`.
- Failed approaches: none attempted; the clumped-only check misses `T` for AC and the one-gap-only check misses `S` for CA, so the uniform statement requires the worst-case-over-placements bound rather than one witness placement.
- Recommended next packet: extend the exact worst-case-over-placements variance analysis to the combined AC+CA channel (or another mixed channel) at fixed `(h,m,r)`, or prove an `r`-uniform / asymptotic version of the `V_max` route-D criterion and compare it to the route-D floor, or move to a non-pair-indicator statistic on a below-floor BAL instance.
