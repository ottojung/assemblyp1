# BAL pair-meter boundary 77: full fixed-(h,r) scan of the exact uniform singleton-AC/CA route-D criterion at L=1000, m=998, h=5558, with explicit fail-closed witnesses at r=34 and comparison with the combined channel (#506 M2, epsilon=1/20)

**Status.** Exact small checked step: at the standard instance `L=1000`, `m=998`, `h=5558=2w` (`w=2779`), the exact uniform singleton-`AC`/`CA` route-D criterion (boundary73, Proposition `UNIFORM-PLACEMENT-CERT(1)`) certifies the whole fixed-`(h,r)` BAL P=AC placement class exactly for `1<=r<=33` (max ratio `0.999748106690982` at `r=33`) and fails from `r=34` (first fail `r=34`, ratio `1.0031576463100746 > 1`); explicit fail-closed witnesses `T_{2779,34}` (fails the singleton-`AC` certificate) and `S_{2779,34}` (fails the singleton-`CA` certificate). The comparison with boundary76's combined channel gives pass `r<=136` (max ratio `0.9992143681090208` at `r=136`) and first fail `r=137` (ratio `1.0101894212827789 > 1`). No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of common length L, the estimator receives neither h nor B, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. Only the M2 BAL pair-meter budget question below is in scope.

"BAL" here means the balanced-letter dominant-run single-letter-obstructed family in the XREP-RM sense ([bal-meter-506.md](bal-meter-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)): `P=AC`, `p=2`, `delta_A=delta_C=0`.

## 0. Question

[bal-pairmeter-boundary76-506.md](bal-pairmeter-boundary76-506.md) closed the exact balanced two-simplex compression maximum for the combined `AC+CA` channel and gave the full exact criterion scan at `L=1000,m=998,h=5558` (pass exactly `1<=r<=136`, first fail `r=137`). Its ledger recommends, among others, deriving the corresponding exact placement maximum for the singleton `AC`/`CA` channel and comparing with the combined channel; [bal-pairmeter-boundary73-506.md](bal-pairmeter-boundary73-506.md) proved the exact placement-independent worst-case `V_max(h,m,r)` over all BAL P=AC placements at fixed `(h,r)` (Lemma PLACEMENT-MAX) and the exact uniform singleton route-D criterion `N_uniform(h,L,r)<=c_B*h^4/L` (Proposition UNIFORM-PLACEMENT-CERT(1)), but instantiated it only at `r=33`. This note does the full fixed-(h,r) scan at the standard instance `L=1000,m=998,h=5558`: the exact criterion certifies the whole fixed-(h,r) placement class exactly for `1<=r<=33` (max ratio `0.999748106690982` at `r=33`) and fails from `r=34` (first fail `r=34`, ratio `1.0031576463100746 > 1`), with explicit fail-closed witnesses `T_{2779,34}` (fails the singleton-`AC` certificate) and `S_{2779,34}` (fails the singleton-`CA` certificate), and compares with the combined channel (pass `r<=136`, first fail `r=137`). No closure claim.

## 1. Sources

- [bal-pairmeter-boundary72-506.md](bal-pairmeter-boundary72-506.md) (one-gap family `T_{w,r}`, clumped/one-gap duality, r=33 fail-closed witness).
- [bal-pairmeter-boundary71-506.md](bal-pairmeter-boundary71-506.md) (all-r clumped exact `(D,d)` structure; `S_{w,r}`).
- [bal-pairmeter-boundary31-506.md](bal-pairmeter-boundary31-506.md) and [bal-pairmeter-boundary32-506.md](bal-pairmeter-boundary32-506.md) (singleton AC/CA route-D, telescoping identities, BAL P=AC alphabet exhaustion).
- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) (Lemma CMB / combined budget).
- [bal-meter-506.md](bal-meter-506.md) (Lemma PM, BAL witness).
- [bal-pairmeter-boundary73-506.md](bal-pairmeter-boundary73-506.md) (Lemma PLACEMENT-MAX, Proposition UNIFORM-PLACEMENT-CERT).
- [bal-pairmeter-boundary76-506.md](bal-pairmeter-boundary76-506.md) (combined `AC+CA` channel criterion and scan; comparison).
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

## 5. Exact scan at L=1000, m=998, h=5558

Fix `L=1000`, `p=2`, `m=998`, `h=5558=2w` with `w=2779`. For `1<=r<=w-1`, the exact criterion of Proposition `UNIFORM-PLACEMENT-CERT(1)` gives the ratio

`ratio(h,r) := N_uniform(h,L,r) / (c_B*h^4/L)`.

The finite scan over all `r=1..w-1` gives:

- pass exactly `1<=r<=33`; the maximum pass ratio is at `r=33` with `0.999748106690982 <= 1` (and `V_max(5558,998,33) = 0.00015675000784397367`).
- first fail `r=34` with uniform ratio `1.0031576463100746 > 1` (and `V_max(5558,998,34) = 0.00016625460834834523`).

Explicit witnesses at `r=34` (`t=2745`): the one-gap word `T_{2779,34} = A C^{2746} A^{2746} C (AC)^{32}` has `V_AC = V_max = 0.00016625460834834523` (so its singleton-`AC` certificate ratio is `1.0031576463100744 > 1`), while its `V_CA = 0.00015476139828553685` (ratio `0.999910534244741 <= 1`). The clumped word `S_{2779,34} = A^{2746} C^{2746} (AC)^{33}` has `V_CA = V_max = 0.00016625460834834523` (ratio `1.0031576463100744 > 1`) and `V_AC = 0.00015476139828553685` (ratio `0.999910534244741 <= 1`). At `r=33` the witnesses have `V_T_ac=V_S_ca=V_max=0.00015675000784397367` (ratio `0.999748106690982 <= 1`) and cross values `V_T_ca=V_S_ac=0.00014559351574227255` (ratio `0.9965984209303957 <= 1`).

Comparison with the combined channel (boundary76): at the same instance the combined `AC+CA` channel certifies `1<=r<=136` (max ratio `0.9992143681090208` at `r=136`) and first fails at `r=137` (ratio `1.0101894212827789 > 1`). Hence the singleton certified subclass `{1<=r<=33}` is strictly contained in the combined subclass `{1<=r<=136}`.

## 6. What this does not show

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No lower bound or impossibility for any statistic or algorithm; "fail-closed" concerns only the exact singleton route-D Bernstein certificate form at the displayed witnesses.
- No claim about other channels (e.g. the `AA+CC` route-A form) or other noise rates, `L=2`, larger alphabets, or a global uniform-in-`(h,L,r)` or runtime claim beyond the scope lock.
- The exact criterion is a placement-uniform statement at fixed `(h,r)`; it does not resolve the uniform-in-`h` boundary already recorded for `r=33` in boundary73.

## 7. Verifier

[verify_506_bal_pairmeter_boundary77.py](verify_506_bal_pairmeter_boundary77.py) (stdlib, `python3 -I`). It checks: [A] constants and finite channel `V2` (`V2({AC}) = V2({CA}) = rho^2 = 1.112029432...`); [B] Lemma PLACEMENT-MAX: exhaustive cyclic gap-vector enumeration for small parameters against the max-over-extreme-vectors value, exhaustive small A/C circular words with direct window counts verifying `V_AC <= V_max` and `V_CA <= V_max`, direct checks of the clumped/one-gap witness attainments, and the `r=33,h=5550..5558` uniform window; [C] the full fixed-(h,r) scan at `L=1000,m=998,h=5558` (pass exactly `1<=r<=33`, max pass ratio `0.999748106690982` at `r=33`, first fail `r=34` with ratio `1.0031576463100746 > 1`), the `r=33`/`r=34` variance and ratio constants, direct window counts on `T_{2779,34}` and `S_{2779,34}` (attaining `V_max` in the AC and CA channels respectively, cross values `0.00015476139828553685`, cross ratios `0.999910534244741 <= 1`), and the boundary76 combined-channel comparison constants (`0.9992143681090208`, `1.0101894212827789`); [D] the exact decomposition identity on sampled A/C-only words; [L] local links and the no-closure marker.

## 8. Ledger

- Question: pick one concrete remaining BAL pair-meter gap/boundary not yet certified on optimal-noisy (boundary76 left the exact uniform singleton-AC/CA route-D criterion un-instantiated over the full fixed-(h,r) range at the standard instance; boundary73 proved the exact placement maximum and the criterion but only instantiated it at `r=33`); give an exact certified subclass or fail-closed obstruction with explicit witness/constants (#506 M2).
- Result: at `L=1000,m=998,h=5558`, the exact uniform singleton route-D criterion certifies the whole fixed-(h,r) placement class exactly for `1<=r<=33` (max ratio `0.999748106690982` at `r=33`) and fails from `r=34` (first fail ratio `1.0031576463100746 > 1`); explicit fail-closed witnesses `T_{2779,34}` (fails the singleton-AC certificate) and `S_{2779,34}` (fails the singleton-CA certificate), with cross-channel ratios `0.999910534244741 <= 1`. Comparison with boundary76's combined channel: pass `r<=136`, first fail `r=137`.
- Epistemic class: exact algebraic criterion (boundary73 Proposition UNIFORM-PLACEMENT-CERT(1)) plus finite numerical instantiation/witness checks at the standard instance.
- Assumptions: scope lock of #506 M2; imported Lemma PLACEMENT-MAX, Proposition UNIFORM-PLACEMENT-CERT(1), Lemma PM/CMB route-D machinery, and boundary31/32 route-D domain (`1<=r<=w-1`).
- Evidence: this note, `python3 -I docs/research/verify_506_bal_pairmeter_boundary77.py`.
- Failed approaches: none new; the combined-channel and singleton-channel criteria were already derived in boundary74/75/76 and boundary73 respectively, and only the full fixed-(h,r) scan at the standard instance was missing.
- Recommended next packet: extend the exact uniform criterion to a combined channel or statistic outside the current pair-indicator route-D form, or move to a non-pair-indicator statistic on a below-floor BAL instance.
- Branch and commit: branch `506-s51-bal-pairmeter-boundary77-20270101`, commit `research: BAL pair-meter boundary77 (#506 M2)`.
