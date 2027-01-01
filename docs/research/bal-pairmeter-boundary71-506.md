# BAL pair-meter boundary 71: all-r clumped exact (D,d) joint structure and r=33 singleton-AC/CA route-D certificate on BAL P=AC (#506 M2, epsilon=1/20)

**Status.** Exact small checked step (certified subclass plus all-r structural formula for the clumped BAL P=AC family: exact `(D,d)` joint structure for every `1<=r<=w-1`, with new explicit r=33 threshold/slack). No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of common length L, the estimator receives neither h nor B, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. Only the M2 BAL pair-meter budget question below is in scope.

"BAL" here means the balanced-letter dominant-run single-letter-obstructed family in the XREP-RM sense ([bal-meter-506.md](bal-meter-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)): `P=AC`, `p=2`, `delta_A=delta_C=0`.

## 0. Question

[bal-pairmeter-boundary70-506.md](bal-pairmeter-boundary70-506.md) certified the r=32 clumped subclass and recommended: either extend the exact `(D,d)` joint-structure computation to fixed `r=33`, or establish a bounded-r family formula/argument, or move to a non-pair-indicator statistic. This note does both clumped-family parts at once: it derives the exact `(D,d)` joint structure for **every** `r` in the clumped family `S_{w,r}=A^{w-r+1}C^{w-r+1}(AC)^{r-1}` (`1<=r<=w-1`), and extracts the concrete new `r=33` singleton-AC/CA route-D Bernstein certificate at the boundary31 comparison point and at the small-h threshold. This is still a certified subclass of BAL-AC (`f_AC=f_CA=r`) and not a closure of BAL or milestone 2.

## 1. Sources

- [bal-pairmeter-boundary70-506.md](bal-pairmeter-boundary70-506.md) (r=32 clumped exact (D,d) structure).
- [bal-pairmeter-boundary69-506.md](bal-pairmeter-boundary69-506.md) (r=31 clumped exact (D,d) structure).
- [bal-pairmeter-boundary31-506.md](bal-pairmeter-boundary31-506.md) (singleton AC route-D; Lemma AC-SV / CS bound).
- [bal-pairmeter-boundary32-506.md](bal-pairmeter-boundary32-506.md) (whole BAL P=AC class / alphabet exhaustion; CA route-D).
- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) (Lemma CMB / combined budget).
- [bal-meter-506.md](bal-meter-506.md) (Lemma PM, BAL witness).
- [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) (XREP-RM BAL family context).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock).

## 2. Setup

Use Lemma PM/CMB notation [imported]. Fix `P=AC`, `p=2`, `rho = 3307/3136`, `R = 59/56`, `c_B = 1/52500`, `ln8192 := ln(8192)`, `L >= 3`, `m = p*floor((L-1)/p) >= 2`. For `S` a BAL P=AC circular word of length `h=2w>=4`, `1<=t<=w-1`, Lemma BAL-PAC-EXH gives `f_AA=f_CC=t`, `f_AC=f_CA=w-t`, `n_AC=n_CA=1`, `delta_AC = p*f_AC - n_AC*h = -2t != 0` [imported, boundary31/32].

For an A/C-only window, write `x_i := 1_{S_i=='A'}`, `D(s) := cnt_{AA+CC}(s,m)/m - f_{AA+CC}/h`, `d(s) := cnt_AC(s,m)-cnt_CA(s,m) = x_s-x_{s+m} in {-1,0,1}` (telescoping identity, Lemma AC-TELE, boundary31/32, [imported]; the clumped subclass has `r` AC/CA transitions but the window difference is still in `{-1,0,1}`). The exact singleton-AC decomposition is

`V_AC = V_{AA+CC}/4 - E_s[D(s)*d(s)]/(2m) + E_s[d(s)^2]/(4m^2)`.

Boundary31/32 uses generic control (`V_{AA+CC} <= t/(h*m)` plus Cauchy-Schwarz/`|d|` control) to obtain the class-level t_star threshold. Boundary39-70 use exact `(D,d)` structure on the clumped family at fixed `r=1..32`; here we give the exact structure for every `r` and specialize to `r=33`.

## 3. General clumped subclass and exact (D,d) joint structure

**Definition (clumped BAL P=AC subclass `S_{w,r}`).** For integers `w>=2` and `1<=r<=w-1`, set `t := w-r` and

`S_{w,r} := A^{t+1} C^{t+1} (AC)^{r-1}`,

of length `h=2w>=4`, with `f_AA=f_CC=t` and `f_AC=f_CA=r`. Its specializations are `S_{w,1}=A^w C^w`, the boundary69 family at `r=31`, and the boundary70 family at `r=32`.

For any integer `delta`, define the circular overlap count

`f(h,m,delta) := max(0,m-delta0) + max(0,m-(h-delta0))`, `delta0 := min(delta mod h, (-delta) mod h)`.

Empty sums below are interpreted as zero.

**Lemma R-CLUMPED-JOINT (exact (D,d) structure on every `S_{w,r}`).** [proved] For `S_{w,r}`, `h=2w`, `t=w-r`, `w>=2`, `1<=r<=w-1`, and any window length `1<=m<h`:

1. *Boundary indicators and cyclic distances.* The `r` AC transition positions are `a0=w-r` and `P_j=2w-2r+2+2j` for `j=0..r-2` (`r-1` periodic points). The `r` CA transition positions are `Q_j=2w-2r+1+2j` for `j=0..r-1` (`r` periodic points). With `f(h,m,delta)` evaluated by its min-wrap convention, the pairwise cyclic-distance multiset decomposes as:
   - `P-P`: distance `2k` with multiplicity `r-1-k`, `k=1..r-2` (for `r>=3`; empty for `r<=2`);
   - `a0-P`: distances `w-r+2+2j`, `j=0..r-2`, each once;
   - `Q-Q`: distance `2k` with multiplicity `r-k`, `k=1..r-1`;
   - `P-Q`: distance `2k-1` with multiplicity `2(r-k)`, `k=1..r-1`;
   - `a0-Q`: distances `w-r+1+2j`, `j=0..r-1`, each once.
   The `r(r-1)/2` AC pairs, `r(r-1)/2` CA pairs, and `r^2` cross pairs are accounted for by these multiplicities.

2. *Exact variances and joint moments.* Define the finite sums

`S_AC(r) := sum_{k=1}^{r-2} (r-1-k) f(h,m,2k) + sum_{j=0}^{r-2} f(h,m,w-r+2+2j)`,

`S_CA(r) := sum_{k=1}^{r-1} (r-k) f(h,m,2k)`,

`S_X(r)  := sum_{k=1}^{r-1} 2(r-k) f(h,m,2k-1) + sum_{j=0}^{r-1} f(h,m,w-r+1+2j)`.

Then
   - `V_AC = V_clump_AC(h,m,w,r) := r/(h*m) + 2*S_AC(r)/(h*m^2) - r^2/h^2`.
   - `V_CA = V_clump_CA(h,m,r) := r/(h*m) + 2*S_CA(r)/(h*m^2) - r^2/h^2`.
   - `E_s[I_ac^2] = r*m/h + 2*S_AC(r)/h`.
   - `E_s[I_ca^2] = r*m/h + 2*S_CA(r)/h`.
   - `E_s[I_ac*I_ca] = S_X(r)/h`.
   - `E_s[d(s)^2] = E[I_ac^2] - 2*E[I_ac*I_ca] + E[I_ca^2]`.
   - `E_s[D(s)*d(s)] = -(E[I_ac^2]-E[I_ca^2])/m = 2*(sum_{k=1}^{r-1} f(h,m,2k) - sum_{j=0}^{r-2} f(h,m,w-r+2+2j))/(h*m)`.
   - `V_{AA+CC} = V_AC + V_CA + 2*(E[I_ac*I_ca]/m^2 - r^2/h^2) = 4*(V_AC + E[D*d]/(2m) - E[d^2]/(4m^2))`.

3. *Exact decomposition (no Cauchy-Schwarz loss).* `V_AC = V_{AA+CC}/4 - E[D*d]/(2m) + E[d^2]/(4m^2)` holds exactly (identity), and the symmetric CA decomposition holds with `d_C=-d`.

4. *Specialization and slack over the boundary31 CS bound.* The boundary31/32 Cauchy-Schwarz bound `V_AC <= B_CS := (sqrt(V_{AA+CC})/2 + 1/(2m))^2` (using `|d|<=1`, valid for all A/C-only words regardless of `r`) holds on every `S_{w,r}` but is slack. At `L=1000, m=998, h=2,133,096` (`w=1,066,548`), the general formulas at `r=31` and `r=32` reproduce the boundary69/70 values, and at `r=33` (`t=1,066,515`) give `V_AC = 4.7097365710795373e-07`, `V_CA = 5.00043039405456e-07`, `V_{AA+CC} = 1.9410939097517898e-06`, `B_CS = 1.434288240514524e-06`, so `B_CS/V_AC ≈ 3.0453682894323006` and `B_CS/V_CA ≈ 2.868329578629616`. (The actual-V_{AA+CC} CS bound is ~3.05x looser than exact `V_AC` and ~2.87x looser than `V_CA` on this r=33 point.)

*Proof.* (1) The word `A^{t+1}C^{t+1}(AC)^{r-1}` has its first AC transition at the end of the initial A-run, index `t=w-r`, and its remaining `r-1` AC transitions at the starts of the `(AC)` blocks, `2t+2+2j=2w-2r+2+2j`, `j=0..r-2`. Its `r` CA transitions are at the end of the initial C-run and at each block's C-to-A boundary (including the cyclic wrap for `r=1`), giving `2t+1+2j=2w-2r+1+2j`, `j=0..r-1`. The periodic blocks have `r-1` and `r` equally spaced points of spacing `2`, giving distance `2k` with multiplicities `(r-1)-k` (`1<=k<=r-2`) and `r-k` (`1<=k<=r-1`). The outlier distances are `P_j-a0 = (2w-2r+2+2j)-(w-r)=w-r+2+2j` and `Q_j-a0 = w-r+1+2j`. For cross periodic pairs, `Q_l-P_j=2(l-j)-1`: for each `k=1..r-1`, the solutions of `l-j=k` and `l-j=1-k` each number `r-k` (indices in range `0<=j<=r-2`, `0<=l<=r-1`), hence total multiplicity `2(r-k)` for distance `2k-1`. (For `k=1`, `l-j=0` gives `r-1` pairs; for `k=r-1`, `l-j=r-1` gives one and `l-j=2-r` gives one, total two, matching `2(r-k)=2`.) The overlap formula is the standard circular two-indicator intersection count. (2) For `r` 0/1 indicators with pairwise distances `delta_{pq}`, `E[(sum I_p)^2]=r*m/h + 2*sum_{p<q} f(h,m,delta_{pq})/h`, hence `Var(sum I_p/m)=r/(h*m)+2*sum_{p<q} f(h,m,delta_{pq})/(h*m^2)-r^2/h^2`; substituting the distance multisets gives the displayed formulas. Since `I_{AA+CC}=m-I_ac-I_ca` and `f_{AA+CC}=h-2r`, `D=r/h-(I_ac+I_ca)/m` and `E[D*d]=-(E[I_ac^2]-E[I_ca^2])/m`; substituting the self-overlap sums gives the displayed formula, and the second equality follows from `S_CA(r)-S_AC(r)=sum_{k=1}^{r-1} f(h,m,2k)-sum_{j=0}^{r-2} f(h,m,w-r+2+2j)`. The two `V_{AA+CC}` formulas are the direct variance expansion and the AC decomposition identity. (3) is algebraic. (4) is the boundary31 CS bound and the stated evaluations (verifier blocks B/C). QED.

## 4. Improved singleton-AC/CA route-D Bernstein certificate on the clumped family

For `S_{w,r}` (`t=w-r`), the singleton-AC (or CA) precision target is `eps = |delta_AC|/(3*h^2) = 2*t/(3*h^2)`. Using the exact `V_AC` (or `V_CA`) from Lemma R-CLUMPED-JOINT, the Lemma-CMB route-D Bernstein sufficient condition is

`N_needed_exact(h,L;pair) <= c_B*h^4/L`,

where

`N_needed_exact(h,L;pair) := ln8192 * (2*(3*rho^2/m + V_clump^{(pair)}) / eps^2 + 2*(R^2+1)/(3*eps))`, `V_clump^{(AC)} = V_clump_AC(h,m,w,r)`, `V_clump^{(CA)} = V_clump_CA(h,m,r)`, `eps=2*(w-r)/(3*h^2)`.

**Proposition R-CLUMPED-EXACT (exact (D,d)-structure certificate on the clumped family).** [proved algebra + finite arithmetic]

1. *Per-instance exact criterion (all `r`).* For fixed `L>=3, p=2, m=p*floor((L-1)/p)`, every clumped word `S_{w,r}=A^{w-r+1}C^{w-r+1}(AC)^{r-1}` (`w>=2`, `1<=r<=w-1`, `h=2w`, `t=w-r`) is certified by the singleton-AC/CA Lemma-CMB route-D Bernstein certificate using exact `V_AC` or exact `V_CA` whenever the corresponding inequality `N_needed_exact(h,L;pair) <= c_B*h^4/L` holds. This criterion is exact for the exact-variance Bernstein bound (no generic `V_{AA+CC}` or Cauchy-Schwarz loss is used).

2. *Concrete new r=33 comparison at the boundary31-empty class-level point.* At `L=1000, p=2, m=998, h=2,133,096` (`w=1,066,548`, `t=1,066,515` for `r=33`, just above `H_D`): the boundary31/32 class-level CS `t_star` is `t_star_AC_CS = 64,492,651 > 1,066,515` (empty on the whole BAL-AC range at this `h`), so the class-level CS certificate is empty for `S_{w,33}` at this point. The exact `(D,d)`-structure certificate is certified for AC with ratio `N_needed_exact/budget = 6.2573313232507315e-06` and for CA with ratio `N_needed_exact/budget = 6.257385728712161e-06`. The level-2 CS bound with actual `V_{AA+CC}` is also certified at this point (ratio `6.259134236497272e-06`) but is ~3.05x looser than exact `V_AC` (~2.87x for CA).

3. *Small-h exact boundary for the r=33 subclass (`L=1000, m=998, h>m`).* Over even `h` with `h>m`, the exact r=33 singleton-AC certificate has its last fail-closed point at `h=5548` and first certified point at `h=5550`; the exact r=33 singleton-CA certificate has its last fail-closed point at `h=5556` and first certified point at `h=5558` (CA is slightly tighter at this fixed `h`). Both are certified at all sampled larger even `h` (6000, 10000, 50000, 100000, `10^6`, `10^7`). (Finite arithmetic; no asymptotic claim beyond the sampled/explicit values stated.)

4. *Continuity and meaning of the improvement.* At `r=31` and `r=32`, the general formulas reproduce the boundary69/70 exact values. The improvement over boundary31/32 is in spatial-variance control: boundary31/32's class-level threshold uses generic `V_{AA+CC} <= t/(h*m)` plus Cauchy-Schwarz/`|d|` control, which is far looser than the actual clumped `(D,d)` joint structure. On the actual r=33 word the actual-`V_{AA+CC}` CS variance bound is also ~3.05x looser than exact `V_AC` (~2.87x for `V_CA`) because it does not use the actual `r^2`-pair cross structure. The channel constants, run word form, pair, budget, and route-D form are unchanged.

*Proof.* (1) is Bernstein/CMB with the exact `V_AC`/`V_CA` from Lemma R-CLUMPED-JOINT. (2),(3) are finite arithmetic (verifier block C). (4) is the coefficient/ratio comparison and the r=31/32 specialization check (verifier blocks B/C). QED.

## 5. What this does not show

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No whole-BAL-class replacement of the boundary31/32 CS bound. Lemma R-CLUMPED-JOINT applies to the explicit clumped run word `A^{t+1}C^{t+1}(AC)^{r-1}` for every `r`, not to arbitrary BAL P=AC words with the same pair counts `(f_AC=f_CA=r)`; general transition placements are not covered.
- No uniform-in-`r` certification theorem on all `(h,L,r)` ranges. Proposition R-CLUMPED-EXACT is a per-instance inequality; the displayed numerical checks cover the r=33 comparison point, the stated small-h boundary, and the listed sampled larger `h`. No claim that r=33 is worst-case for singleton AC/CA.
- No claim that every below-class-level-threshold BAL P=AC word is certified by some other exact joint-structure argument.
- No direct `h`-recovery without the PM(6) winding-count/`C,p` contract.
- No claim for `L=2` (degenerate `m=0` outside route-D meter domain) or for larger alphabets / different run words.
- No Lean proof.

## 6. Verifier

[verify_506_bal_pairmeter_boundary71.py](verify_506_bal_pairmeter_boundary71.py) (stdlib, `python3 -I`). It checks: [A] constants and finite singleton V2 evaluations for AC/CA/AA; [B] general-r clumped structure (`A^{w-r+1}C^{w-r+1}(AC)^{r-1}`, counts, AC/CA positions and exact distance multisets for every `1<=r<=w-1` with `w<=30`, direct-vs-closed-form variances/joint moments/decomposition on 749 `(w,r,m)` triples, fixed-`m=998` direct and formula-only r=33 instances, and r=31/32 specialization to boundary69/70 values); [C] class-level boundary31 CS t_star empty-vs-exact-certified comparison for r=33 at `h=2,133,096` (AC/CA ratios `6.2573313232507315e-06` / `6.257385728712161e-06`; actual-V_{AA+CC} CS ratio `6.259134236497272e-06`, ~3.05x/~2.87x looser), small-h thresholds AC last fail 5548 / first pass 5550 and CA last fail 5556 / first pass 5558 (over `h>m`), and sampled larger-h certification through `h=10^7`; [D] exact AC decomposition identity on sampled A/C-only words; [L] local links and the no-closure marker. `--mutate` makes one block fail and exits 1.

## 7. Ledger

- Question: pick one concrete remaining BAL pair-meter gap/boundary not yet certified on optimal-noisy (boundary70 certified fixed r=32 and left `r>=33` / a bounded-or-all-r family argument open); provide an exact certified subclass or fail-closed obstruction with explicit witness/constants (#506 M2).
- Result: exact all-r clumped-family `(D,d)` structure plus certified r=33 subclass with improved constant/threshold. On `S_{w,r}=A^{w-r+1}C^{w-r+1}(AC)^{r-1}` (`h=2w, t=w-r, 1<=r<=w-1`), AC positions are `a0=w-r` plus `r-1` periodic points and CA positions are `r` periodic points, with exact distance multisets giving the finite sums `S_AC(r), S_CA(r), S_X(r)` and closed forms `V_AC=r/(h*m)+2*S_AC(r)/(h*m^2)-r^2/h^2`, `V_CA=r/(h*m)+2*S_CA(r)/(h*m^2)-r^2/h^2`, `E[D*d]=-(E[I_ac^2]-E[I_ca^2])/m`, and the exact AC decomposition identity. At `L=1000,m=998,h=2,133,096` with `r=33` (`t=1,066,515`) the class-level boundary31 CS t_star is empty (`64,492,651 > 1,066,515`) while the exact-structure singleton-AC/CA route-D Bernstein certificate is certified (AC ratio `6.2573313232507315e-06`, CA ratio `6.257385728712161e-06`; actual-`V_{AA+CC}` CS ratio `6.259134236497272e-06`, ~3.05x/~2.87x looser). For `L=1000,m=998` (over `h>m`) the exact r=33 AC certificate has last fail 5548 / first pass 5550 and the CA certificate has last fail 5556 / first pass 5558 (sampled larger h certified through `10^7`). The general formulas specialize to the boundary69/70 r=31/32 values.
- Epistemic class: proved algebraic identities/decomposition and finite numerical instantiation/boundary checks.
- Assumptions: scope lock of #506 M2; imported Lemma PM/CMB, boundary31/32 AC spatial identities and BAL-PAC-EXH; clumped family restriction `S_{w,r}`.
- Evidence: this note, `python3 -I docs/research/verify_506_bal_pairmeter_boundary71.py`.
- Failed approaches: none attempted beyond the exact `(D,d)` joint-structure route; the class-level CS threshold remains fail-closed at the comparison point and is strictly looser than the exact-structure certificate. General BAL P=AC transition placements outside the clumped word are not addressed by this formula.
- Recommended next packet: either prove a uniform-in-r/placement bound or exhibit a fail-closed obstruction for non-clumped BAL P=AC transition patterns (arbitrary placement of `r` AC/CA transitions at fixed `(h,m,t)`), or move to a non-pair-indicator statistic on a below-floor BAL instance with an explicit budget comparison.
