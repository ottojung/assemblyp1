# BAL pair-meter boundary 72: non-clumped one-gap BAL P=AC placement, exact (D,d) structure and r=33 singleton-AC fail-closed obstruction (#506 M2, epsilon=1/20)

**Status.** Exact small checked step (non-clumped family exact `(D,d)` structure plus explicit fail-closed obstruction for one named certificate form at one explicit witness and constants). No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of common length L, the estimator receives neither h nor B, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. Only the M2 BAL pair-meter budget question below is in scope.

"BAL" here means the balanced-letter dominant-run single-letter-obstructed family in the XREP-RM sense ([bal-meter-506.md](bal-meter-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)): `P=AC`, `p=2`, `delta_A=delta_C=0`.

## 0. Question

[bal-pairmeter-boundary71-506.md](bal-pairmeter-boundary71-506.md) derived the exact `(D,d)` joint structure on the clumped BAL P=AC subclass `S_{w,r}=A^{w-r+1}C^{w-r+1}(AC)^{r-1}` for every `r`, and certified the `r=33` singleton-AC/CA route-D Bernstein boundary (`L=1000,m=998`: AC last fail `5548` / first pass `5550`; CA last fail `5556` / first pass `5558`). Its recommendation asks for a uniform-in-placement statement or an explicit fail-closed obstruction on **non-clumped** BAL P=AC transition placements.

This note does one small exact step in that direction. It defines a second explicit non-clumped BAL P=AC family with one enlarged transition gap,

`T_{w,r} := A C^{t+1} A^{t+1} C (AC)^{r-2}`, `t=w-r`, `h=2w`, `2<=r<=w-1`,

computes its exact `(D,d)` joint structure, and proves an exact duality with the clumped family: `T_{w,r}` swaps the AC and CA exact variance pair relative to `S_{w,r}`. As an explicit consequence, at `L=1000,p=2,m=998,h=5550,r=33` (`w=2775,t=2742`) the non-clumped word

`T_{2775,33} = A C^{2743} A^{2743} C (AC)^{31}`

is **fail-closed** for the exact singleton-AC route-D Bernstein certificate (`N_needed_exact/budget = 1.0027334508238446 > 1`), while the clumped word `S_{2775,33}=A^{2743}C^{2743}(AC)^{32}` is certified by the same certificate at the same `(h,L,r,t)` (`ratio = 0.9995700155620392 <= 1`). Thus the clumped AC threshold `5550` is not placement-uniform over BAL P=AC words with the same `(h,L,r,t)`. This is a fail-closed obstruction for this explicit certificate form and witness, not a general lower bound or closure.

## 1. Sources

- [bal-pairmeter-boundary71-506.md](bal-pairmeter-boundary71-506.md) (all-r clumped exact `(D,d)` structure; r=33 AC/CA threshold).
- [bal-pairmeter-boundary70-506.md](bal-pairmeter-boundary70-506.md) (r=32 clumped exact structure).
- [bal-pairmeter-boundary31-506.md](bal-pairmeter-boundary31-506.md) (singleton AC route-D; Lemma AC-SV / CS bound).
- [bal-pairmeter-boundary32-506.md](bal-pairmeter-boundary32-506.md) (whole BAL P=AC class / alphabet exhaustion; CA route-D).
- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) (Lemma CMB / combined budget).
- [bal-meter-506.md](bal-meter-506.md) (Lemma PM, BAL witness).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock).

## 2. Setup

Use Lemma PM/CMB notation [imported]. Fix `P=AC`, `p=2`, `rho = 3307/3136`, `R = 59/56`, `c_B = 1/52500`, `ln8192 := ln(8192)`, `L >= 3`, `m = p*floor((L-1)/p) >= 2`. For a BAL P=AC circular word of length `h=2w>=4`, Lemma BAL-PAC-EXH gives `f_AA=f_CC=t`, `f_AC=f_CA=w-t`, `n_AC=n_CA=1`, `delta_AC = p*f_AC - n_AC*h = -2t != 0` [imported, boundary31/32].

For an A/C-only window, write `x_i := 1_{S_i=='A'}`, `D(s) := cnt_{AA+CC}(s,m)/m - f_{AA+CC}/h`, `d(s) := cnt_AC(s,m)-cnt_CA(s,m) = x_s-x_{s+m} in {-1,0,1}` (telescoping identity, Lemma AC-TELE, boundary31/32, [imported]). The exact singleton-AC decomposition is

`V_AC = V_{AA+CC}/4 - E_s[D(s)*d(s)]/(2m) + E_s[d(s)^2]/(4m^2)`.

For any integer `delta`, define the circular overlap count

`f(h,m,delta) := max(0,m-delta0) + max(0,m-(h-delta0))`, `delta0 := min(delta mod h, (-delta) mod h)`.

## 3. Non-clumped one-gap family and exact (D,d) joint structure

**Definition (one-gap BAL P=AC family `T_{w,r}`).** For integers `w>=3` and `2<=r<=w-1`, put `t := w-r` (so `t>=1`) and

`T_{w,r} := A C^{t+1} A^{t+1} C (AC)^{r-2}`,

of length `h=2w`, with `f_AA=f_CC=t`, `f_AC=f_CA=r`. Its transition positions are visibly different from the clumped word `S_{w,r}=A^{t+1}C^{t+1}(AC)^{r-1}`: in `T_{w,r}` the `r` AC transitions form one spacing-2 cluster, while in `S_{w,r}` the AC transitions are one outlier plus `r-1` periodic points (the two families exchange the roles of AC and CA clusters).

**Lemma T-JOINT (exact (D,d) structure on `T_{w,r}`).** [proved] For `T_{w,r}`, `h=2w`, `t=w-r`, `w>=3`, `2<=r<=w-1`, and any window length `1<=m<h`:

1. *Boundary indicators and cyclic distances.* The `r` AC transition positions are

   `A_T := { -2i mod h : 0<=i<=r-1 } = {0} union {2t+2+2k : 0<=k<=r-2}`.

   The `r` CA transition positions are the outlier `b0 := t+1 = w-r+1` together with the `r-1` spacing-2 cluster

   `Q_T := { -1-2j mod h : 0<=j<=r-2 } = {2t+3+2k : 0<=k<=r-2}`.

   Their pairwise cyclic-distance multisets are:
   - `A_T-A_T`: offset `2k` with multiplicity `r-k`, `k=1..r-1`;
   - `Q_T-Q_T`: offset `2k` with multiplicity `r-1-k`, `k=1..r-2` (for `r>=3`; empty for `r=2`);
   - `b0-Q_T`: offsets `w-r+2+2j`, `j=0..r-2`, each once;
   - `A_T-Q_T`: combined signed offsets `2(i-m)-1` give offset `2k-1` with multiplicity `2(r-k)`, `k=1..r-1`;
   - `A_T-{b0}`: offsets `w-r+1+2j`, `j=0..r-1`, each once.

2. *Exact variances and joint moments.* Define the finite sums

`S_AC^T(r) := sum_{k=1}^{r-1} (r-k) f(h,m,2k)`,

`S_CA^T(r) := sum_{k=1}^{r-2} (r-1-k) f(h,m,2k) + sum_{j=0}^{r-2} f(h,m,w-r+2+2j)`,

`S_X^T(r)  := sum_{k=1}^{r-1} 2(r-k) f(h,m,2k-1) + sum_{j=0}^{r-1} f(h,m,w-r+1+2j)`.

Then
   - `V_AC = V_T_AC(h,m,w,r) := r/(h*m) + 2*S_AC^T(r)/(h*m^2) - r^2/h^2`.
   - `V_CA = V_T_CA(h,m,w,r) := r/(h*m) + 2*S_CA^T(r)/(h*m^2) - r^2/h^2`.
   - `E_s[I_ac^2] = r*m/h + 2*S_AC^T(r)/h`.
   - `E_s[I_ca^2] = r*m/h + 2*S_CA^T(r)/h`.
   - `E_s[I_ac*I_ca] = S_X^T(r)/h`.
   - `E_s[d(s)^2] = E[I_ac^2] - 2*E[I_ac*I_ca] + E[I_ca^2]`.
   - `E_s[D(s)*d(s)] = -(E[I_ac^2]-E[I_ca^2])/m = 2*(S_CA^T(r)-S_AC^T(r))/(h*m)`.
   - `V_{AA+CC} = V_AC + V_CA + 2*(E[I_ac*I_ca]/m^2 - r^2/h^2) = 4*(V_AC + E[D*d]/(2m) - E[d^2]/(4m^2))`.

3. *Exact duality with the clumped family `S_{w,r}`.* With `S_AC(r), S_CA(r), S_X(r)` as in Lemma R-CLUMPED-JOINT of boundary71,

`S_AC^T(r) = S_CA(r)`, `S_CA^T(r) = S_AC(r)`, `S_X^T(r) = S_X(r)`,

and therefore
   - `V_T_AC = V_S_CA`, `V_T_CA = V_S_AC`;
   - `E_s[I_ac^2]^T = E_s[I_ca^2]^S`, `E_s[I_ca^2]^T = E_s[I_ac^2]^S`, `E_s[I_ac*I_ca]^T = E_s[I_ac*I_ca]^S`;
   - `E_s[d(s)^2]^T = E_s[d(s)^2]^S`, `E_s[D*d]^T = -E_s[D*d]^S`, `V_{AA+CC}^T = V_{AA+CC}^S`.

4. *Exact decomposition (no Cauchy-Schwarz loss).* `V_AC = V_{AA+CC}/4 - E[D*d]/(2m) + E[d^2]/(4m^2)` holds exactly, and the symmetric CA decomposition holds with `d_C=-d`.

*Proof.* (1) In `T_{w,r}=A C^{t+1} A^{t+1} C(AC)^{r-2}`, AC transitions occur at position `0` (end of the initial single `A`), at `2t+2` (end of the long `A^{t+1}`), and at the `r-2` tail `A`s at `2t+4+2j`, `j=0..r-3`; these are `{-2i mod h: 0<=i<=r-1}`. CA transitions occur at `t+1` (end of the long `C^{t+1}`), at `2t+3` (end of the single `C` before the tail), and at the `r-2` tail `C`s `2t+5,2t+7,...,h-1`; these are `{b0} union {-1-2j mod h: 0<=j<=r-2}`. The spacing-2 clusters have the standard distance multiplicities. The outlier distances are `b0-(-2i) = t+1+2i = w-r+1+2i` and `(-1-2j)-b0 = -w+r-2-2j` (same multiset as `w-r+2+2j`, `j=0..r-2` by `f(-delta)=f(delta)`). For cross `A_T`-`Q_T`, `Q_j-A_i = 2(i-j)-1`; for each `k=1..r-1` there are `r-k` index pairs with offset `+(2k-1)` and `r-k` with offset `-(2k-1)`, hence total `2(r-k)`. (2) For `r` 0/1 indicators with pairwise distances `delta_{pq}`, `E[(sum I_p)^2]=r*m/h + 2*sum_{p<q} f(h,m,delta_{pq})/h`; `Var(sum I_p/m)=r/(h*m)+2*sum_{p<q} f(h,m,delta_{pq})/(h*m^2)-r^2/h^2`. Substituting the AC/CA/cross distance multisets gives the displayed formulas. Since `I_{AA+CC}=m-I_ac-I_ca` and `f_{AA+CC}=h-2r`, `D=r/h-(I_ac+I_ca)/m` and `E[D*d]=-(E[I_ac^2]-E[I_ca^2])/m`. (3) Comparing the finite sums with Lemma R-CLUMPED-JOINT (1) of boundary71 gives the three equalities: the clumped `S_CA(r)` is `sum_{k=1}^{r-1}(r-k)f(2k)`, the clumped `S_AC(r)` is `sum_{k=1}^{r-2}(r-1-k)f(2k)+sum_{j=0}^{r-2}f(w-r+2+2j)`, and the clumped `S_X(r)` is the same cross sum as `S_X^T(r)`. The moment identities follow immediately; `E[D*d]` changes sign because `E[I_ac^2]-E[I_ca^2]` changes sign. (4) is the exact identity for any A/C-only word (Lemma AC-SV in boundary31) and is also verified directly in the verifier. QED.

## 4. Exact route-D criterion and r=33 fail-closed obstruction

For `T_{w,r}` (`t=w-r`), the singleton-AC (or CA) precision target is `eps = |delta_AC|/(3*h^2) = 2*t/(3*h^2)`. Using the exact `V_T_AC` (or `V_T_CA`) from Lemma T-JOINT, the Lemma-CMB route-D Bernstein sufficient condition is

`N_needed_exact(h,L;pair,T) <= c_B*h^4/L`,

where

`N_needed_exact(h,L;pair,T) := ln8192 * (2*(3*rho^2/m + V_T_pair) / eps^2 + 2*(R^2+1)/(3*eps))`, `eps=2*(w-r)/(3*h^2)`.

**Proposition T33-PLACEMENT-OBSTRUCTION (exact one-gap criterion and explicit non-clumped fail-closed witness).** [proved algebra + finite arithmetic]

1. *Per-instance exact criterion (all `r`).* For fixed `L>=3, p=2, m=p*floor((L-1)/p)`, every one-gap word `T_{w,r}` (`w>=3`, `2<=r<=w-1`, `h=2w`, `t=w-r`) is certified by the singleton-AC/CA Lemma-CMB route-D Bernstein certificate using the exact `V_T_AC` or `V_T_CA` iff the corresponding inequality `N_needed_exact(h,L;pair,T) <= c_B*h^4/L` holds. This criterion is exact for the exact-variance Bernstein bound.

2. *Explicit fail-closed witness at `r=33`, `L=1000`, `m=998`, `h=5550`.* Put `w=2775`, `t=2742`, `r=33`, so `h=5550`. The non-clumped BAL P=AC word

   `T_{2775,33} = A C^{2743} A^{2743} C (AC)^{31}`

   has length `5550` and pair counts `f_AA=f_CC=2742`, `f_AC=f_CA=33`. Its exact values from Lemma T-JOINT are

   `V_T_AC = V_S_CA = 0.00015692506603844528`, `V_T_CA = V_S_AC = 0.00014575249250668444`,
   `V_{AA+CC} = 0.0006049940345648482`, `E[D*d] = -0.011150228384697309`.

   At `eps = 2*2742/(3*5550^2) = 5.9345832318805289e-05` the exact singleton-AC certificate gives

   `N_needed_exact(h,L;AC,T) = 1.812166643825e+07`, `c_B*h^4/L = 1.807226678571e+07`,
   `ratio = N_needed_exact/budget = 1.0027334508238446 > 1`,

   so `T_{2775,33}` is **fail-closed** for this exact singleton-AC route-D Bernstein certificate (it misses the budget by about `0.273%`). For the same `(h,L,r,t)` the clumped word `S_{2775,33}=A^{2743}C^{2743}(AC)^{32}` has `V_S_AC = 0.00014575249250668444` and exact ratio `0.9995700155620392 <= 1`, so the same certificate certifies `S_{2775,33}` but fails on `T_{2775,33}`. Therefore the boundary71 clumped `r=33` AC threshold `5550` is **not placement-uniform** over BAL P=AC words with fixed `(h,L,r,t)`. (The CA certificate is dual at this point: `T_{2775,33}` has ratio `0.9995700155620392` and passes, while `S_{2775,33}` has ratio `1.0027334508238446` and fails.)

3. *Explicit fail-closed window and first pass for `T_{w,33}` (`L=1000`, `m=998`, even `h>m`).* The exact `r=33` singleton-AC ratio for `T_{w,33}` exceeds 1 at `h=5550, 5552, 5554, 5556` with ratios `1.0027334508238446`, `1.0019858672088724`, `1.0012391161356013`, `1.0004931963726691`, and passes at `h=5558` with ratio `0.999748106690982`. Over the scanned range `1000<=h<=9002` (even `h>m=998`), the `T_{w,33}` AC certificate has last fail `h=5556` and first pass `h=5558`; the `T_{w,33}` CA certificate has last fail `h=5548` and first pass `h=5550`. These are the exact swapped values of boundary71's clumped `r=33` thresholds (`S_{w,33}` AC: `5548/5550`; CA: `5556/5558`). Both `T_{w,33}` channels are certified at sampled larger even `h=6000, 10000, 50000, 100000, 10^6, 10^7` (ratios below 1, e.g. at `h=10^7`: AC `2.8466249952360106e-07`, CA `2.846619715009426e-07`).

4. *Meaning.* The exact `(D,d)` pair structure, including the cross moment and `E[d^2]`, is invariant under passing between the clumped and one-gap placements, while the AC/CA variances swap and `E[D*d]` flips sign. Thus the clumped family's AC/CA asymmetry is a placement effect already visible within the same `(h,L,r,t)` BAL P=AC class. This supplies an explicit fail-closed obstruction for the one-gap placement at the clumped AC threshold, not a classification of all placements.

*Proof.* (1) is Bernstein/CMB with exact `V_T` from Lemma T-JOINT. (2),(3) are finite arithmetic (verifier block C), with direct window-count verification of the formulas at the witness and moderate `h`. (4) is Lemma T-JOINT (3) and the exact criterion. QED.

## 5. What this does not show

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No general lower bound, no impossibility of any statistic, and no claim that no algorithm can handle `T_{2775,33}`; only the exact singleton-AC/CA route-D Bernstein certificate fails on `T_{2775,33}` at `h=5550` (and nearby explicit points).
- No claim that the one-gap family is the worst placement over all BAL P=AC transition placements; it is a second explicit family whose exact `(D,d)` structure is fully computable. Arbitrary placements remain uncovered.
- No uniform-in-`r` or uniform-in-placement certification theorem. Lemma T-JOINT is per-instance algebra; the displayed small-h thresholds are finite scans over even `h` in `1000<=h<=9002` plus the listed sampled larger `h`, not an asymptotic claim.
- No claim about `L=2` (degenerate `m=0` outside route-D meter domain), larger alphabets, or different run words.
- No Lean proof.

## 6. Verifier

[verify_506_bal_pairmeter_boundary72.py](verify_506_bal_pairmeter_boundary72.py) (stdlib, `python3 -I`). It checks: [A] constants and finite singleton V2 evaluations for AC/CA/AA; [B] one-gap family identity (`T_{w,r}=A C^{t+1} A^{t+1} C (AC)^{r-2}`, pair counts, AC/CA positions and exact distance multisets for every `2<=r<=w-1` with `w<=30`), direct-vs-formula variances/joint moments/decomposition on 678 `(w,r,m)` triples, direct moderate `h` r=33 instances, formula-only large `w`, and exact duality `V_T_AC=V_S_CA`, `V_T_CA=V_S_AC`, `V_{AA+CC}^T=V_{AA+CC}^S`, `E[D*d]^T=-E[D*d]^S`; [C] explicit `r=33, h=5550` witness `T_{2775,33}` direct window computation vs formula and budget ratios (T AC `1.0027334508238446` fail vs S AC `0.9995700155620392` pass; T CA/S CA swap), fail-closed ratios at `5550..5556` and first pass `5558`, small-h scans (`1000<=h<=9002`, even `h>m`): T AC last fail `5556` / first pass `5558`, T CA last fail `5548` / first pass `5550` (exact swap with boundary71 clumped values checked), and sampled larger-h certification through `10^7`; [D] exact AC decomposition identity on sampled A/C-only words including clumped and one-gap words; [L] local links and the no-closure marker. `--mutate` makes one block fail and exits 1.

## 7. Ledger

- Question: pick one concrete remaining BAL pair-meter gap/boundary not yet certified on optimal-noisy (boundary71 gave the all-r clumped exact structure and r=33 threshold, and recommended a uniform-in-placement statement or explicit fail-closed obstruction for non-clumped BAL P=AC transition placements): give an exact certified subclass or fail-closed obstruction with explicit witness/constants (#506 M2).
- Result: exact `(D,d)` structure for the non-clumped one-gap BAL P=AC family `T_{w,r}=A C^{t+1} A^{t+1} C (AC)^{r-2}` (`t=w-r`, `h=2w`, `2<=r<=w-1`), with AC positions `{-2i mod h:0<=i<=r-1}`, CA positions `{w-r+1} union {-1-2j mod h:0<=j<=r-2}`, exact distance sums `S_AC^T`, `S_CA^T`, `S_X^T`, exact joint moments/decomposition, and exact duality `S_AC^T=S_CA`, `S_CA^T=S_AC`, `S_X^T=S_X` versus the clumped family (so `V_T_AC=V_S_CA`, `V_T_CA=V_S_AC`, `V_{AA+CC}^T=V_{AA+CC}^S`, `E[D*d]^T=-E[D*d]^S`). At `L=1000,p=2,m=998,h=5550,r=33` (`w=2775,t=2742`), the non-clumped witness `T_{2775,33}=A C^{2743} A^{2743} C (AC)^{31}` is fail-closed for the exact singleton-AC route-D Bernstein certificate (`V_T_AC=0.00015692506603844528`, ratio `1.0027334508238446>1`), while the clumped word `S_{2775,33}` is certified at the same point (ratio `0.9995700155620392<=1`); the CA ratios swap. For `T_{w,33}` the exact AC certificate fails at `h=5550,5552,5554,5556` and first passes `5558` (scan `1000<=h<=9002`: last fail `5556`/first pass `5558`; CA `5548/5550`, exactly swapping boundary71's clumped thresholds), and sampled larger `h` through `10^7` are certified. So the boundary71 clumped r=33 AC threshold is not placement-uniform, with an explicit non-clumped fail-closed witness.
- Epistemic class: proved algebraic identities/duality and finite numerical instantiation/boundary checks; the fail-closed statement is for the explicit route-D Bernstein certificate form at explicit witnesses, not a general lower bound.
- Assumptions: scope lock of #506 M2; imported Lemma PM/CMB, boundary31/32 AC spatial identities and BAL-PAC-EXH; one-gap family restriction `T_{w,r}`.
- Evidence: this note, `python3 -I docs/research/verify_506_bal_pairmeter_boundary72.py`.
- Failed approaches: none attempted beyond the exact one-gap `(D,d)` computation; the clumped-only assumption fails by explicit placement swap. Arbitrary transition placements and a uniform placement bound remain open.
- Recommended next packet: extend exact `(D,d)` structure or a placement-independent bound to a third non-clumped transition pattern (e.g. a general two-cluster or arbitrary-gap family), or determine whether exact singleton-AC/CA route-D can be certified uniformly over all BAL P=AC placements at fixed `(h,L,r,t)` using a worst-case-over-placements variance bound.
