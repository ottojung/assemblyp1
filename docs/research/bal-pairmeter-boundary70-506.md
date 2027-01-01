# BAL pair-meter boundary 70: r=32 clumped exact (D,d) joint-structure singleton-AC/CA route-D certificate on BAL P=AC (#506 M2, epsilon=1/20)

**Status.** Exact small checked step (certified subclass with explicit improved threshold/slack for one named route: singleton AC/CA route-D on the r=32 clumped BAL P=AC subclass, using the exact (D,d) joint structure rather than the boundary31/32 class-level Cauchy-Schwarz+generic-V_{AA+CC} bound). No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of common length L, the estimator receives neither h nor B, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. Only the M2 BAL pair-meter budget question below is in scope.

"BAL" here means the balanced-letter dominant-run single-letter-obstructed family in the XREP-RM sense ([bal-meter-506.md](bal-meter-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)): `P=AC`, `p=2`, `delta_A=delta_C=0`.

## 0. Question

[bal-pairmeter-boundary69-506.md](bal-pairmeter-boundary69-506.md) certifies the r=31 clumped subclass and leaves the next fixed r (`r>=32`) uncertified by the exact (D,d) joint-structure computation. This note takes one small exact step at fixed `r=32`. On the r=32 clumped subclass the (D,d) joint structure is again fully explicit (thirty-two AC and thirty-two CA boundary indicators: AC is one outlier plus a 31-point periodic block, CA is a 32-point periodic block), giving exact V_AC/V_CA/E[d^2]/E[D*d] formulas and an improved singleton-AC/CA route-D Bernstein certificate: at the boundary31 comparison point just above `H_D` (`L=1000, h=2,133,096`) the class-level boundary31 CS t_star is empty for the whole BAL-AC range (`t=w-32=1,066,516 < t_star_AC_CS=64,492,651`) while the exact (D,d)-structure certificate is certified for both AC and CA with large margin. This is a certified subclass with an improved constant/threshold, not a closure of BAL and not a bounded-r-family theorem.

## 1. Sources

- [bal-pairmeter-boundary69-506.md](bal-pairmeter-boundary69-506.md) (r=31 clumped exact (D,d) structure).
- [bal-pairmeter-boundary68-506.md](bal-pairmeter-boundary68-506.md) (r=30 clumped exact (D,d) structure).
- [bal-pairmeter-boundary31-506.md](bal-pairmeter-boundary31-506.md) (singleton AC route-D; Lemma AC-SV / CS bound).
- [bal-pairmeter-boundary32-506.md](bal-pairmeter-boundary32-506.md) (whole BAL P=AC class / alphabet exhaustion; CA route-D).
- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) (Lemma CMB / combined budget).
- [bal-meter-506.md](bal-meter-506.md) (Lemma PM, BAL witness).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock).

## 2. Setup

Use Lemma PM/CMB notation [imported]. Fix `P=AC`, `p=2`, `rho = 3307/3136`, `R = 59/56`, `c_B = 1/52500`, `ln8192 := ln(8192)`, `L >= 3`, `m = p*floor((L-1)/p) >= 2`. For `S` a BAL P=AC circular word of length `h=2w>=4`, `1<=t<=w-1`, Lemma BAL-PAC-EXH gives `f_AA=f_CC=t`, `f_AC=f_CA=w-t`, `n_AC=n_CA=1`, `delta_AC = p*f_AC - n_AC*h = -2t != 0` [imported, boundary31/32].

For an A/C-only window, write `x_i := 1_{S_i=='A'}`, `D(s) := cnt_{AA+CC}(s,m)/m - f_{AA+CC}/h`, `d(s) := cnt_AC(s,m)-cnt_CA(s,m) = x_s-x_{s+m} in {-1,0,1}` (telescoping identity, Lemma AC-TELE, boundary31/32, [imported]; the r=32 clumped subclass has thirty-two AC/CA transitions but the window difference is still in `{-1,0,1}`). The exact singleton-AC decomposition is

`V_AC = V_{AA+CC}/4 - E_s[D(s)*d(s)]/(2m) + E_s[d(s)^2]/(4m^2)`.

Boundary31/32 uses generic control (`V_{AA+CC} <= t/(h*m)` plus Cauchy-Schwarz/`|d|` control) to obtain the class-level t_star threshold. Boundary39-69 use the exact (D,d) structure on `r=1..31`. Here we compute the exact structure on `r=32`.

## 3. r=32 clumped subclass and exact (D,d) joint structure

**Definition (r=32 clumped BAL P=AC subclass).** For `w>=33`, let `S_{w,32} := A^{w-31} C^{w-31} (AC)^{31}` (length `h=2w>=66`, `t=w-32`, `r=w-t=32`). This is the `r=32` member of the clumped family `A^{t+1}C^{t+1}(AC)^{w-t-1}`.

For any integer `delta`, define the circular overlap count

`f(h,m,delta) := max(0,m-delta0) + max(0,m-(h-delta0))`, `delta0 := min(delta mod h, (-delta) mod h)`.

For all window lengths `1<=m<h`, the following exact identities hold.

**Lemma R32-JOINT (exact (D,d) structure on S_{w,32}).** [proved] For `S_{w,32}`, `h=2w`, `t=w-32`, `w>=33`, and any window length `1<=m<h`:

1. *Thirty-two boundary indicators and cyclic distances.* The thirty-two AC transition positions are `a0=w-32` and `P_j=2w-62+2*j` for `j=0..30` (the thirty-one internal AC block starts). The periodic AC positions form an equally-spaced 31-point block with pairwise cyclic-distance multiset `{2*30, 4*29, 6*28, ..., 60*1}` (distance `2k` with multiplicity `31-k`, `k=1..30`), and `a0` has cyclic distances to that block `{w-2,w-4,...,w-30}` each with multiplicity `2`, plus `w` with multiplicity `1` (total `15*2+1=31`). The thirty-two CA transition positions are `Q_j=2w-63+2*j` for `j=0..31`, an equally-spaced 32-point periodic block with pairwise cyclic-distance multiset `{2*31, 4*30, 6*29, ..., 62*1}` (distance `2k` with multiplicity `32-k`, `k=1..31`). The `31*32=992` cross distances are the periodic-periodic cross distances `{1*62, 3*60, 5*58, ..., 61*2}` (distance `2k-1` with multiplicity `2*(32-k)`, `k=1..31`) together with the `a0`-to-CA distances `{w-1,w-3,...,w-31}` each with multiplicity `2` (sixteen values, total 32).

2. *Exact variances and joint moments.* Define the finite sums

`S_AC := sum_{k=1}^{30} (31-k) f(h,m,2k) + 2 sum_{j=1}^{15} f(h,m,w-2j) + f(h,m,w)`,

`S_CA := sum_{k=1}^{31} (32-k) f(h,m,2k)`,

`S_X  := sum_{k=1}^{31} 2(32-k) f(h,m,2k-1) + 2 sum_{j=1}^{16} f(h,m,w-(2j-1))`.

Then
   - `V_AC = V32_AC(h,m,w) := 32/(h*m) + 2*S_AC/(h*m^2) - 1024/h^2`.
   - `V_CA = V32_CA(h,m) := 32/(h*m) + 2*S_CA/(h*m^2) - 1024/h^2`.
   - `E_s[I_ac^2] = 32*m/h + 2*S_AC/h`.
   - `E_s[I_ca^2] = 32*m/h + 2*S_CA/h`.
   - `E_s[I_ac*I_ca] = S_X/h`.
   - `E_s[d(s)^2] = E[I_ac^2] - 2*E[I_ac*I_ca] + E[I_ca^2]`.
   - `E_s[D(s)*d(s)] = -(E[I_ac^2]-E[I_ca^2])/m = 2*(sum_{k=1}^{31} f(h,m,2k) - (2 sum_{j=1}^{15} f(h,m,w-2j) + f(h,m,w)))/(h*m)`.
   - `V_{AA+CC} = V_AC + V_CA + 2*(E[I_ac*I_ca]/m^2 - 1024/h^2) = 4*(V_AC + E[D*d]/(2m) - E[d^2]/(4m^2))`.

3. *Exact decomposition (no Cauchy-Schwarz loss).* `V_AC = V_{AA+CC}/4 - E[D*d]/(2m) + E[d^2]/(4m^2)` holds exactly (identity), and the symmetric CA decomposition holds with `d_C=-d`.

4. *Slack over boundary31 CS bound (explicit).* The boundary31/32 Cauchy-Schwarz bound `V_AC <= B_CS := (sqrt(V_{AA+CC})/2 + 1/(2m))^2` (using the telescoping bound `|d|<=1`, which holds for all A/C-only words regardless of r) holds on `S_{w,32}` but is slack. At `L=1000, m=998, h=2,133,096` (`w=1,066,548`, `t=1,066,516`) one has `V_AC = 4.423280544284038e-07`, `V_{AA+CC} = 1.824753027332433e-06`, `B_CS = 1.3839619045488582e-06`, so `B_CS / V_AC ≈ 3.12881331105547` (CS-with-actual-V_{AA+CC} is ~3.13x looser on this r=32 point; for CA the same B_CS is ~2.9413567891193333x looser than `V_CA = 4.7051820087532733e-07`). The exact (D,d)-structure certificate provides large margin improvement over the class-level CS threshold.

*Proof.* (1) is immediate from the word `A^{w-31}C^{w-31}(AC)^{31}`: AC occurs at the A-run/C-run boundary `w-32` and at the thirty-one internal AC blocks `2w-62+2*j`, `j=0..30`; CA occurs at `2w-63+2*j`, `j=0..31`. The periodic block distances are the standard equally-spaced-circle distance multiset: for `n` points spacing 2, distance `2k` has multiplicity `n-k` (`1<=k<=n-1`). The `a0`-to-AC distances are `minwrap(2w-62+2j-(w-32)) = minwrap(w-30+2j)`, `j=0..30`, giving `{w-2,w-4,...,w-30}` twice and `w` once; the `a0`-to-CA distances are `minwrap(2w-63+2l-(w-32)) = minwrap(w-31+2l)`, `l=0..31`, giving `{w-1,w-3,...,w-31}` twice. The periodic-periodic cross offset is `2(l-j)-1`, odd; for each `k=1..31`, the positive and negative offsets of magnitude `2k-1` together contribute `2*(32-k)` pairs. The overlap formula is the standard circular two-indicator intersection count. (2) For r 0/1 indicators with pairwise distances `delta_{pq}`, `E[(sum I_p)^2]=r*m/h + 2*sum_{p<q} f(h,m,delta_{pq})/h`, hence `Var(sum I_p/m)=r/(h*m)+2*sum_{p<q} f(h,m,delta_{pq})/(h*m^2)-r^2/h^2`; substituting the AC/CA/cross distance multisets gives the displayed formulas. Since `I_{AA+CC}=m-I_ac-I_ca` and `f_{AA+CC}=h-2r=h-64`, `D=r/h-(I_ac+I_ca)/m` and `E[D*d]=-(E[I_ac^2]-E[I_ca^2])/m`; substituting the AC/CA self-overlap sums gives the displayed formula. The two V_{AA+CC} formulas are the direct variance expansion and the AC decomposition identity. (3) is algebraic (verified by finite identity in the verifier). (4) is the boundary31 CS bound evaluated at the displayed point (verifier block C). QED.

## 4. Improved singleton-AC/CA route-D Bernstein certificate on the r=32 subclass

For `S_{w,32}` (`t=w-32=h/2-32`), the singleton-AC (or CA) precision target is `eps = |delta_AC|/(3*h^2) = 2*t/(3*h^2)`. Using the exact V_AC (or V_CA) from Lemma R32-JOINT, the Lemma-CMB route-D Bernstein sufficient condition is

`N_needed_exact(h,L;pair) <= c_B*h^4/L`,

where

`N_needed_exact(h,L;pair) := ln8192 * (2*(3*rho^2/m + V32_pair^{(pair)}) / eps^2 + 2*(R^2+1)/(3*eps))`, `V32_pair^{(AC)}=V32_AC(h,m,w)`, `V32_pair^{(CA)}=V32_CA(h,m)`, `eps=2*(h/2-32)/(3*h^2)`.

**Proposition R32-ACCA-EXACT (exact (D,d)-structure certificate on S_{w,32}).** [proved algebra + finite arithmetic]

1. *Certified subclass (improved constant/threshold over boundary31 class-level CS on this subclass).* For fixed `L>=3, p=2, m=p*floor((L-1)/p)`, the r=32 clumped word `S_{w,32}=A^{w-31}C^{w-31}(AC)^{31}` (`h=2w>=66`, `t=w-32`) is certified by the singleton-AC/CA Lemma-CMB route-D Bernstein certificate using exact V_AC or exact V_CA iff the corresponding `N_needed_exact(h,L;pair) <= c_B*h^4/L`.

2. *Concrete comparison at the boundary31-empty class-level point.* At `L=1000, p=2, m=998, h=2,133,096` (`w=1,066,548`, `t=1,066,516`, just above `H_D`): the boundary31/32 class-level CS t_star is `t_star_AC_CS = 64,492,651 > 1,066,516` (empty on the whole BAL-AC range at this h), so the class-level CS certificate is empty for `S_{w,32}` at this point. The exact (D,d)-structure certificate is certified for AC with ratio `N_needed_exact/budget = 6.257265977068877e-06` and for CA with ratio `N_needed_exact/budget = 6.25731873687758e-06`. The level-2 CS bound with actual `V_{AA+CC}` is also certified at this point (ratio `6.259028309942695e-06`) but is ~3.13x looser than exact V_AC (~2.94x for CA).

3. *Small-h exact boundary for the r=32 subclass (L=1000, m=998, h>m).* For `L=1000,p=2,m=998`, over even `h` with `h>m` (so the fixed-L window length is meaningful), the exact r=32 singleton-AC certificate is fail-closed at `h=5540` and certified at `h=5542`; the exact r=32 singleton-CA certificate is fail-closed at `h=5548` and certified at `h=5550` (CA is slightly tighter at this fixed h). Both are certified at all sampled larger even `h` (6000, 10000, 50000, 100000, 10^6, 10^7). (Finite arithmetic; no asymptotic claim beyond the sampled/explicit values stated.)

4. *Meaning of the improvement.* The improvement is in spatial-variance control: boundary31/32's class-level threshold uses the generic `V_{AA+CC} <= t/(h*m)` bound together with Cauchy-Schwarz/`|d|` control, which is far looser than the actual r=32 structure. On the actual r=32 word the actual-V_{AA+CC} CS variance bound is also ~3.13x looser than exact V_AC (~2.94x for CA) because it does not use the actual 1024-indicator joint structure. The channel constants, run word, pair, budget, and route-D form are unchanged.

*Proof.* (1) is Bernstein/CMB with the exact V_AC/V_CA from Lemma R32-JOINT. (2),(3) are finite arithmetic (verifier block C). (4) is the coefficient/ratio comparison (verifier blocks B/C). QED.

## 5. What this does not show

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No whole-BAL-class replacement of the boundary31/32 CS bound; the exact formulas here use the r=32 clumped joint structure (`f_AC=f_CA=32`) and do not extend to general r without a new argument.
- No claim that r=32 is worst-case for singleton AC/CA; it is an explicit certified subclass where the exact joint structure is better than the class-level CS threshold.
- No bounded-r-family theorem (this is only the `r=32` case).
- No claim that every below-class-level-threshold BAL P=AC word is certified by some other exact joint-structure argument.
- No direct `h`-recovery without the PM(6) winding-count/`C,p` contract.
- No claim for `L=2` (degenerate `m=0` outside route-D meter domain) or for larger alphabets / different run words.
- No Lean proof.

## 6. Verifier

[verify_506_bal_pairmeter_boundary70.py](verify_506_bal_pairmeter_boundary70.py) (stdlib, `python3 -I`). It checks: [A] constants and finite singleton V2 evaluations for AC/CA/AA; [B] r=32 subclass identity (`A^{w-31}C^{w-31}(AC)^{31}`, counts, AC/CA positions and exact distance multisets), exact V_AC/V_CA/V_{AA+CC}/E[d^2]/E[D*d] closed forms, direct-vs-decomposition V_{AA+CC} agreement, and CS-bound validity on sampled r=32 instances (direct O(h*m) checks for moderate h and formula-only checks for large h); [C] class-level boundary31 CS t_star empty-vs-exact-certified comparison at `h=2,133,096` for both AC and CA (`t_star_CS=64,492,651 > t=1,066,516`, class-level empty on the whole BAL-AC range at this h, but exact ratios ~6.257265977068877e-06 / ~6.25731873687758e-06; actual-V_{AA+CC} CS also certified at this point but ~3.13x/2.94x looser), small-h threshold AC 5540 fail / 5542 pass and CA 5548 fail / 5550 pass (over `h>m`), and sampled larger-h certification through `h=10^7`; [D] exact AC decomposition identity on sampled A/C-only words; [L] local links and the no-closure marker. `--mutate` makes one block fail and exits 1.

## 7. Ledger

- Question: give one concrete remaining BAL pair-meter gap/boundary not yet certified on optimal-noisy (boundary69 certified the r=31 clumped subclass, leaving fixed `r>=32` uncertified); provide an exact certified subclass or fail-closed obstruction with explicit witness/constants (#506 M2).
- Result: certified subclass with improved constant/threshold. On the r=32 clumped BAL P=AC subclass `S_{w,32}=A^{w-31}C^{w-31}(AC)^{31}` (`h=2w, t=w-32, r=32`), the (D,d) joint structure is exact: AC is the outlier `a0=w-32` plus 31 periodic points giving periodic distances `2k` with multiplicity `31-k` (`k=1..30`) and a0 distances `{w-2,w-4,...,w-30}` twice plus `w` once; CA is a 32-point periodic block giving distance `2k` with multiplicity `32-k` (`k=1..31`); cross distances are periodic-periodic odd `2k-1` with multiplicity `2*(32-k)` (`k=1..31`) plus a0-CA `{w-1,w-3,...,w-31}` each twice. Closed forms are the finite sums `S_AC`, `S_CA`, `S_X` in Lemma R32-JOINT, with `V_AC=32/(h*m)+2*S_AC/(h*m^2)-1024/h^2`, `V_CA=32/(h*m)+2*S_CA/(h*m^2)-1024/h^2`, and `V_AC=V_{AA+CC}/4-E[D*d]/(2m)+E[d^2]/(4m^2)` holding exactly. At `L=1000,m=998,h=2,133,096` the class-level boundary31 CS t_star is empty (`64,492,651 > t=1,066,516`, exceeding the whole BAL-AC range) but the exact-structure singleton-AC/CA route-D Bernstein certificate is certified (AC ratio 6.257265977068877e-06, CA ratio 6.25731873687758e-06); the actual-V_{AA+CC} CS variance bound is ~3.13x looser than exact V_AC on this point (~2.94x for CA). For `L=1000,m=998` (over `h>m`) the exact r=32 AC certificate has small-h boundary 5540 fail / 5542 pass and the CA certificate has 5548 fail / 5550 pass (and sampled larger h certified).
- Epistemic class: proved algebraic identity/decomposition and finite numerical instantiation/boundary.
- Assumptions: scope lock of #506 M2; imported Lemma PM/CMB, boundary31/32 AC spatial identities and BAL-PAC-EXH.
- Evidence: this note, `python3 -I docs/research/verify_506_bal_pairmeter_boundary70.py`.
- Failed approaches: none attempted beyond the exact (D,d) joint-structure route; the class-level CS threshold remains fail-closed on this comparison point and is strictly looser than the exact-structure certificate.
- Recommended next packet: either extend the exact (D,d) joint-structure computation to fixed `r=33` or establish a bounded-r family formula/argument covering r>=32, or move to a non-pair-indicator statistic on a below-floor BAL instance with an explicit budget comparison.
