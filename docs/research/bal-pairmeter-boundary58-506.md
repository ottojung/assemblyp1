# BAL pair-meter boundary 58: r=20 clumped exact (D,d) joint-structure singleton-AC/CA route-D certificate on BAL P=AC (improved over boundary31 class-level CS threshold) (#506 M2, epsilon=1/20)

**Status.** Exact small checked step (certified subclass with explicit improved constant/threshold for one named route: singleton AC/CA route-D on the r=20 clumped BAL P=AC subclass, using the exact (D,d) joint structure rather than the boundary31/32 class-level Cauchy-Schwarz+generic-V_{AA+CC} bound). No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of common length L, the estimator receives neither h nor B, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. Only the M2 BAL pair-meter budget question below is in scope.

"BAL" here means the balanced-letter dominant-run single-letter-obstructed family in the XREP-RM sense ([bal-meter-506.md](bal-meter-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)): `P=AC`, `p=2`, `delta_A=delta_C=0`.

## 0. Question

[bal-pairmeter-boundary57-506.md](bal-pairmeter-boundary57-506.md) certifies the r=19 clumped subclass (`S_{w,19}=A^{w-18}C^{w-18}(AC)^{18}`, `r=f_AC=f_CA=19`) and recommends: "extend the exact (D,d) joint-structure computation to fixed `r>=20` (or a bounded-r family with an explicit r-uniform formula/argument) for the clumped BAL P=AC subclass, giving either explicit closed/controlled formulas and an improved certified threshold over boundary31, or an explicit obstruction showing the class-level CS threshold cannot be uniformly improved by this route at that r; ..."

This note takes the first option at fixed `r=20`. On this explicit subclass the (D,d) joint structure is again fully explicit (twenty AC and twenty CA boundary indicators with fixed cyclic-distance patterns: AC is one outlier plus a 19-point periodic block, CA is a 20-point periodic block), giving exact V_AC/V_CA/E[d^2]/E[D*d] formulas and an improved singleton-AC/CA route-D Bernstein certificate: at the boundary31 comparison point just above `H_D` (`L=1000, h=2,133,096`) the class-level boundary31 CS t_star is empty for `r=20` (`t=w-20=1,066,528 < t_star_AC_CS=64,492,651`) while the exact (D,d)-structure certificate is certified for both AC and CA with large margin. This is a certified subclass with an improved constant/threshold, not a closure of BAL and not a bounded-r-family theorem.

## 1. Sources

- [bal-pairmeter-boundary57-506.md](bal-pairmeter-boundary57-506.md) (r=19 clumped exact (D,d) structure; recommendation).
- [bal-pairmeter-boundary31-506.md](bal-pairmeter-boundary31-506.md) (singleton AC route-D; Lemma AC-SV / CS bound).
- [bal-pairmeter-boundary32-506.md](bal-pairmeter-boundary32-506.md) (whole BAL P=AC class / alphabet exhaustion; CA route-D).
- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) (Lemma CMB / combined budget).
- [bal-meter-506.md](bal-meter-506.md) (Lemma PM, BAL witness).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock).

## 2. Setup

Use Lemma PM/CMB notation [imported]. Fix `P=AC`, `p=2`, `rho = 3307/3136`, `R = 59/56`, `c_B = 1/52500`, `ln8192 := ln(8192)`, `L >= 3`, `m = p*floor((L-1)/p) >= 2`. For `S` a BAL P=AC circular word of length `h=2w>=4`, `1<=t<=w-1`, Lemma BAL-PAC-EXH gives `f_AA=f_CC=t`, `f_AC=f_CA=w-t`, `n_AC=n_CA=1`, `delta_AC = p*f_AC - n_AC*h = -2t != 0` [imported, boundary31/32].

For an A/C-only window, write `x_i := 1_{S_i=='A'}`, `D(s) := cnt_{AA+CC}(s,m)/m - f_{AA+CC}/h`, `d(s) := cnt_AC(s,m)-cnt_CA(s,m) = x_s-x_{s+m} in {-1,0,1}` (telescoping identity, Lemma AC-TELE, boundary31/32, [imported]; the r=20 clumped subclass has twenty AC/CA transitions but the window difference is still in `{-1,0,1}`). The exact singleton-AC decomposition is

`V_AC = V_{AA+CC}/4 - E_s[D(s)*d(s)]/(2m) + E_s[d(s)^2]/(4m^2)`.

Boundary31/32 uses generic control (`V_{AA+CC} <= t/(h*m)` plus Cauchy-Schwarz/`|d|` control) to obtain the class-level t_star threshold. Boundary39/40/41/42/43/44/45/46/47/48/49/50/51/52/53/54/55/56/57 use the exact (D,d) structure on `r=1..19`. Here we compute the exact structure on `r=20`.

## 3. r=20 clumped subclass and exact (D,d) joint structure

**Definition (r=20 clumped BAL P=AC subclass).** For `w>=21`, let `S_{w,20} := A^{w-19} C^{w-19} (AC)^{19}` (length `h=2w`, `t=w-20`, `r=w-t=20`). This is the `r=20` member of the clumped family `A^{t+1}C^{t+1}(AC)^{w-t-1}`.

**Lemma R20-JOINT (exact (D,d) structure on S_{w,20}).** [proved] For `S_{w,20}`, `h=2w`, `t=w-20`, `w>=21`, and any window length `1<=m<h`:

1. *Twenty boundary indicators and cyclic distances.* The twenty AC transition positions are `a0=w-20` and `P_j=2w-38+2*j` for `j=0..18` (the nineteen internal AC block starts). The nineteen periodic AC positions form an equally-spaced block with pairwise cyclic-distance multiset `{2*18,4*17,6*16,8*15,10*14,12*13,14*12,16*11,18*10,20*9,22*8,24*7,26*6,28*5,30*4,32*3,34*2,36*1}` (with `d := min(d,h-d)` wrap convention for small h), and `a0` has distances to that block `{(w-18)*2,(w-16)*2,(w-14)*2,(w-12)*2,(w-10)*2,(w-8)*2,(w-6)*2,(w-4)*2,(w-2)*2,w*1}`. The twenty CA transition positions are `Q_j=2w-39+2*j` for `j=0..19`, an equally-spaced periodic block with pairwise cyclic-distance multiset `{2*19,4*18,6*17,8*16,10*15,12*14,14*13,16*12,18*11,20*10,22*9,24*8,26*7,28*6,30*5,32*4,34*3,36*2,38*1}` (min-wrap). The 400 cross distances are the periodic-periodic cross distances `{1*38,3*36,5*34,7*32,9*30,11*28,13*26,15*24,17*22,19*20,21*18,23*16,25*14,27*12,29*10,31*8,33*6,35*4,37*2}` (min-wrap) together with the `a0`-to-CA distances `{(w-19)*2,(w-17)*2,(w-15)*2,(w-13)*2,(w-11)*2,(w-9)*2,(w-7)*2,(w-5)*2,(w-3)*2,(w-1)*2}`. For any two fixed positions at cyclic distance `delta`, the overlap count is `f(h,m,delta) := max(0,m-delta0) + max(0,m-(h-delta0))`, where `delta0=min(delta,h-delta)`.

2. *Exact variances and joint moments.* Let `dw(k) := min(k,h-k)`.
   - `V_AC = V20_AC(h,m,w) := 20/(h*m) + 2*(18*f(h,m,2) + 17*f(h,m,4) + 16*f(h,m,6) + 15*f(h,m,dw(8)) + 14*f(h,m,dw(10)) + 13*f(h,m,dw(12)) + 12*f(h,m,dw(14)) + 11*f(h,m,dw(16)) + 10*f(h,m,dw(18)) + 9*f(h,m,dw(20)) + 8*f(h,m,dw(22)) + 7*f(h,m,dw(24)) + 6*f(h,m,dw(26)) + 5*f(h,m,dw(28)) + 4*f(h,m,dw(30)) + 3*f(h,m,dw(32)) + 2*f(h,m,dw(34)) + 1*f(h,m,dw(36)) + 2*f(h,m,w-18) + 2*f(h,m,w-16) + 2*f(h,m,w-14) + 2*f(h,m,w-12) + 2*f(h,m,w-10) + 2*f(h,m,w-8) + 2*f(h,m,w-6) + 2*f(h,m,w-4) + 2*f(h,m,w-2) + 1*f(h,m,w))/(h*m^2) - 400/h^2`.
   - `V_CA = V20_CA(h,m) := 20/(h*m) + 2*(19*f(h,m,2) + 18*f(h,m,4) + 17*f(h,m,6) + 16*f(h,m,dw(8)) + 15*f(h,m,dw(10)) + 14*f(h,m,dw(12)) + 13*f(h,m,dw(14)) + 12*f(h,m,dw(16)) + 11*f(h,m,dw(18)) + 10*f(h,m,dw(20)) + 9*f(h,m,dw(22)) + 8*f(h,m,dw(24)) + 7*f(h,m,dw(26)) + 6*f(h,m,dw(28)) + 5*f(h,m,dw(30)) + 4*f(h,m,dw(32)) + 3*f(h,m,dw(34)) + 2*f(h,m,dw(36)) + 1*f(h,m,dw(38)))/(h*m^2) - 400/h^2`.
   - `E_s[I_ac^2] = 20*m/h + 2*(18*f(h,m,2) + 17*f(h,m,4) + 16*f(h,m,6) + 15*f(h,m,dw(8)) + 14*f(h,m,dw(10)) + 13*f(h,m,dw(12)) + 12*f(h,m,dw(14)) + 11*f(h,m,dw(16)) + 10*f(h,m,dw(18)) + 9*f(h,m,dw(20)) + 8*f(h,m,dw(22)) + 7*f(h,m,dw(24)) + 6*f(h,m,dw(26)) + 5*f(h,m,dw(28)) + 4*f(h,m,dw(30)) + 3*f(h,m,dw(32)) + 2*f(h,m,dw(34)) + 1*f(h,m,dw(36)) + 2*f(h,m,w-18) + 2*f(h,m,w-16) + 2*f(h,m,w-14) + 2*f(h,m,w-12) + 2*f(h,m,w-10) + 2*f(h,m,w-8) + 2*f(h,m,w-6) + 2*f(h,m,w-4) + 2*f(h,m,w-2) + 1*f(h,m,w))/h`.
   - `E_s[I_ca^2] = 20*m/h + 2*(19*f(h,m,2) + 18*f(h,m,4) + 17*f(h,m,6) + 16*f(h,m,dw(8)) + 15*f(h,m,dw(10)) + 14*f(h,m,dw(12)) + 13*f(h,m,dw(14)) + 12*f(h,m,dw(16)) + 11*f(h,m,dw(18)) + 10*f(h,m,dw(20)) + 9*f(h,m,dw(22)) + 8*f(h,m,dw(24)) + 7*f(h,m,dw(26)) + 6*f(h,m,dw(28)) + 5*f(h,m,dw(30)) + 4*f(h,m,dw(32)) + 3*f(h,m,dw(34)) + 2*f(h,m,dw(36)) + 1*f(h,m,dw(38)))/h`.
   - `E_s[I_ac*I_ca] = (38*f(h,m,1) + 36*f(h,m,3) + 34*f(h,m,5) + 32*f(h,m,7) + 30*f(h,m,dw(9)) + 28*f(h,m,dw(11)) + 26*f(h,m,dw(13)) + 24*f(h,m,dw(15)) + 22*f(h,m,dw(17)) + 20*f(h,m,dw(19)) + 18*f(h,m,dw(21)) + 16*f(h,m,dw(23)) + 14*f(h,m,dw(25)) + 12*f(h,m,dw(27)) + 10*f(h,m,dw(29)) + 8*f(h,m,dw(31)) + 6*f(h,m,dw(33)) + 4*f(h,m,dw(35)) + 2*f(h,m,dw(37)) + 2*f(h,m,w-19) + 2*f(h,m,w-17) + 2*f(h,m,w-15) + 2*f(h,m,w-13) + 2*f(h,m,w-11) + 2*f(h,m,w-9) + 2*f(h,m,w-7) + 2*f(h,m,w-5) + 2*f(h,m,w-3) + 2*f(h,m,w-1))/h`.
   - `E_s[d(s)^2] = E[I_ac^2] - 2*E[I_ac*I_ca] + E[I_ca^2]`.
   - `E_s[D(s)*d(s)] = -(E[I_ac^2]-E[I_ca^2])/m = 2*(f(h,m,2) + f(h,m,4) + f(h,m,6) + f(h,m,dw(8)) + f(h,m,dw(10)) + f(h,m,dw(12)) + f(h,m,dw(14)) + f(h,m,dw(16)) + f(h,m,dw(18)) + f(h,m,dw(20)) + f(h,m,dw(22)) + f(h,m,dw(24)) + f(h,m,dw(26)) + f(h,m,dw(28)) + f(h,m,dw(30)) + f(h,m,dw(32)) + f(h,m,dw(34)) + f(h,m,dw(36)) + f(h,m,dw(38)) - 2*f(h,m,w-18) - 2*f(h,m,w-16) - 2*f(h,m,w-14) - 2*f(h,m,w-12) - 2*f(h,m,w-10) - 2*f(h,m,w-8) - 2*f(h,m,w-6) - 2*f(h,m,w-4) - 2*f(h,m,w-2) - 1*f(h,m,w))/(h*m)`.
   - `V_{AA+CC} = V_AC + V_CA + 2*(E[I_ac*I_ca]/m^2 - 400/h^2) = 4*(V_AC + E[D*d]/(2m) - E[d^2]/(4m^2))`.

3. *Exact decomposition (no Cauchy-Schwarz loss).* `V_AC = V_{AA+CC}/4 - E[D*d]/(2m) + E[d^2]/(4m^2)` holds exactly (identity), and the symmetric CA decomposition holds with `d_C=-d`.

4. *Slack over boundary31 CS bound (explicit).* The boundary31/32 Cauchy-Schwarz bound `V_AC <= B_CS := (sqrt(V_{AA+CC})/2 + 1/(2m))^2` (using the telescoping bound `|d|<=1`, which holds for all A/C-only words regardless of r) holds on `S_{w,20}` but is slack. At `L=1000, m=998, h=2,133,096` (`w=1,066,548`, `t=1,066,528`) one has `V_AC = 1.6781224810033025e-07`, `V_{AA+CC} = 7.0529443541205490e-07`, `B_CS = 8.4807716628236110e-07`, so `B_CS / V_AC = 5.053726267794944` (CS is 5.05x looser on this r=20 point; for CA the same B_CS is 4.576662733465326 times looser than `V_CA = 1.8530471124321192e-07`).

*Proof.* (1) is immediate from the word `A^{w-19}C^{w-19}(AC)^{19}`: AC occurs at the A-run/C-run boundary `w-20` and at the nineteen internal AC blocks `2w-38+2*j`, `j=0..18`; CA occurs at `2w-39+2*j`, `j=0..19`. The periodic block distances are the standard equally-spaced-circle distance multiset (19 points spacing 2 give 2k with count 19-k for k=1..18; 20 points spacing 2 give 2k with count 20-k for k=1..19). The a0 distances to the 19-point AC block are `min(w-18+2*j, w+18-2*j)` for `j=0..18`, i.e. `{(w-18)*2,(w-16)*2,(w-14)*2,(w-12)*2,(w-10)*2,(w-8)*2,(w-6)*2,(w-4)*2,(w-2)*2,w*1}`. The cross distances decompose into periodic-periodic odd distances `2k-1` with count `2*(20-k)` (`k=1..19`, total 380) and a0-to-CA distances `min(w-19+2*k,w+19-2*k)` for `k=0..19`, i.e. `{(w-19)*2,(w-17)*2,(w-15)*2,(w-13)*2,(w-11)*2,(w-9)*2,(w-7)*2,(w-5)*2,(w-3)*2,(w-1)*2}` (total 20). The overlap formula is the standard circular two-indicator intersection count. (2) For r 0/1 indicators with pairwise distances `delta_{pq}`, `E[(sum I_p)^2]=r*m/h + 2*sum_{p<q} f(h,m,delta_{pq})/h`, hence `Var(sum I_p/m)=r/(h*m)+2*sum_{p<q} f(h,m,delta_{pq})/(h*m^2)-r^2/h^2`; substituting the AC/CA/cross distance multisets gives the displayed formulas. Since `I_{AA+CC}=m-I_ac-I_ca` and `f_{AA+CC}=h-2r=h-40`, `D=r/h-(I_ac+I_ca)/m` and `E[D*d]=-(E[I_ac^2]-E[I_ca^2])/m`; substituting the AC/CA self-overlap sums gives the displayed formula. The two V_{AA+CC} formulas are the direct variance expansion and the AC decomposition identity. (3) is algebraic (verified by finite identity in the verifier). (4) is the boundary31 CS bound evaluated at the displayed point (verifier block C). QED.

## 4. Improved singleton-AC/CA route-D Bernstein certificate on the r=20 subclass

For `S_{w,20}` (`t=w-20=h/2-20`), the singleton-AC (or CA) precision target is `eps = |delta_AC|/(3*h^2) = 2*t/(3*h^2)`. Using the exact V_AC (or V_CA) from Lemma R20-JOINT, the Lemma-CMB route-D Bernstein sufficient condition is

`N_needed_exact(h,L;pair) <= c_B*h^4/L`,

where

`N_needed_exact(h,L;pair) := ln8192 * (2*(3*rho^2/m + V20_pair^{(pair)}) / eps^2 + 2*(R^2+1)/(3*eps))`, `V20_pair^{(AC)}=V20_AC(h,m,w)`, `V20_pair^{(CA)}=V20_CA(h,m)`, `eps=2*(h/2-20)/(3*h^2)`.

**Proposition R20-ACCA-EXACT (exact (D,d)-structure certificate on S_{w,20}).** [proved algebra + finite arithmetic]

1. *Certified subclass (improved constant/threshold over boundary31 class-level CS on this subclass).* For fixed `L>=3, p=2, m=p*floor((L-1)/p)`, the r=20 clumped word `S_{w,20}=A^{w-19}C^{w-19}(AC)^{19}` (`h=2w>=42`, `t=w-20`) is certified by the singleton-AC/CA Lemma-CMB route-D Bernstein certificate using exact V_AC or exact V_CA iff the corresponding `N_needed_exact(h,L;pair) <= c_B*h^4/L`.

2. *Concrete comparison at the boundary31-empty class-level point.* At `L=1000, p=2, m=998, h=2,133,096` (`w=1,066,548`, `t=1,066,528`, just above `H_D`): the boundary31/32 class-level CS t_star is `t_star_AC_CS = 64,492,651 > 1,066,528` (empty on the whole BAL-AC range at this h), so the class-level CS certificate is empty for `S_{w,20}` at this point. The exact (D,d)-structure certificate is certified for AC with ratio `N_needed_exact/budget = 6.2566114096303523e-06` and for CA with ratio `N_needed_exact/budget = 6.2566441472481964e-06`.

3. *Small-h exact boundary for the r=20 subclass (L=1000, m=998, h>m).* For `L=1000,p=2,m=998`, over even `h` with `h>m` (so the fixed-L window length is meaningful), the exact r=20 singleton-AC certificate is fail-closed at `h=5450` and certified at `h=5452`; the exact r=20 singleton-CA certificate is fail-closed at `h=5454` and certified at `h=5456` (CA is slightly tighter at this fixed h). Both are certified at all sampled larger even `h` (6000, 10000, 50000, 100000, 10^6, 10^7). (Finite arithmetic; no asymptotic claim beyond the sampled/explicit values stated.)

4. *Meaning of the improvement.* The improvement is in spatial-variance control: boundary31/32's class-level threshold uses the generic `V_{AA+CC} <= t/(h*m)` bound together with Cauchy-Schwarz/`|d|` control, which is far looser than the actual r=20 structure. On the actual r=20 word the CS variance bound is also 5.05x looser than exact V_AC (4.58x for CA) because it does not use the actual four-hundred-indicator joint structure. The channel constants, run word, pair, budget, and route-D form are unchanged.

*Proof.* (1) is Bernstein/CMB with the exact V_AC/V_CA from Lemma R20-JOINT. (2),(3) are finite arithmetic (verifier block C). (4) is the coefficient/ratio comparison (verifier blocks B/C). QED.

## 5. What this does not show

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No whole-BAL-class replacement of the boundary31/32 CS bound; the exact formulas here use the r=20 clumped joint structure (`f_AC=f_CA=20`) and do not extend to general r without a new argument.
- No claim that r=20 is worst-case for singleton AC/CA; it is an explicit certified subclass where the exact joint structure is better than the class-level CS threshold.
- No bounded-r-family theorem (this is only the `r=20` case).
- No claim that every below-class-level-threshold BAL P=AC word is certified by some other exact joint-structure argument.
- No direct `h`-recovery without the PM(6) winding-count/`C,p` contract.
- No claim for `L=2` (degenerate `m=0` outside route-D meter domain) or for larger alphabets / different run words.
- No Lean proof.

## 6. Verifier

[verify_506_bal_pairmeter_boundary58.py](verify_506_bal_pairmeter_boundary58.py) (stdlib, `python3 -I`). It checks: [A] constants and finite singleton V2 evaluations for AC/CA/AA; [B] r=20 subclass identity (`A^{w-19}C^{w-19}(AC)^{19}`, counts, AC/CA positions and distances), exact V_AC/V_CA/V_{AA+CC}/E[d^2]/E[D*d] closed forms, direct-vs-decomposition V_{AA+CC} agreement, and CS-bound validity on sampled r=20 instances (direct O(h*m) checks for moderate h and formula-only checks for large h); [C] class-level boundary31 CS t_star empty-vs-exact-certified comparison at `h=2,133,096` for both AC and CA (`t_star_CS=64,492,651 > t=1,066,528`, empty on the whole BAL-AC range at this h, but exact ratios ~6.2566114096303523e-06 / ~6.2566441472481964e-06), CS slack ratios (5.05x AC, 4.58x CA), small-h threshold AC 5450 fail / 5452 pass and CA 5454 fail / 5456 pass (over `h>m`), sampled larger-h certification, and h=10^7 comparison by formula; [D] exact AC decomposition identity on sampled A/C-only words and r=20 joint-structure formula agreement; [L] local links and the no-closure marker. `--mutate` makes one block fail and exits 1.

## 7. Ledger

- Question: give one concrete remaining BAL pair-meter gap/boundary not yet certified on optimal-noisy (boundary57 recommended extending exact (D,d) joint structure to fixed `r>=20` clumped BAL P=AC subclass); provide an exact certified subclass or fail-closed obstruction with explicit witness/constants (#506 M2).
- Result: certified subclass with improved constant/threshold. On the r=20 clumped BAL P=AC subclass `S_{w,20}=A^{w-19}C^{w-19}(AC)^{19}` (`h=2w, t=w-20, r=20`), the (D,d) joint structure is exact: AC is the outlier `a0=w-20` plus 19 periodic points giving periodic distances `{2*18,4*17,6*16,8*15,10*14,12*13,14*12,16*11,18*10,20*9,22*8,24*7,26*6,28*5,30*4,32*3,34*2,36*1}` and a0 distances `{(w-18)*2,(w-16)*2,(w-14)*2,(w-12)*2,(w-10)*2,(w-8)*2,(w-6)*2,(w-4)*2,(w-2)*2,w*1}`; CA is a 20-point periodic block giving `{2*19,4*18,6*17,8*16,10*15,12*14,14*13,16*12,18*11,20*10,22*9,24*8,26*7,28*6,30*5,32*4,34*3,36*2,38*1}`; cross distances are periodic-periodic odd `{1*38,3*36,5*34,7*32,9*30,11*28,13*26,15*24,17*22,19*20,21*18,23*16,25*14,27*12,29*10,31*8,33*6,35*4,37*2}` plus a0-CA `{(w-19)*2,(w-17)*2,(w-15)*2,(w-13)*2,(w-11)*2,(w-9)*2,(w-7)*2,(w-5)*2,(w-3)*2,(w-1)*2}` (all with min-wrap). Closed forms: `V_AC=20/(h*m)+2*(18*f2+17*f4+16*f6+15*f8+14*f10+13*f12+12*f14+11*f16+10*f18+9*f20+8*f22+7*f24+6*f26+5*f28+4*f30+3*f32+2*f34+1*f36+2*f(w-18)+2*f(w-16)+2*f(w-14)+2*f(w-12)+2*f(w-10)+2*f(w-8)+2*f(w-6)+2*f(w-4)+2*f(w-2)+1*f(w))/(h*m^2)-400/h^2`, `V_CA=20/(h*m)+2*(19*f2+18*f4+17*f6+16*f8+15*f10+14*f12+13*f14+12*f16+11*f18+10*f20+9*f22+8*f24+7*f26+6*f28+5*f30+4*f32+3*f34+2*f36+1*f38)/(h*m^2)-400/h^2`, `E[I_ac*I_ca]=(38*f1+36*f3+34*f5+32*f7+30*f9+28*f11+26*f13+24*f15+22*f17+20*f19+18*f21+16*f23+14*f25+12*f27+10*f29+8*f31+6*f33+4*f35+2*f37+2*f(w-19)+2*f(w-17)+2*f(w-15)+2*f(w-13)+2*f(w-11)+2*f(w-9)+2*f(w-7)+2*f(w-5)+2*f(w-3)+2*f(w-1))/h`, `E[D*d]=2*(f2+f4+f6+f8+f10+f12+f14+f16+f18+f20+f22+f24+f26+f28+f30+f32+f34+f36+f38-2*f(w-18)-2*f(w-16)-2*f(w-14)-2*f(w-12)-2*f(w-10)-2*f(w-8)-2*f(w-6)-2*f(w-4)-2*f(w-2)-1*f(w))/(h*m)`, and `V_AC=V_{AA+CC}/4-E[D*d]/(2m)+E[d^2]/(4m^2)` holds exactly. At `L=1000,m=998,h=2,133,096` the class-level boundary31 CS t_star is empty (`64,492,651 > t=1,066,528`, exceeding the whole BAL-AC range) but the exact-structure singleton-AC/CA route-D Bernstein certificate is certified (AC ratio 6.2566114096303523e-06, CA ratio 6.2566441472481964e-06); the CS variance bound is 5.05x looser than exact V_AC on this point (4.58x for CA). For `L=1000,m=998` (over `h>m`) the exact r=20 AC certificate has small-h boundary 5450 fail / 5452 pass and the CA certificate has 5454 fail / 5456 pass (and sampled larger h certified).
- Epistemic class: proved algebraic identity/decomposition and finite numerical instantiation/boundary.
- Assumptions: scope lock of #506 M2; imported Lemma PM/CMB, boundary31/32 AC spatial identities and BAL-PAC-EXH.
- Evidence: this note, `python3 -I docs/research/verify_506_bal_pairmeter_boundary58.py`.
- Failed approaches: not a failed approach; this extends boundary57's exact-joint-structure route to r=20. The class-level CS threshold remains the fail-closed class-level route on this point.
- Recommended next packet: extend the exact (D,d) joint-structure computation to fixed `r>=21` (or a bounded-r family with an explicit r-uniform formula/argument) for the clumped BAL P=AC subclass, giving either explicit closed/controlled formulas and an improved certified threshold over boundary31, or an explicit obstruction showing the class-level CS threshold cannot be uniformly improved by this route at that r; alternatively move to a non-pair-indicator statistic on a below-floor BAL instance with an explicit budget comparison.
