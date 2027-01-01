# BAL pair-meter boundary 56: r=18 clumped exact (D,d) joint-structure singleton-AC/CA route-D certificate on BAL P=AC (improved over boundary31 class-level CS threshold) (#506 M2, epsilon=1/20)

**Status.** Exact small checked step (certified subclass with explicit improved constant/threshold for one named route: singleton AC/CA route-D on the r=18 clumped BAL P=AC subclass, using the exact (D,d) joint structure rather than the boundary31/32 class-level Cauchy-Schwarz+generic-V_{AA+CC} bound). No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of common length L, the estimator receives neither h nor B, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. Only the M2 BAL pair-meter budget question below is in scope.

"BAL" here means the balanced-letter dominant-run single-letter-obstructed family in the XREP-RM sense ([bal-meter-506.md](bal-meter-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)): `P=AC`, `p=2`, `delta_A=delta_C=0`.

## 0. Question

[bal-pairmeter-boundary55-506.md](bal-pairmeter-boundary55-506.md) certifies the r=17 clumped subclass (`S_{w,17}=A^{w-16}C^{w-16}(AC)^{16}`, `r=f_AC=f_CA=17`) and recommends: "extend the exact (D,d) joint-structure computation to fixed `r>=18` (or a bounded-r family with an explicit r-uniform formula/argument) for the clumped BAL P=AC subclass, giving either explicit closed/controlled formulas and an improved certified threshold over boundary31, or an explicit obstruction showing the class-level CS threshold cannot be uniformly improved by this route at that r; ..."

This note takes the first option at fixed `r=18`. On this explicit subclass the (D,d) joint structure is again fully explicit (eighteen AC and eighteen CA boundary indicators with fixed cyclic-distance patterns: AC is one outlier plus a 17-point periodic block, CA is an 18-point periodic block), giving exact V_AC/V_CA/E[d^2]/E[D*d] formulas and an improved singleton-AC/CA route-D Bernstein certificate: at the boundary31 comparison point just above `H_D` (`L=1000, h=2,133,096`) the class-level boundary31 CS t_star is empty for `r=18` (`t=w-18=1,066,530 < t_star_AC_CS=64,492,651`) while the exact (D,d)-structure certificate is certified for both AC and CA with large margin. This is a certified subclass with an improved constant/threshold, not a closure of BAL and not a bounded-r-family theorem.

## 1. Sources

- [bal-pairmeter-boundary55-506.md](bal-pairmeter-boundary55-506.md) (r=17 clumped exact (D,d) structure; recommendation).
- [bal-pairmeter-boundary31-506.md](bal-pairmeter-boundary31-506.md) (singleton AC route-D; Lemma AC-SV / CS bound).
- [bal-pairmeter-boundary32-506.md](bal-pairmeter-boundary32-506.md) (whole BAL P=AC class / alphabet exhaustion; CA route-D).
- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) (Lemma CMB / combined budget).
- [bal-meter-506.md](bal-meter-506.md) (Lemma PM, BAL witness).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock).

## 2. Setup

Use Lemma PM/CMB notation [imported]. Fix `P=AC`, `p=2`, `rho = 3307/3136`, `R = 59/56`, `c_B = 1/52500`, `ln8192 := ln(8192)`, `L >= 3`, `m = p*floor((L-1)/p) >= 2`. For `S` a BAL P=AC circular word of length `h=2w>=4`, `1<=t<=w-1`, Lemma BAL-PAC-EXH gives `f_AA=f_CC=t`, `f_AC=f_CA=w-t`, `n_AC=n_CA=1`, `delta_AC = p*f_AC - n_AC*h = -2t != 0` [imported, boundary31/32].

For an A/C-only window, write `x_i := 1_{S_i=='A'}`, `D(s) := cnt_{AA+CC}(s,m)/m - f_{AA+CC}/h`, `d(s) := cnt_AC(s,m)-cnt_CA(s,m) = x_s-x_{s+m} in {-1,0,1}` (telescoping identity, Lemma AC-TELE, boundary31/32, [imported]; the r=18 clumped subclass has eighteen AC/CA transitions but the window difference is still in `{-1,0,1}`). The exact singleton-AC decomposition is

`V_AC = V_{AA+CC}/4 - E_s[D(s)*d(s)]/(2m) + E_s[d(s)^2]/(4m^2)`.

Boundary31/32 uses generic control (`V_{AA+CC} <= t/(h*m)` plus Cauchy-Schwarz/`|d|` control) to obtain the class-level t_star threshold. Boundary39/40/41/42/43/44/45/46/47/48/49/50/51/52/53/54/55 use the exact (D,d) structure on `r=1..17`. Here we compute the exact structure on `r=18`.

## 3. r=18 clumped subclass and exact (D,d) joint structure

**Definition (r=18 clumped BAL P=AC subclass).** For `w>=19`, let `S_{w,18} := A^{w-17} C^{w-17} (AC)^{17}` (length `h=2w`, `t=w-18`, `r=w-t=18`). This is the `r=18` member of the clumped family `A^{t+1}C^{t+1}(AC)^{w-t-1}`.

**Lemma R18-JOINT (exact (D,d) structure on S_{w,18}).** [proved] For `S_{w,18}`, `h=2w`, `t=w-18`, `w>=19`, and any window length `1<=m<h`:

1. *Eighteen boundary indicators and cyclic distances.* The eighteen AC transition positions are `a0=w-18` and `P_j=2w-34+2*j` for `j=0..16` (the seventeen internal AC block starts). The seventeen periodic AC positions form an equally-spaced block with pairwise cyclic-distance multiset `{2*16,4*15,6*14,8*13,10*12,12*11,14*10,16*9,18*8,20*7,22*6,24*5,26*4,28*3,30*2,32*1}` (with `d := min(d,h-d)` wrap convention for small h), and `a0` has distances to that block `{(w-16)*2,(w-14)*2,(w-12)*2,(w-10)*2,(w-8)*2,(w-6)*2,(w-4)*2,(w-2)*2,w*1}`. The eighteen CA transition positions are `Q_j=2w-35+2*j` for `j=0..17`, an equally-spaced periodic block with pairwise cyclic-distance multiset `{2*17,4*16,6*15,8*14,10*13,12*12,14*11,16*10,18*9,20*8,22*7,24*6,26*5,28*4,30*3,32*2,34*1}` (min-wrap). The 324 cross distances are the periodic-periodic cross distances `{1*34,3*32,5*30,7*28,9*26,11*24,13*22,15*20,17*18,19*16,21*14,23*12,25*10,27*8,29*6,31*4,33*2}` (min-wrap) together with the `a0`-to-CA distances `{(w-17)*2,(w-15)*2,(w-13)*2,(w-11)*2,(w-9)*2,(w-7)*2,(w-5)*2,(w-3)*2,(w-1)*2}`. For any two fixed positions at cyclic distance `delta`, the overlap count is `f(h,m,delta) := max(0,m-delta0) + max(0,m-(h-delta0))`, where `delta0=min(delta,h-delta)`.

2. *Exact variances and joint moments.* Let `dw(k) := min(k,h-k)`.
   - `V_AC = V18_AC(h,m,w) := 18/(h*m) + 2*(16*f(h,m,2) + 15*f(h,m,4) + 14*f(h,m,6) + 13*f(h,m,dw(8)) + 12*f(h,m,dw(10)) + 11*f(h,m,dw(12)) + 10*f(h,m,dw(14)) + 9*f(h,m,dw(16)) + 8*f(h,m,dw(18)) + 7*f(h,m,dw(20)) + 6*f(h,m,dw(22)) + 5*f(h,m,dw(24)) + 4*f(h,m,dw(26)) + 3*f(h,m,dw(28)) + 2*f(h,m,dw(30)) + 1*f(h,m,dw(32)) + 2*f(h,m,w-16) + 2*f(h,m,w-14) + 2*f(h,m,w-12) + 2*f(h,m,w-10) + 2*f(h,m,w-8) + 2*f(h,m,w-6) + 2*f(h,m,w-4) + 2*f(h,m,w-2) + 1*f(h,m,w))/(h*m^2) - 324/h^2`.
   - `V_CA = V18_CA(h,m) := 18/(h*m) + 2*(17*f(h,m,2) + 16*f(h,m,4) + 15*f(h,m,6) + 14*f(h,m,dw(8)) + 13*f(h,m,dw(10)) + 12*f(h,m,dw(12)) + 11*f(h,m,dw(14)) + 10*f(h,m,dw(16)) + 9*f(h,m,dw(18)) + 8*f(h,m,dw(20)) + 7*f(h,m,dw(22)) + 6*f(h,m,dw(24)) + 5*f(h,m,dw(26)) + 4*f(h,m,dw(28)) + 3*f(h,m,dw(30)) + 2*f(h,m,dw(32)) + 1*f(h,m,dw(34)))/(h*m^2) - 324/h^2`.
   - `E_s[I_ac^2] = 18*m/h + 2*(16*f(h,m,2) + 15*f(h,m,4) + 14*f(h,m,6) + 13*f(h,m,dw(8)) + 12*f(h,m,dw(10)) + 11*f(h,m,dw(12)) + 10*f(h,m,dw(14)) + 9*f(h,m,dw(16)) + 8*f(h,m,dw(18)) + 7*f(h,m,dw(20)) + 6*f(h,m,dw(22)) + 5*f(h,m,dw(24)) + 4*f(h,m,dw(26)) + 3*f(h,m,dw(28)) + 2*f(h,m,dw(30)) + 1*f(h,m,dw(32)) + 2*f(h,m,w-16) + 2*f(h,m,w-14) + 2*f(h,m,w-12) + 2*f(h,m,w-10) + 2*f(h,m,w-8) + 2*f(h,m,w-6) + 2*f(h,m,w-4) + 2*f(h,m,w-2) + 1*f(h,m,w))/h`.
   - `E_s[I_ca^2] = 18*m/h + 2*(17*f(h,m,2) + 16*f(h,m,4) + 15*f(h,m,6) + 14*f(h,m,dw(8)) + 13*f(h,m,dw(10)) + 12*f(h,m,dw(12)) + 11*f(h,m,dw(14)) + 10*f(h,m,dw(16)) + 9*f(h,m,dw(18)) + 8*f(h,m,dw(20)) + 7*f(h,m,dw(22)) + 6*f(h,m,dw(24)) + 5*f(h,m,dw(26)) + 4*f(h,m,dw(28)) + 3*f(h,m,dw(30)) + 2*f(h,m,dw(32)) + 1*f(h,m,dw(34)))/h`.
   - `E_s[I_ac*I_ca] = (34*f(h,m,1) + 32*f(h,m,3) + 30*f(h,m,5) + 28*f(h,m,7) + 26*f(h,m,dw(9)) + 24*f(h,m,dw(11)) + 22*f(h,m,dw(13)) + 20*f(h,m,dw(15)) + 18*f(h,m,dw(17)) + 16*f(h,m,dw(19)) + 14*f(h,m,dw(21)) + 12*f(h,m,dw(23)) + 10*f(h,m,dw(25)) + 8*f(h,m,dw(27)) + 6*f(h,m,dw(29)) + 4*f(h,m,dw(31)) + 2*f(h,m,dw(33)) + 2*f(h,m,w-17) + 2*f(h,m,w-15) + 2*f(h,m,w-13) + 2*f(h,m,w-11) + 2*f(h,m,w-9) + 2*f(h,m,w-7) + 2*f(h,m,w-5) + 2*f(h,m,w-3) + 2*f(h,m,w-1))/h`.
   - `E_s[d(s)^2] = E[I_ac^2] - 2*E[I_ac*I_ca] + E[I_ca^2]`.
   - `E_s[D(s)*d(s)] = -(E[I_ac^2]-E[I_ca^2])/m = 2*(f(h,m,2) + f(h,m,4) + f(h,m,6) + f(h,m,dw(8)) + f(h,m,dw(10)) + f(h,m,dw(12)) + f(h,m,dw(14)) + f(h,m,dw(16)) + f(h,m,dw(18)) + f(h,m,dw(20)) + f(h,m,dw(22)) + f(h,m,dw(24)) + f(h,m,dw(26)) + f(h,m,dw(28)) + f(h,m,dw(30)) + f(h,m,dw(32)) + f(h,m,dw(34)) - 2*f(h,m,w-16) - 2*f(h,m,w-14) - 2*f(h,m,w-12) - 2*f(h,m,w-10) - 2*f(h,m,w-8) - 2*f(h,m,w-6) - 2*f(h,m,w-4) - 2*f(h,m,w-2) - 1*f(h,m,w))/(h*m)`.
   - `V_{AA+CC} = V_AC + V_CA + 2*(E[I_ac*I_ca]/m^2 - 324/h^2) = 4*(V_AC + E[D*d]/(2m) - E[d^2]/(4m^2))`.

3. *Exact decomposition (no Cauchy-Schwarz loss).* `V_AC = V_{AA+CC}/4 - E[D*d]/(2m) + E[d^2]/(4m^2)` holds exactly (identity), and the symmetric CA decomposition holds with `d_C=-d`.

4. *Slack over boundary31 CS bound (explicit).* The boundary31/32 Cauchy-Schwarz bound `V_AC <= B_CS := (sqrt(V_{AA+CC})/2 + 1/(2m))^2` (using the telescoping bound `|d|<=1`, which holds for all A/C-only words regardless of r) holds on `S_{w,18}` but is slack. At `L=1000, m=998, h=2,133,096` (`w=1,066,548`, `t=1,066,530`) one has `V_AC = 1.3461755830678316e-07`, `V_{AA+CC} = 5.688970653067915e-07`, `B_CS = 7.711093652769492e-07`, so `B_CS / V_AC = 5.728148504370059` (CS is 5.73x looser on this r=18 point; for CA the same B_CS is 5.130443725619933 times looser than `V_CA = 1.5030071598412726e-07`).

*Proof.* (1) is immediate from the word `A^{w-17}C^{w-17}(AC)^{17}`: AC occurs at the A-run/C-run boundary `w-18` and at the seventeen internal AC blocks `2w-34+2*j`, `j=0..16`; CA occurs at `2w-35+2*j`, `j=0..17`. The periodic block distances are the standard equally-spaced-circle distance multiset (17 points spacing 2 give 2k with count 17-k for k=1..16; 18 points spacing 2 give 2k with count 18-k for k=1..17). The a0 distances to the 17-point AC block are `min(w-16+2*j, w+16-2*j)` for `j=0..16`, i.e. `{(w-16)*2,(w-14)*2,(w-12)*2,(w-10)*2,(w-8)*2,(w-6)*2,(w-4)*2,(w-2)*2,w*1}`. The cross distances decompose into periodic-periodic odd distances `2k-1` with count `2*(18-k)` (`k=1..17`, total 306) and a0-to-CA distances `min(w-17+2*k,w+17-2*k)` for `k=0..17`, i.e. `{(w-17)*2,(w-15)*2,(w-13)*2,(w-11)*2,(w-9)*2,(w-7)*2,(w-5)*2,(w-3)*2,(w-1)*2}`. The overlap formula is the standard circular two-indicator intersection count. (2) For r 0/1 indicators with pairwise distances `delta_{pq}`, `E[(sum I_p)^2]=r*m/h + 2*sum_{p<q} f(h,m,delta_{pq})/h`, hence `Var(sum I_p/m)=r/(h*m)+2*sum_{p<q} f(h,m,delta_{pq})/(h*m^2)-r^2/h^2`; substituting the AC/CA/cross distance multisets gives the displayed formulas. Since `I_{AA+CC}=m-I_ac-I_ca` and `f_{AA+CC}=h-2r=h-36`, `D=r/h-(I_ac+I_ca)/m` and `E[D*d]=-(E[I_ac^2]-E[I_ca^2])/m`; substituting the AC/CA self-overlap sums gives the displayed formula. The two V_{AA+CC} formulas are the direct variance expansion and the AC decomposition identity. (3) is algebraic (verified by finite identity in the verifier). (4) is the boundary31 CS bound evaluated at the displayed point (verifier block C). QED.

## 4. Improved singleton-AC/CA route-D Bernstein certificate on the r=18 subclass

For `S_{w,18}` (`t=w-18=h/2-18`), the singleton-AC (or CA) precision target is `eps = |delta_AC|/(3*h^2) = 2*t/(3*h^2)`. Using the exact V_AC (or V_CA) from Lemma R18-JOINT, the Lemma-CMB route-D Bernstein sufficient condition is

`N_needed_exact(h,L;pair) <= c_B*h^4/L`,

where

`N_needed_exact(h,L;pair) := ln8192 * (2*(3*rho^2/m + V18_pair^{(pair)}) / eps^2 + 2*(R^2+1)/(3*eps))`, `V18_pair^{(AC)}=V18_AC(h,m,w)`, `V18_pair^{(CA)}=V18_CA(h,m)`, `eps=2*(h/2-18)/(3*h^2)`.

**Proposition R18-ACCA-EXACT (exact (D,d)-structure certificate on S_{w,18}).** [proved algebra + finite arithmetic]

1. *Certified subclass (improved constant/threshold over boundary31 class-level CS on this subclass).* For fixed `L>=3, p=2, m=p*floor((L-1)/p)`, the r=18 clumped word `S_{w,18}=A^{w-17}C^{w-17}(AC)^{17}` (`h=2w>=38`, `t=w-18`) is certified by the singleton-AC/CA Lemma-CMB route-D Bernstein certificate using exact V_AC or exact V_CA iff the corresponding `N_needed_exact(h,L;pair) <= c_B*h^4/L`.

2. *Concrete comparison at the boundary31-empty class-level point.* At `L=1000, p=2, m=998, h=2,133,096` (`w=1,066,548`, `t=1,066,530`, just above `H_D`): the boundary31/32 class-level CS t_star is `t_star_AC_CS = 64,492,651 > 1,066,530` (empty on the whole BAL-AC range at this h), so the class-level CS certificate is empty for `S_{w,18}` at this point. The exact (D,d)-structure certificate is certified for AC with ratio `N_needed_exact/budget = 6.2565258202121176e-06` and for CA with ratio `N_needed_exact/budget = 6.2565551715557701e-06`.

3. *Small-h exact boundary for the r=18 subclass (L=1000, m=998, h>m).* For `L=1000,p=2,m=998`, over even `h` with `h>m` (so the fixed-L window length is meaningful), the exact r=18 singleton-AC certificate is fail-closed at `h=5438` and certified at `h=5440`; the exact r=18 singleton-CA certificate is fail-closed at `h=5442` and certified at `h=5444` (CA is slightly tighter at this fixed h). Both are certified at all sampled larger even `h` (6000, 10000, 50000, 100000, 10^6, 10^7). (Finite arithmetic; no asymptotic claim beyond the sampled/explicit values stated.)

4. *Meaning of the improvement.* The improvement is in spatial-variance control: boundary31/32's class-level threshold uses the generic `V_{AA+CC} <= t/(h*m)` bound together with Cauchy-Schwarz/`|d|` control, which is far looser than the actual r=18 structure. On the actual r=18 word the CS variance bound is also 5.73x looser than exact V_AC (5.13x for CA) because it does not use the actual three-hundred-twenty-four-indicator joint structure. The channel constants, run word, pair, budget, and route-D form are unchanged.

*Proof.* (1) is Bernstein/CMB with the exact V_AC/V_CA from Lemma R18-JOINT. (2),(3) are finite arithmetic (verifier block C). (4) is the coefficient/ratio comparison (verifier blocks B/C). QED.

## 5. What this does not show

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No whole-BAL-class replacement of the boundary31/32 CS bound; the exact formulas here use the r=18 clumped joint structure (`f_AC=f_CA=18`) and do not extend to general r without a new argument.
- No claim that r=18 is worst-case for singleton AC/CA; it is an explicit certified subclass where the exact joint structure is better than the class-level CS threshold.
- No bounded-r-family theorem (this is only the `r=18` case).
- No claim that every below-class-level-threshold BAL P=AC word is certified by some other exact joint-structure argument.
- No direct `h`-recovery without the PM(6) winding-count/`C,p` contract.
- No claim for `L=2` (degenerate `m=0` outside route-D meter domain) or for larger alphabets / different run words.
- No Lean proof.

## 6. Verifier

[verify_506_bal_pairmeter_boundary56.py](verify_506_bal_pairmeter_boundary56.py) (stdlib, `python3 -I`). It checks: [A] constants and finite singleton V2 evaluations for AC/CA/AA; [B] r=18 subclass identity (`A^{w-17}C^{w-17}(AC)^{17}`, counts, AC/CA positions and distances), exact V_AC/V_CA/V_{AA+CC}/E[d^2]/E[D*d] closed forms, direct-vs-decomposition V_{AA+CC} agreement, and CS-bound validity on sampled r=18 instances (direct O(h*m) checks for moderate h and formula-only checks for large h); [C] class-level boundary31 CS t_star empty-vs-exact-certified comparison at `h=2,133,096` for both AC and CA (`t_star_CS=64,492,651 > t=1,066,530`, empty on the whole BAL-AC range at this h, but exact ratios ~6.2565258202121176e-06 / ~6.2565551715557701e-06), CS slack ratios (5.73x AC, 5.13x CA), small-h threshold AC 5438 fail / 5440 pass and CA 5442 fail / 5444 pass (over `h>m`), sampled larger-h certification, and h=10^7 comparison by formula; [D] exact AC decomposition identity on sampled A/C-only words and r=18 joint-structure formula agreement; [L] local links and the no-closure marker. `--mutate` makes one block fail and exits 1.

## 7. Ledger

- Question: give one concrete remaining BAL pair-meter gap/boundary not yet certified on optimal-noisy (boundary55 recommended extending exact (D,d) joint structure to fixed `r>=18` clumped BAL P=AC subclass); provide an exact certified subclass or fail-closed obstruction with explicit witness/constants (#506 M2).
- Result: certified subclass with improved constant/threshold. On the r=18 clumped BAL P=AC subclass `S_{w,18}=A^{w-17}C^{w-17}(AC)^{17}` (`h=2w, t=w-18, r=18`), the (D,d) joint structure is exact: AC is the outlier `a0=w-18` plus 17 periodic points giving periodic distances `{2*16,4*15,6*14,8*13,10*12,12*11,14*10,16*9,18*8,20*7,22*6,24*5,26*4,28*3,30*2,32*1}` and a0 distances `{(w-16)*2,(w-14)*2,(w-12)*2,(w-10)*2,(w-8)*2,(w-6)*2,(w-4)*2,(w-2)*2,w*1}`; CA is an 18-point periodic block giving `{2*17,4*16,6*15,8*14,10*13,12*12,14*11,16*10,18*9,20*8,22*7,24*6,26*5,28*4,30*3,32*2,34*1}`; cross distances are periodic-periodic odd `{1*34,3*32,5*30,7*28,9*26,11*24,13*22,15*20,17*18,19*16,21*14,23*12,25*10,27*8,29*6,31*4,33*2}` plus a0-CA `{(w-17)*2,(w-15)*2,(w-13)*2,(w-11)*2,(w-9)*2,(w-7)*2,(w-5)*2,(w-3)*2,(w-1)*2}` (all with min-wrap). Closed forms: `V_AC=18/(h*m)+2*(16*f2+15*f4+14*f6+13*f8+12*f10+11*f12+10*f14+9*f16+8*f18+7*f20+6*f22+5*f24+4*f26+3*f28+2*f30+1*f32+2*f(w-16)+2*f(w-14)+2*f(w-12)+2*f(w-10)+2*f(w-8)+2*f(w-6)+2*f(w-4)+2*f(w-2)+1*f(w))/(h*m^2)-324/h^2`, `V_CA=18/(h*m)+2*(17*f2+16*f4+15*f6+14*f8+13*f10+12*f12+11*f14+10*f16+9*f18+8*f20+7*f22+6*f24+5*f26+4*f28+3*f30+2*f32+1*f34)/(h*m^2)-324/h^2`, `E[I_ac*I_ca]=(34*f1+32*f3+30*f5+28*f7+26*f9+24*f11+22*f13+20*f15+18*f17+16*f19+14*f21+12*f23+10*f25+8*f27+6*f29+4*f31+2*f33+2*f(w-17)+2*f(w-15)+2*f(w-13)+2*f(w-11)+2*f(w-9)+2*f(w-7)+2*f(w-5)+2*f(w-3)+2*f(w-1))/h`, `E[D*d]=2*(f2+f4+f6+f8+f10+f12+f14+f16+f18+f20+f22+f24+f26+f28+f30+f32+f34-2*f(w-16)-2*f(w-14)-2*f(w-12)-2*f(w-10)-2*f(w-8)-2*f(w-6)-2*f(w-4)-2*f(w-2)-1*f(w))/(h*m)`, and `V_AC=V_{AA+CC}/4-E[D*d]/(2m)+E[d^2]/(4m^2)` holds exactly. At `L=1000,m=998,h=2,133,096` the class-level boundary31 CS t_star is empty (`64,492,651 > t=1,066,530`, exceeding the whole BAL-AC range) but the exact-structure singleton-AC/CA route-D Bernstein certificate is certified (AC ratio 6.2565258202121176e-06, CA ratio 6.2565551715557701e-06); the CS variance bound is 5.73x looser than exact V_AC on this point (5.13x for CA). For `L=1000,m=998` (over `h>m`) the exact r=18 AC certificate has small-h boundary 5438 fail / 5440 pass and the CA certificate has 5442 fail / 5444 pass (and sampled larger h certified).
- Epistemic class: proved algebraic identity/decomposition and finite numerical instantiation/boundary.
- Assumptions: scope lock of #506 M2; imported Lemma PM/CMB, boundary31/32 AC spatial identities and BAL-PAC-EXH.
- Evidence: this note, `python3 -I docs/research/verify_506_bal_pairmeter_boundary56.py`.
- Failed approaches: not a failed approach; this extends boundary55's exact-joint-structure route to r=18. The class-level CS threshold remains the fail-closed class-level route on this point.
- Recommended next packet: extend the exact (D,d) joint-structure computation to fixed `r>=19` (or a bounded-r family with an explicit r-uniform formula/argument) for the clumped BAL P=AC subclass, giving either explicit closed/controlled formulas and an improved certified threshold over boundary31, or an explicit obstruction showing the class-level CS threshold cannot be uniformly improved by this route at that r; alternatively move to a non-pair-indicator statistic on a below-floor BAL instance with an explicit budget comparison.
