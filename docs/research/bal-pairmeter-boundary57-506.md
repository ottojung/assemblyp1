# BAL pair-meter boundary 57: r=19 clumped exact (D,d) joint-structure singleton-AC/CA route-D certificate on BAL P=AC (improved over boundary31 class-level CS threshold) (#506 M2, epsilon=1/20)

**Status.** Exact small checked step (certified subclass with explicit improved constant/threshold for one named route: singleton AC/CA route-D on the r=19 clumped BAL P=AC subclass, using the exact (D,d) joint structure rather than the boundary31/32 class-level Cauchy-Schwarz+generic-V_{AA+CC} bound). No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of common length L, the estimator receives neither h nor B, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. Only the M2 BAL pair-meter budget question below is in scope.

"BAL" here means the balanced-letter dominant-run single-letter-obstructed family in the XREP-RM sense ([bal-meter-506.md](bal-meter-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)): `P=AC`, `p=2`, `delta_A=delta_C=0`.

## 0. Question

[bal-pairmeter-boundary56-506.md](bal-pairmeter-boundary56-506.md) certifies the r=18 clumped subclass (`S_{w,18}=A^{w-17}C^{w-17}(AC)^{17}`, `r=f_AC=f_CA=18`) and recommends: "extend the exact (D,d) joint-structure computation to fixed `r>=19` (or a bounded-r family with an explicit r-uniform formula/argument) for the clumped BAL P=AC subclass, giving either explicit closed/controlled formulas and an improved certified threshold over boundary31, or an explicit obstruction showing the class-level CS threshold cannot be uniformly improved by this route at that r; ..."

This note takes the first option at fixed `r=19`. On this explicit subclass the (D,d) joint structure is again fully explicit (nineteen AC and nineteen CA boundary indicators with fixed cyclic-distance patterns: AC is one outlier plus an 18-point periodic block, CA is a 19-point periodic block), giving exact V_AC/V_CA/E[d^2]/E[D*d] formulas and an improved singleton-AC/CA route-D Bernstein certificate: at the boundary31 comparison point just above `H_D` (`L=1000, h=2,133,096`) the class-level boundary31 CS t_star is empty for `r=19` (`t=w-19=1,066,529 < t_star_AC_CS=64,492,651`) while the exact (D,d)-structure certificate is certified for both AC and CA with large margin. This is a certified subclass with an improved constant/threshold, not a closure of BAL and not a bounded-r-family theorem.

## 1. Sources

- [bal-pairmeter-boundary56-506.md](bal-pairmeter-boundary56-506.md) (r=18 clumped exact (D,d) structure; recommendation).
- [bal-pairmeter-boundary31-506.md](bal-pairmeter-boundary31-506.md) (singleton AC route-D; Lemma AC-SV / CS bound).
- [bal-pairmeter-boundary32-506.md](bal-pairmeter-boundary32-506.md) (whole BAL P=AC class / alphabet exhaustion; CA route-D).
- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) (Lemma CMB / combined budget).
- [bal-meter-506.md](bal-meter-506.md) (Lemma PM, BAL witness).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock).

## 2. Setup

Use Lemma PM/CMB notation [imported]. Fix `P=AC`, `p=2`, `rho = 3307/3136`, `R = 59/56`, `c_B = 1/52500`, `ln8192 := ln(8192)`, `L >= 3`, `m = p*floor((L-1)/p) >= 2`. For `S` a BAL P=AC circular word of length `h=2w>=4`, `1<=t<=w-1`, Lemma BAL-PAC-EXH gives `f_AA=f_CC=t`, `f_AC=f_CA=w-t`, `n_AC=n_CA=1`, `delta_AC = p*f_AC - n_AC*h = -2t != 0` [imported, boundary31/32].

For an A/C-only window, write `x_i := 1_{S_i=='A'}`, `D(s) := cnt_{AA+CC}(s,m)/m - f_{AA+CC}/h`, `d(s) := cnt_AC(s,m)-cnt_CA(s,m) = x_s-x_{s+m} in {-1,0,1}` (telescoping identity, Lemma AC-TELE, boundary31/32, [imported]; the r=19 clumped subclass has nineteen AC/CA transitions but the window difference is still in `{-1,0,1}`). The exact singleton-AC decomposition is

`V_AC = V_{AA+CC}/4 - E_s[D(s)*d(s)]/(2m) + E_s[d(s)^2]/(4m^2)`.

Boundary31/32 uses generic control (`V_{AA+CC} <= t/(h*m)` plus Cauchy-Schwarz/`|d|` control) to obtain the class-level t_star threshold. Boundary39/40/41/42/43/44/45/46/47/48/49/50/51/52/53/54/55/56 use the exact (D,d) structure on `r=1..18`. Here we compute the exact structure on `r=19`.

## 3. r=19 clumped subclass and exact (D,d) joint structure

**Definition (r=19 clumped BAL P=AC subclass).** For `w>=20`, let `S_{w,19} := A^{w-18} C^{w-18} (AC)^{18}` (length `h=2w`, `t=w-19`, `r=w-t=19`). This is the `r=19` member of the clumped family `A^{t+1}C^{t+1}(AC)^{w-t-1}`.

**Lemma R19-JOINT (exact (D,d) structure on S_{w,19}).** [proved] For `S_{w,19}`, `h=2w`, `t=w-19`, `w>=20`, and any window length `1<=m<h`:

1. *Nineteen boundary indicators and cyclic distances.* The nineteen AC transition positions are `a0=w-19` and `P_j=2w-36+2*j` for `j=0..17` (the eighteen internal AC block starts). The eighteen periodic AC positions form an equally-spaced block with pairwise cyclic-distance multiset `{2*17,4*16,6*15,8*14,10*13,12*12,14*11,16*10,18*9,20*8,22*7,24*6,26*5,28*4,30*3,32*2,34*1}` (with `d := min(d,h-d)` wrap convention for small h), and `a0` has distances to that block `{(w-17)*2,(w-15)*2,(w-13)*2,(w-11)*2,(w-9)*2,(w-7)*2,(w-5)*2,(w-3)*2,(w-1)*2}`. The nineteen CA transition positions are `Q_j=2w-37+2*j` for `j=0..18`, an equally-spaced periodic block with pairwise cyclic-distance multiset `{2*18,4*17,6*16,8*15,10*14,12*13,14*12,16*11,18*10,20*9,22*8,24*7,26*6,28*5,30*4,32*3,34*2,36*1}` (min-wrap). The 361 cross distances are the periodic-periodic cross distances `{1*36,3*34,5*32,7*30,9*28,11*26,13*24,15*22,17*20,19*18,21*16,23*14,25*12,27*10,29*8,31*6,33*4,35*2}` (min-wrap) together with the `a0`-to-CA distances `{(w-18)*2,(w-16)*2,(w-14)*2,(w-12)*2,(w-10)*2,(w-8)*2,(w-6)*2,(w-4)*2,(w-2)*2,w*1}`. For any two fixed positions at cyclic distance `delta`, the overlap count is `f(h,m,delta) := max(0,m-delta0) + max(0,m-(h-delta0))`, where `delta0=min(delta,h-delta)`.

2. *Exact variances and joint moments.* Let `dw(k) := min(k,h-k)`.
   - `V_AC = V19_AC(h,m,w) := 19/(h*m) + 2*(17*f(h,m,2) + 16*f(h,m,4) + 15*f(h,m,6) + 14*f(h,m,dw(8)) + 13*f(h,m,dw(10)) + 12*f(h,m,dw(12)) + 11*f(h,m,dw(14)) + 10*f(h,m,dw(16)) + 9*f(h,m,dw(18)) + 8*f(h,m,dw(20)) + 7*f(h,m,dw(22)) + 6*f(h,m,dw(24)) + 5*f(h,m,dw(26)) + 4*f(h,m,dw(28)) + 3*f(h,m,dw(30)) + 2*f(h,m,dw(32)) + 1*f(h,m,dw(34)) + 2*f(h,m,w-17) + 2*f(h,m,w-15) + 2*f(h,m,w-13) + 2*f(h,m,w-11) + 2*f(h,m,w-9) + 2*f(h,m,w-7) + 2*f(h,m,w-5) + 2*f(h,m,w-3) + 2*f(h,m,w-1))/(h*m^2) - 361/h^2`.
   - `V_CA = V19_CA(h,m) := 19/(h*m) + 2*(18*f(h,m,2) + 17*f(h,m,4) + 16*f(h,m,6) + 15*f(h,m,dw(8)) + 14*f(h,m,dw(10)) + 13*f(h,m,dw(12)) + 12*f(h,m,dw(14)) + 11*f(h,m,dw(16)) + 10*f(h,m,dw(18)) + 9*f(h,m,dw(20)) + 8*f(h,m,dw(22)) + 7*f(h,m,dw(24)) + 6*f(h,m,dw(26)) + 5*f(h,m,dw(28)) + 4*f(h,m,dw(30)) + 3*f(h,m,dw(32)) + 2*f(h,m,dw(34)) + 1*f(h,m,dw(36)))/(h*m^2) - 361/h^2`.
   - `E_s[I_ac^2] = 19*m/h + 2*(17*f(h,m,2) + 16*f(h,m,4) + 15*f(h,m,6) + 14*f(h,m,dw(8)) + 13*f(h,m,dw(10)) + 12*f(h,m,dw(12)) + 11*f(h,m,dw(14)) + 10*f(h,m,dw(16)) + 9*f(h,m,dw(18)) + 8*f(h,m,dw(20)) + 7*f(h,m,dw(22)) + 6*f(h,m,dw(24)) + 5*f(h,m,dw(26)) + 4*f(h,m,dw(28)) + 3*f(h,m,dw(30)) + 2*f(h,m,dw(32)) + 1*f(h,m,dw(34)) + 2*f(h,m,w-17) + 2*f(h,m,w-15) + 2*f(h,m,w-13) + 2*f(h,m,w-11) + 2*f(h,m,w-9) + 2*f(h,m,w-7) + 2*f(h,m,w-5) + 2*f(h,m,w-3) + 2*f(h,m,w-1))/h`.
   - `E_s[I_ca^2] = 19*m/h + 2*(18*f(h,m,2) + 17*f(h,m,4) + 16*f(h,m,6) + 15*f(h,m,dw(8)) + 14*f(h,m,dw(10)) + 13*f(h,m,dw(12)) + 12*f(h,m,dw(14)) + 11*f(h,m,dw(16)) + 10*f(h,m,dw(18)) + 9*f(h,m,dw(20)) + 8*f(h,m,dw(22)) + 7*f(h,m,dw(24)) + 6*f(h,m,dw(26)) + 5*f(h,m,dw(28)) + 4*f(h,m,dw(30)) + 3*f(h,m,dw(32)) + 2*f(h,m,dw(34)) + 1*f(h,m,dw(36)))/h`.
   - `E_s[I_ac*I_ca] = (36*f(h,m,1) + 34*f(h,m,3) + 32*f(h,m,5) + 30*f(h,m,7) + 28*f(h,m,dw(9)) + 26*f(h,m,dw(11)) + 24*f(h,m,dw(13)) + 22*f(h,m,dw(15)) + 20*f(h,m,dw(17)) + 18*f(h,m,dw(19)) + 16*f(h,m,dw(21)) + 14*f(h,m,dw(23)) + 12*f(h,m,dw(25)) + 10*f(h,m,dw(27)) + 8*f(h,m,dw(29)) + 6*f(h,m,dw(31)) + 4*f(h,m,dw(33)) + 2*f(h,m,dw(35)) + 2*f(h,m,w-18) + 2*f(h,m,w-16) + 2*f(h,m,w-14) + 2*f(h,m,w-12) + 2*f(h,m,w-10) + 2*f(h,m,w-8) + 2*f(h,m,w-6) + 2*f(h,m,w-4) + 2*f(h,m,w-2) + 1*f(h,m,w))/h`.
   - `E_s[d(s)^2] = E[I_ac^2] - 2*E[I_ac*I_ca] + E[I_ca^2]`.
   - `E_s[D(s)*d(s)] = -(E[I_ac^2]-E[I_ca^2])/m = 2*(f(h,m,2) + f(h,m,4) + f(h,m,6) + f(h,m,dw(8)) + f(h,m,dw(10)) + f(h,m,dw(12)) + f(h,m,dw(14)) + f(h,m,dw(16)) + f(h,m,dw(18)) + f(h,m,dw(20)) + f(h,m,dw(22)) + f(h,m,dw(24)) + f(h,m,dw(26)) + f(h,m,dw(28)) + f(h,m,dw(30)) + f(h,m,dw(32)) + f(h,m,dw(34)) + f(h,m,dw(36)) - 2*f(h,m,w-17) - 2*f(h,m,w-15) - 2*f(h,m,w-13) - 2*f(h,m,w-11) - 2*f(h,m,w-9) - 2*f(h,m,w-7) - 2*f(h,m,w-5) - 2*f(h,m,w-3) - 2*f(h,m,w-1))/(h*m)`.
   - `V_{AA+CC} = V_AC + V_CA + 2*(E[I_ac*I_ca]/m^2 - 361/h^2) = 4*(V_AC + E[D*d]/(2m) - E[d^2]/(4m^2))`.

3. *Exact decomposition (no Cauchy-Schwarz loss).* `V_AC = V_{AA+CC}/4 - E[D*d]/(2m) + E[d^2]/(4m^2)` holds exactly (identity), and the symmetric CA decomposition holds with `d_C=-d`.

4. *Slack over boundary31 CS bound (explicit).* The boundary31/32 Cauchy-Schwarz bound `V_AC <= B_CS := (sqrt(V_{AA+CC})/2 + 1/(2m))^2` (using the telescoping bound `|d|<=1`, which holds for all A/C-only words regardless of r) holds on `S_{w,19}` but is slack. At `L=1000, m=998, h=2,133,096` (`w=1,066,548`, `t=1,066,529`) one has `V_AC = 1.5076232592962858e-07`, `V_{AA+CC} = 6.3528732399572490e-07`, `B_CS = 8.0914805306987030e-07`, so `B_CS / V_AC = 5.3670441078731885` (CS is 5.37x looser on this r=19 point; for CA the same B_CS is 4.835033416949882 times looser than `V_CA = 1.6735107770574850e-07`).

*Proof.* (1) is immediate from the word `A^{w-18}C^{w-18}(AC)^{18}`: AC occurs at the A-run/C-run boundary `w-19` and at the eighteen internal AC blocks `2w-36+2*j`, `j=0..17`; CA occurs at `2w-37+2*j`, `j=0..18`. The periodic block distances are the standard equally-spaced-circle distance multiset (18 points spacing 2 give 2k with count 18-k for k=1..17; 19 points spacing 2 give 2k with count 19-k for k=1..18). The a0 distances to the 18-point AC block are `min(w-17+2*j, w+17-2*j)` for `j=0..17`, i.e. `{(w-17)*2,(w-15)*2,(w-13)*2,(w-11)*2,(w-9)*2,(w-7)*2,(w-5)*2,(w-3)*2,(w-1)*2}`. The cross distances decompose into periodic-periodic odd distances `2k-1` with count `2*(19-k)` (`k=1..18`, total 342) and a0-to-CA distances `min(w-18+2*k,w+18-2*k)` for `k=0..18`, i.e. `{(w-18)*2,(w-16)*2,(w-14)*2,(w-12)*2,(w-10)*2,(w-8)*2,(w-6)*2,(w-4)*2,(w-2)*2,w*1}` (total 19). The overlap formula is the standard circular two-indicator intersection count. (2) For r 0/1 indicators with pairwise distances `delta_{pq}`, `E[(sum I_p)^2]=r*m/h + 2*sum_{p<q} f(h,m,delta_{pq})/h`, hence `Var(sum I_p/m)=r/(h*m)+2*sum_{p<q} f(h,m,delta_{pq})/(h*m^2)-r^2/h^2`; substituting the AC/CA/cross distance multisets gives the displayed formulas. Since `I_{AA+CC}=m-I_ac-I_ca` and `f_{AA+CC}=h-2r=h-38`, `D=r/h-(I_ac+I_ca)/m` and `E[D*d]=-(E[I_ac^2]-E[I_ca^2])/m`; substituting the AC/CA self-overlap sums gives the displayed formula. The two V_{AA+CC} formulas are the direct variance expansion and the AC decomposition identity. (3) is algebraic (verified by finite identity in the verifier). (4) is the boundary31 CS bound evaluated at the displayed point (verifier block C). QED.

## 4. Improved singleton-AC/CA route-D Bernstein certificate on the r=19 subclass

For `S_{w,19}` (`t=w-19=h/2-19`), the singleton-AC (or CA) precision target is `eps = |delta_AC|/(3*h^2) = 2*t/(3*h^2)`. Using the exact V_AC (or V_CA) from Lemma R19-JOINT, the Lemma-CMB route-D Bernstein sufficient condition is

`N_needed_exact(h,L;pair) <= c_B*h^4/L`,

where

`N_needed_exact(h,L;pair) := ln8192 * (2*(3*rho^2/m + V19_pair^{(pair)}) / eps^2 + 2*(R^2+1)/(3*eps))`, `V19_pair^{(AC)}=V19_AC(h,m,w)`, `V19_pair^{(CA)}=V19_CA(h,m)`, `eps=2*(h/2-19)/(3*h^2)`.

**Proposition R19-ACCA-EXACT (exact (D,d)-structure certificate on S_{w,19}).** [proved algebra + finite arithmetic]

1. *Certified subclass (improved constant/threshold over boundary31 class-level CS on this subclass).* For fixed `L>=3, p=2, m=p*floor((L-1)/p)`, the r=19 clumped word `S_{w,19}=A^{w-18}C^{w-18}(AC)^{18}` (`h=2w>=40`, `t=w-19`) is certified by the singleton-AC/CA Lemma-CMB route-D Bernstein certificate using exact V_AC or exact V_CA iff the corresponding `N_needed_exact(h,L;pair) <= c_B*h^4/L`.

2. *Concrete comparison at the boundary31-empty class-level point.* At `L=1000, p=2, m=998, h=2,133,096` (`w=1,066,548`, `t=1,066,529`, just above `H_D`): the boundary31/32 class-level CS t_star is `t_star_AC_CS = 64,492,651 > 1,066,529` (empty on the whole BAL-AC range at this h), so the class-level CS certificate is empty for `S_{w,19}` at this point. The exact (D,d)-structure certificate is certified for AC with ratio `N_needed_exact/budget = 6.2565677678374640e-06` and for CA with ratio `N_needed_exact/budget = 6.2565988140768273e-06`.

3. *Small-h exact boundary for the r=19 subclass (L=1000, m=998, h>m).* For `L=1000,p=2,m=998`, over even `h` with `h>m` (so the fixed-L window length is meaningful), the exact r=19 singleton-AC certificate is fail-closed at `h=5444` and certified at `h=5446`; the exact r=19 singleton-CA certificate is fail-closed at `h=5448` and certified at `h=5450` (CA is slightly tighter at this fixed h). Both are certified at all sampled larger even `h` (6000, 10000, 50000, 100000, 10^6, 10^7). (Finite arithmetic; no asymptotic claim beyond the sampled/explicit values stated.)

4. *Meaning of the improvement.* The improvement is in spatial-variance control: boundary31/32's class-level threshold uses the generic `V_{AA+CC} <= t/(h*m)` bound together with Cauchy-Schwarz/`|d|` control, which is far looser than the actual r=19 structure. On the actual r=19 word the CS variance bound is also 5.37x looser than exact V_AC (4.84x for CA) because it does not use the actual three-hundred-sixty-one-indicator joint structure. The channel constants, run word, pair, budget, and route-D form are unchanged.

*Proof.* (1) is Bernstein/CMB with the exact V_AC/V_CA from Lemma R19-JOINT. (2),(3) are finite arithmetic (verifier block C). (4) is the coefficient/ratio comparison (verifier blocks B/C). QED.

## 5. What this does not show

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No whole-BAL-class replacement of the boundary31/32 CS bound; the exact formulas here use the r=19 clumped joint structure (`f_AC=f_CA=19`) and do not extend to general r without a new argument.
- No claim that r=19 is worst-case for singleton AC/CA; it is an explicit certified subclass where the exact joint structure is better than the class-level CS threshold.
- No bounded-r-family theorem (this is only the `r=19` case).
- No claim that every below-class-level-threshold BAL P=AC word is certified by some other exact joint-structure argument.
- No direct `h`-recovery without the PM(6) winding-count/`C,p` contract.
- No claim for `L=2` (degenerate `m=0` outside route-D meter domain) or for larger alphabets / different run words.
- No Lean proof.

## 6. Verifier

[verify_506_bal_pairmeter_boundary57.py](verify_506_bal_pairmeter_boundary57.py) (stdlib, `python3 -I`). It checks: [A] constants and finite singleton V2 evaluations for AC/CA/AA; [B] r=19 subclass identity (`A^{w-18}C^{w-18}(AC)^{18}`, counts, AC/CA positions and distances), exact V_AC/V_CA/V_{AA+CC}/E[d^2]/E[D*d] closed forms, direct-vs-decomposition V_{AA+CC} agreement, and CS-bound validity on sampled r=19 instances (direct O(h*m) checks for moderate h and formula-only checks for large h); [C] class-level boundary31 CS t_star empty-vs-exact-certified comparison at `h=2,133,096` for both AC and CA (`t_star_CS=64,492,651 > t=1,066,529`, empty on the whole BAL-AC range at this h, but exact ratios ~6.2565677678374640e-06 / ~6.2565988140768273e-06), CS slack ratios (5.37x AC, 4.84x CA), small-h threshold AC 5444 fail / 5446 pass and CA 5448 fail / 5450 pass (over `h>m`), sampled larger-h certification, and h=10^7 comparison by formula; [D] exact AC decomposition identity on sampled A/C-only words and r=19 joint-structure formula agreement; [L] local links and the no-closure marker. `--mutate` makes one block fail and exits 1.

## 7. Ledger

- Question: give one concrete remaining BAL pair-meter gap/boundary not yet certified on optimal-noisy (boundary56 recommended extending exact (D,d) joint structure to fixed `r>=19` clumped BAL P=AC subclass); provide an exact certified subclass or fail-closed obstruction with explicit witness/constants (#506 M2).
- Result: certified subclass with improved constant/threshold. On the r=19 clumped BAL P=AC subclass `S_{w,19}=A^{w-18}C^{w-18}(AC)^{18}` (`h=2w, t=w-19, r=19`), the (D,d) joint structure is exact: AC is the outlier `a0=w-19` plus 18 periodic points giving periodic distances `{2*17,4*16,6*15,8*14,10*13,12*12,14*11,16*10,18*9,20*8,22*7,24*6,26*5,28*4,30*3,32*2,34*1}` and a0 distances `{(w-17)*2,(w-15)*2,(w-13)*2,(w-11)*2,(w-9)*2,(w-7)*2,(w-5)*2,(w-3)*2,(w-1)*2}`; CA is a 19-point periodic block giving `{2*18,4*17,6*16,8*15,10*14,12*13,14*12,16*11,18*10,20*9,22*8,24*7,26*6,28*5,30*4,32*3,34*2,36*1}`; cross distances are periodic-periodic odd `{1*36,3*34,5*32,7*30,9*28,11*26,13*24,15*22,17*20,19*18,21*16,23*14,25*12,27*10,29*8,31*6,33*4,35*2}` plus a0-CA `{(w-18)*2,(w-16)*2,(w-14)*2,(w-12)*2,(w-10)*2,(w-8)*2,(w-6)*2,(w-4)*2,(w-2)*2,w*1}` (all with min-wrap). Closed forms: `V_AC=19/(h*m)+2*(17*f2+16*f4+15*f6+14*f8+13*f10+12*f12+11*f14+10*f16+9*f18+8*f20+7*f22+6*f24+5*f26+4*f28+3*f30+2*f32+1*f34+2*f(w-17)+2*f(w-15)+2*f(w-13)+2*f(w-11)+2*f(w-9)+2*f(w-7)+2*f(w-5)+2*f(w-3)+2*f(w-1))/(h*m^2)-361/h^2`, `V_CA=19/(h*m)+2*(18*f2+17*f4+16*f6+15*f8+14*f10+13*f12+12*f14+11*f16+10*f18+9*f20+8*f22+7*f24+6*f26+5*f28+4*f30+3*f32+2*f34+1*f36)/(h*m^2)-361/h^2`, `E[I_ac*I_ca]=(36*f1+34*f3+32*f5+30*f7+28*f9+26*f11+24*f13+22*f15+20*f17+18*f19+16*f21+14*f23+12*f25+10*f27+8*f29+6*f31+4*f33+2*f35+2*f(w-18)+2*f(w-16)+2*f(w-14)+2*f(w-12)+2*f(w-10)+2*f(w-8)+2*f(w-6)+2*f(w-4)+2*f(w-2)+1*f(w))/h`, `E[D*d]=2*(f2+f4+f6+f8+f10+f12+f14+f16+f18+f20+f22+f24+f26+f28+f30+f32+f34+f36-2*f(w-17)-2*f(w-15)-2*f(w-13)-2*f(w-11)-2*f(w-9)-2*f(w-7)-2*f(w-5)-2*f(w-3)-2*f(w-1))/(h*m)`, and `V_AC=V_{AA+CC}/4-E[D*d]/(2m)+E[d^2]/(4m^2)` holds exactly. At `L=1000,m=998,h=2,133,096` the class-level boundary31 CS t_star is empty (`64,492,651 > t=1,066,529`, exceeding the whole BAL-AC range) but the exact-structure singleton-AC/CA route-D Bernstein certificate is certified (AC ratio 6.2565677678374640e-06, CA ratio 6.2565988140768273e-06); the CS variance bound is 5.37x looser than exact V_AC on this point (4.84x for CA). For `L=1000,m=998` (over `h>m`) the exact r=19 AC certificate has small-h boundary 5444 fail / 5446 pass and the CA certificate has 5448 fail / 5450 pass (and sampled larger h certified).
- Epistemic class: proved algebraic identity/decomposition and finite numerical instantiation/boundary.
- Assumptions: scope lock of #506 M2; imported Lemma PM/CMB, boundary31/32 AC spatial identities and BAL-PAC-EXH.
- Evidence: this note, `python3 -I docs/research/verify_506_bal_pairmeter_boundary57.py`.
- Failed approaches: not a failed approach; this extends boundary56's exact-joint-structure route to r=19. The class-level CS threshold remains the fail-closed class-level route on this point.
- Recommended next packet: extend the exact (D,d) joint-structure computation to fixed `r>=20` (or a bounded-r family with an explicit r-uniform formula/argument) for the clumped BAL P=AC subclass, giving either explicit closed/controlled formulas and an improved certified threshold over boundary31, or an explicit obstruction showing the class-level CS threshold cannot be uniformly improved by this route at that r; alternatively move to a non-pair-indicator statistic on a below-floor BAL instance with an explicit budget comparison.
