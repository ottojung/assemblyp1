# BAL pair-meter boundary 42: r=4 clumped exact (D,d) joint-structure singleton-AC/CA route-D certificate on BAL P=AC (improved over boundary31 class-level CS threshold) (#506 M2, epsilon=1/20)

**Status.** Exact small checked step (certified subclass with explicit improved constant/threshold for one named route: singleton AC/CA route-D on the r=4 clumped BAL P=AC subclass, using the exact (D,d) joint structure rather than the boundary31/32 class-level Cauchy-Schwarz+generic-V_{AA+CC} bound). No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of common length L, the estimator receives neither h nor B, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. Only the M2 BAL pair-meter budget question below is in scope.

"BAL" here means the balanced-letter dominant-run single-letter-obstructed family in the XREP-RM sense ([bal-meter-506.md](bal-meter-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)): `P=AC`, `p=2`, `delta_A=delta_C=0`.

## 0. Question

[bal-pairmeter-boundary41-506.md](bal-pairmeter-boundary41-506.md) certifies the r=3 clumped subclass (`S_{w,3}=A^{w-2}C^{w-2}(AC)^2`, `r=f_AC=f_CA=3`) by an exact (D,d) joint-structure computation and recommends: "extend the exact (D,d) joint-structure computation to fixed `r>=4` (or a bounded-r family with an explicit r-uniform formula/argument) for the clumped BAL P=AC subclass, giving either explicit closed/controlled formulas and an improved certified threshold over boundary31, or an explicit obstruction showing the class-level CS threshold cannot be uniformly improved by this route at that r; ..."

This note takes the first option at fixed `r=4`. On this explicit subclass the (D,d) joint structure is again fully explicit (four AC and four CA boundary indicators with fixed cyclic-distance patterns), giving exact V_AC/V_CA/E[d^2]/E[D*d] formulas and an improved singleton-AC/CA route-D Bernstein certificate: at the boundary31/39/40/41 comparison point just above `H_D` (`L=1000, h=2,133,096`) the class-level boundary31 CS t_star is empty for `r=4` (`t=w-4=1,066,544 < t_star_AC_CS=64,492,651`) while the exact (D,d)-structure certificate is certified for both AC and CA with large margin. This is a certified subclass with an improved constant/threshold, not a closure of BAL and not a bounded-r-family theorem.

## 1. Sources

- [bal-pairmeter-boundary41-506.md](bal-pairmeter-boundary41-506.md) (r=3 clumped exact (D,d) structure; recommendation).
- [bal-pairmeter-boundary40-506.md](bal-pairmeter-boundary40-506.md) (r=2 clumped exact (D,d) structure).
- [bal-pairmeter-boundary39-506.md](bal-pairmeter-boundary39-506.md) (r=1 maximal-clump exact (D,d) structure).
- [bal-pairmeter-boundary31-506.md](bal-pairmeter-boundary31-506.md) (singleton AC route-D; Lemma AC-SV / CS bound).
- [bal-pairmeter-boundary32-506.md](bal-pairmeter-boundary32-506.md) (whole BAL P=AC class / alphabet exhaustion; CA route-D).
- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) (Lemma CMB / combined budget).
- [bal-meter-506.md](bal-meter-506.md) (Lemma PM, BAL witness).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock).

## 2. Setup

Use Lemma PM/CMB notation [imported]. Fix `P=AC`, `p=2`, `rho = 3307/3136`, `R = 59/56`, `c_B = 1/52500`, `ln8192 := ln(8192)`, `L >= 3`, `m = p*floor((L-1)/p) >= 2`. For `S` a BAL P=AC circular word of length `h=2w>=4`, `1<=t<=w-1`, Lemma BAL-PAC-EXH gives `f_AA=f_CC=t`, `f_AC=f_CA=w-t`, `n_AC=n_CA=1`, `delta_AC = p*f_AC - n_AC*h = -2t != 0` [imported, boundary31/32].

For an A/C-only window, write `x_i := 1_{S_i=='A'}`, `D(s) := cnt_{AA+CC}(s,m)/m - f_{AA+CC}/h`, `d(s) := cnt_AC(s,m)-cnt_CA(s,m) = x_s-x_{s+m} in {-1,0,1}` (telescoping identity, Lemma AC-TELE, boundary31/32, [imported]; the r=4 clumped subclass has four AC/CA transitions but the window difference is still in `{-1,0,1}`). The exact singleton-AC decomposition is

`V_AC = V_{AA+CC}/4 - E_s[D(s)*d(s)]/(2m) + E_s[d(s)^2]/(4m^2)`.

Boundary31/32 uses generic control (`V_{AA+CC} <= t/(h*m)` plus Cauchy-Schwarz/`|d|` control) to obtain the class-level t_star threshold. Boundary39/40/41 use the exact (D,d) structure on `r=1,2,3`. Here we compute the exact structure on `r=4`.

## 3. r=4 clumped subclass and exact (D,d) joint structure

**Definition (r=4 clumped BAL P=AC subclass).** For `w>=5`, let `S_{w,4} := A^{w-3} C^{w-3} (AC)^3` (length `h=2w`, `t=w-4`, `r=w-t=4`). This is the `r=4` member of the clumped family `A^{t+1}C^{t+1}(AC)^{w-t-1}`.

**Lemma R4-JOINT (exact (D,d) structure on S_{w,4}).** [proved] For `S_{w,4}`, `h=2w`, `t=w-4`, `w>=5`, and any window length `1<=m<h`:

1. *Four boundary indicators and cyclic distances.* The four AC transition positions are `a1=w-4`, `a2=2w-6`, `a3=2w-4`, `a4=2w-2` (pairwise cyclic-distance multiset `{2,2,4,w-2,w-2,w}`). The four CA transition positions are `c1=2w-7`, `c2=2w-5`, `c3=2w-3`, `c4=2w-1` (pairwise cyclic-distance multiset `{2,2,2,4,4,d6}` where `d6 := min(6, h-6)`). The sixteen cross distances are `{1,1,1,1,1,1,3,3,3,3,5,5,w-3,w-3,w-1,w-1}`. For any two fixed positions at cyclic distance `delta`, the overlap count is `f(h,m,delta) := max(0,m-delta0) + max(0,m-(h-delta0))`, where `delta0=min(delta,h-delta)`.

2. *Exact variances and joint moments.* Let `d6 := min(6,h-6)`.
   - `V_AC = V4_AC(h,m,w) := 4/(h*m) + 2*(2*f(h,m,2) + f(h,m,4) + 2*f(h,m,w-2) + f(h,m,w))/(h*m^2) - 16/h^2`.
   - `V_CA = V4_CA(h,m) := 4/(h*m) + 2*(3*f(h,m,2) + 2*f(h,m,4) + f(h,m,d6))/(h*m^2) - 16/h^2`.
   - `E_s[I_ac^2] = 4*m/h + 2*(2*f(h,m,2) + f(h,m,4) + 2*f(h,m,w-2) + f(h,m,w))/h`.
   - `E_s[I_ca^2] = 4*m/h + 2*(3*f(h,m,2) + 2*f(h,m,4) + f(h,m,d6))/h`.
   - `E_s[I_ac*I_ca] = (6*f(h,m,1) + 4*f(h,m,3) + 2*f(h,m,5) + 2*f(h,m,w-3) + 2*f(h,m,w-1))/h`.
   - `E_s[d(s)^2] = E[I_ac^2] - 2*E[I_ac*I_ca] + E[I_ca^2]`.
   - `E_s[D(s)*d(s)] = -(E[I_ac^2]-E[I_ca^2])/m = 2*(f(h,m,2) + f(h,m,4) - 2*f(h,m,w-2) - f(h,m,w) + f(h,m,d6))/(h*m)`.
   - `V_{AA+CC} = V_AC + V_CA + 2*(E[I_ac*I_ca]/m^2 - 16/h^2) = 4*(V_AC + E[D*d]/(2m) - E[d^2]/(4m^2))`.

3. *Exact decomposition (no Cauchy-Schwarz loss).* `V_AC = V_{AA+CC}/4 - E[D*d]/(2m) + E[d^2]/(4m^2)` holds exactly (identity), and the symmetric CA decomposition holds with `d_C=-d`.

4. *Slack over boundary31 CS bound (explicit).* The boundary31/32 Cauchy-Schwarz bound `V_AC <= B_CS := (sqrt(V_{AA+CC})/2 + 1/(2m))^2` (using the telescoping bound `|d|<=1`, which holds for all A/C-only words regardless of r) holds on `S_{w,4}` but is slack. At `L=1000, m=998, h=2,133,096` (`w=1,066,548`, `t=1,066,544`) one has `V_AC = 4.686369039733422e-09`, `V_{AA+CC} = 2.3420299749911534e-08`, `B_CS = 3.3352988798361734e-07`, so `B_CS / V_AC = 71.17021411582851...` (CS is 71.17x looser on this r=4 point; for CA the same B_CS is 44.50909291285472... times looser than `V_CA = 7.493522472737031e-09`).

*Proof.* (1) is immediate from the word `A^{w-3}C^{w-3}(AC)^3`: AC occurs at the A-run/C-run boundary `w-4` and at the three internal AC blocks `2w-6, 2w-4, 2w-2`; CA occurs at `2w-7, 2w-5, 2w-3, 2w-1`. The cyclic distances follow by direct modular subtraction (verified in the verifier for sampled `w`). The overlap formula is the standard circular two-indicator intersection count. (2) For r 0/1 indicators with pairwise distances `delta_{pq}`, `E[(sum I_p)^2]=r*m/h + 2*sum_{p<q} f(h,m,delta_{pq})/h`, hence `Var(sum I_p/m)=r/(h*m)+2*sum_{p<q} f(h,m,delta_{pq})/(h*m^2)-r^2/h^2`; substituting the AC/CA distance multisets gives the displayed V_AC, V_CA. The cross moment is the sum over the sixteen ACxCA pairs. Since `I_{AA+CC}=m-I_ac-I_ca` and `f_{AA+CC}=h-2r=h-8`, `D=r/h-(I_ac+I_ca)/m` and `E[D*d]=-(E[I_ac^2]-E[I_ca^2])/m`; substituting the AC/CA self-overlap sums gives the displayed formula. The two V_{AA+CC} formulas are the direct variance expansion and the AC decomposition identity. (3) is algebraic (verified by finite identity in the verifier). (4) is the boundary31 CS bound evaluated at the displayed point (verifier block C). QED.

## 4. Improved singleton-AC/CA route-D Bernstein certificate on the r=4 subclass

For `S_{w,4}` (`t=w-4=h/2-4`), the singleton-AC (or CA) precision target is `eps = |delta_AC|/(3*h^2) = 2*t/(3*h^2)`. Using the exact V_AC (or V_CA) from Lemma R4-JOINT, the Lemma-CMB route-D Bernstein sufficient condition is

`N_needed_exact(h,L;pair) <= c_B*h^4/L`,

where

`N_needed_exact(h,L;pair) := ln8192 * (2*(3*rho^2/m + V4_pair^{(pair)}) / eps^2 + 2*(R^2+1)/(3*eps))`, `V4_pair^{(AC)}=V4_AC(h,m,w)`, `V4_pair^{(CA)}=V4_CA(h,m)`, `eps=2*(h/2-4)/(3*h^2)`.

**Proposition R4-ACCA-EXACT (exact (D,d)-structure certificate on S_{w,4}).** [proved algebra + finite arithmetic]

1. *Certified subclass (improved constant/threshold over boundary31 class-level CS on this subclass).* For fixed `L>=3, p=2, m=p*floor((L-1)/p)`, the r=4 clumped word `S_{w,4}=A^{w-3}C^{w-3}(AC)^3` (`h=2w>=10`, `t=w-4`) is certified by the singleton-AC/CA Lemma-CMB route-D Bernstein certificate using exact V_AC or exact V_CA iff the corresponding `N_needed_exact(h,L;pair) <= c_B*h^4/L`.

2. *Concrete comparison at the boundary31-empty class-level point.* At `L=1000, p=2, m=998, h=2,133,096` (`w=1,066,548`, `t=1,066,544`, just above `H_D`): the boundary31/32 class-level CS t_star is `t_star_AC_CS = 64,492,651 > 1,066,544`, so the class-level CS certificate is empty for `S_{w,4}` at this point. The exact (D,d)-structure certificate is certified for AC with ratio `N_needed_exact/budget = 6.256118408859559e-06` and for CA with ratio `6.2561236623655e-06`.

3. *Small-h exact boundary for the r=4 subclass (L=1000, m=998, h>m).* For `L=1000,p=2,m=998`, over even `h` with `h>m` (so the fixed-L window length is meaningful), the exact r=4 singleton-AC and singleton-CA certificates are fail-closed at `h=5378` and certified at `h=5380`; they are certified at all sampled larger even `h` (6000, 10000, 50000, 100000, 10^6, 10^7). (Finite arithmetic; no asymptotic claim beyond the sampled/explicit values stated.)

4. *Meaning of the improvement.* The improvement is in spatial-variance control: boundary31/32's class-level threshold uses the generic `V_{AA+CC} <= t/(h*m)` bound together with Cauchy-Schwarz/`|d|` control, which is far looser than the actual r=4 structure. On the actual r=4 word the CS variance bound is also 71.17x looser than exact V_AC (44.51x for CA) because it does not use the actual sixteen-indicator joint structure. The channel constants, run word, pair, budget, and route-D form are unchanged.

*Proof.* (1) is Bernstein/CMB with the exact V_AC/V_CA from Lemma R4-JOINT. (2),(3) are finite arithmetic (verifier block C). (4) is the coefficient/ratio comparison (verifier blocks B/C). QED.

## 5. What this does not show

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No whole-BAL-class replacement of the boundary31/32 CS bound; the exact formulas here use the r=4 clumped joint structure (`f_AC=f_CA=4`) and do not extend to general r without a new argument.
- No claim that r=4 is worst-case for singleton AC/CA; it is an explicit certified subclass where the exact joint structure is better than the class-level CS threshold.
- No bounded-r-family theorem (this is only the `r=4` case).
- No claim that every below-class-level-threshold BAL P=AC word is certified by some other exact joint-structure argument.
- No direct `h`-recovery without the PM(6) winding-count/`C,p` contract.
- No claim for `L=2` (degenerate `m=0` outside route-D meter domain) or for larger alphabets / different run words.
- No Lean proof.

## 6. Verifier

[verify_506_bal_pairmeter_boundary42.py](verify_506_bal_pairmeter_boundary42.py) (stdlib, `python3 -I`). It checks: [A] constants and finite singleton V2 evaluations for AC/CA; [B] r=4 subclass identity (`A^{w-3}C^{w-3}(AC)^3`, counts, AC/CA positions and distances, cross distances), exact V_AC/V_CA/V_{AA+CC}/E[d^2]/E[D*d] closed forms, direct-vs-decomposition V_{AA+CC} agreement, and CS-bound validity on sampled r=4 instances; [C] class-level CS t_star empty-vs-exact-certified comparison at `h=2,133,096` for both AC and CA (`t_star_CS=64,492,651 > t=1,066,544` but exact ratios ~6.2561e-6), CS slack ratios (71.17x AC, 44.51x CA), small-h threshold 5378 fail / 5380 pass for AC and CA (over `h>m`), sampled larger-h certification, and h=10^7 comparison; [D] exact AC decomposition identity on sampled BAL P=AC words and r=4 joint-structure formula agreement; [L] local links and the no-closure marker. `--mutate` makes one block fail and exits 1.

## 7. Ledger

- Question: give one concrete remaining BAL pair-meter gap/boundary not yet certified on optimal-noisy (boundary41 recommended extending exact (D,d) joint structure to fixed `r>=4` clumped BAL P=AC subclass); provide an exact certified subclass or fail-closed obstruction with explicit witness/constants (#506 M2).
- Result: certified subclass with improved constant/threshold. On the r=4 clumped BAL P=AC subclass `S_{w,4}=A^{w-3}C^{w-3}(AC)^3` (`h=2w, t=w-4, r=4`), the (D,d) joint structure is exact: AC positions have distances `{2,2,4,w-2,w-2,w}`, CA positions have distances `{2,2,2,4,4,min(6,h-6)}`, cross distances are `{1,1,1,1,1,1,3,3,3,3,5,5,w-3,w-3,w-1,w-1}`. Closed forms: `V_AC=4/(h*m)+2*(2*f(h,m,2)+f(h,m,4)+2*f(h,m,w-2)+f(h,m,w))/(h*m^2)-16/h^2`, `V_CA=4/(h*m)+2*(3*f(h,m,2)+2*f(h,m,4)+f(h,m,min(6,h-6)))/(h*m^2)-16/h^2`, `E[I_ac*I_ca]=(6*f(h,m,1)+4*f(h,m,3)+2*f(h,m,5)+2*f(h,m,w-3)+2*f(h,m,w-1))/h`, `E[D*d]=2*(f(h,m,2)+f(h,m,4)-2*f(h,m,w-2)-f(h,m,w)+f(h,m,min(6,h-6)))/(h*m)`, and `V_AC=V_{AA+CC}/4-E[D*d]/(2m)+E[d^2]/(4m^2)` holds exactly. At `L=1000,m=998,h=2,133,096` the class-level boundary31 CS t_star is empty (`64,492,651 > t=1,066,544`) but the exact-structure singleton-AC/CA route-D Bernstein certificate is certified (AC ratio 6.256118408859559e-06, CA ratio 6.2561236623655e-06); the CS variance bound is 71.17x looser than exact V_AC on this point (44.51x for CA). For `L=1000,m=998` (over `h>m`) the exact r=4 AC/CA certificate has small-h boundary 5378 fail / 5380 pass (and sampled larger h certified).
- Epistemic class: proved algebraic identity/decomposition and finite numerical instantiation/boundary.
- Assumptions: scope lock of #506 M2; imported Lemma PM/CMB, boundary31/32 AC spatial identities and BAL-PAC-EXH.
- Evidence: this note, `python3 -I docs/research/verify_506_bal_pairmeter_boundary42.py`.
- Failed approaches: not a failed approach; this extends boundary39/40/41's exact-joint-structure route to r=4. The class-level CS threshold remains the fail-closed class-level route on this point.
- Recommended next packet: extend the exact (D,d) joint-structure computation to fixed `r>=5` (or a bounded-r family with an explicit r-uniform formula/argument) for the clumped BAL P=AC subclass, giving either explicit closed/controlled formulas and an improved certified threshold over boundary31, or an explicit obstruction showing the class-level CS threshold cannot be uniformly improved by this route at that r; alternatively move to a non-pair-indicator statistic on a below-floor BAL instance with an explicit budget comparison.
