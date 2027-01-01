# BAL pair-meter boundary 40: r=2 clumped exact (D,d) joint-structure singleton-AC/CA route-D certificate on BAL P=AC (improved over boundary31 class-level CS threshold) (#506 M2, epsilon=1/20)

**Status.** Exact small checked step (certified subclass with explicit improved constant/threshold for one named route: singleton AC/CA route-D on the r=2 clumped BAL P=AC subclass, using the exact (D,d) joint structure rather than the boundary31/32 class-level Cauchy-Schwarz+generic-V_{AA+CC} bound). No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of common length L, the estimator receives neither h nor B, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. Only the M2 BAL pair-meter budget question below is in scope.

"BAL" here means the balanced-letter dominant-run single-letter-obstructed family in the XREP-RM sense ([bal-meter-506.md](bal-meter-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)): `P=AC`, `p=2`, `delta_A=delta_C=0`.

## 0. Question

[bal-pairmeter-boundary39-506.md](bal-pairmeter-boundary39-506.md) certifies the maximal-clump subclass (`r=f_AC=f_CA=1`, `S_w=A^wC^w`) by an exact (D,d) joint-structure computation and recommends: "extend the exact (D,d) joint-structure computation to a larger explicit BAL P=AC subclass where `f_AC=f_CA=r>=2` is fixed (or bounded) so that V_AC is still controlled explicitly enough to give an improved certified threshold over boundary31, or give a fail-closed obstruction showing no such uniform improvement exists for that larger subclass; ..."

This note takes the first option on the next fixed-r subclass `r=2`. On this explicit subclass the (D,d) joint structure is again fully explicit (four boundary indicators with fixed cyclic distances), giving exact V_AC/V_CA/E[d^2]/E[D*d] formulas and an improved singleton-AC/CA route-D Bernstein certificate: at the boundary31/39 comparison point just above `H_D` (`L=1000, h=2,133,096`) the class-level boundary31 CS t_star is empty for `r=2` (`t=w-2=1,066,546 < t_star_AC_CS=64,492,651`) while the exact (D,d)-structure certificate is certified for both AC and CA with large margin. This is a certified subclass with an improved constant/threshold, not a closure of BAL.

## 1. Sources

- [bal-pairmeter-boundary39-506.md](bal-pairmeter-boundary39-506.md) (r=1 maximal-clump exact (D,d) structure; recommendation).
- [bal-pairmeter-boundary31-506.md](bal-pairmeter-boundary31-506.md) (singleton AC route-D; Lemma AC-SV / CS bound).
- [bal-pairmeter-boundary32-506.md](bal-pairmeter-boundary32-506.md) (whole BAL P=AC class / alphabet exhaustion; CA route-D).
- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) (Lemma CMB / combined budget).
- [bal-meter-506.md](bal-meter-506.md) (Lemma PM, BAL witness).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock).

## 2. Setup

Use Lemma PM/CMB notation [imported]. Fix `P=AC`, `p=2`, `rho = 3307/3136`, `R = 59/56`, `c_B = 1/52500`, `ln8192 := ln(8192)`, `L >= 3`, `m = p*floor((L-1)/p) >= 2`. For `S` a BAL P=AC circular word of length `h=2w>=4`, `1<=t<=w-1`, Lemma BAL-PAC-EXH gives `f_AA=f_CC=t`, `f_AC=f_CA=w-t`, `n_AC=n_CA=1`, `delta_AC = p*f_AC - n_AC*h = -2t != 0` [imported, boundary31/32].

For an A/C-only window, write `x_i := 1_{S_i=='A'}`, `D(s) := cnt_{AA+CC}(s,m)/m - f_{AA+CC}/h`, `d(s) := cnt_AC(s,m)-cnt_CA(s,m) = x_s-x_{s+m} in {-r,...,r}` on the clumped family with `r` AC transitions (Lemma AC-TELE, boundary31/32, [imported]). The exact singleton-AC decomposition is

`V_AC = V_{AA+CC}/4 - E_s[D(s)*d(s)]/(2m) + E_s[d(s)^2]/(4m^2)`.

Boundary31/32 uses generic control (`V_{AA+CC} <= t/(h*m)` plus Cauchy-Schwarz/|d| control) to obtain the class-level t_star threshold. Boundary39 uses the exact (D,d) structure on `r=1`. Here we compute the exact structure on `r=2`.

## 3. r=2 clumped subclass and exact (D,d) joint structure

**Definition (r=2 clumped BAL P=AC subclass).** For `w>=3`, let `S_{w,2} := A^{w-1} C^{w-1} A C` (length `h=2w`, `t=w-2`, `r=w-t=2`). This is the `r=2` member of the clumped family `A^{t+1}C^{t+1}(AC)^{w-t-1}`.

**Lemma R2-JOINT (exact (D,d) structure on S_{w,2}).** [proved] For `S_{w,2}`, `h=2w`, `t=w-2`, and any window length `1<=m<h`:

1. *Four boundary indicators and cyclic distances.* The two AC transition positions are `a1=w-2` and `a2=2w-2` (cyclic distance `w=h/2`, antipodal). The two CA transition positions are `c1=2w-3` and `c2=2w-1` (cyclic distance `2`). The four cross distances are `1,1,w-1,w-1`. For any two fixed positions at cyclic distance `delta`, the overlap count is `f(h,m,delta) := max(0,m-delta0) + max(0,m-(h-delta0))`, where `delta0=min(delta,h-delta)`.

2. *Exact variances and joint moments.*
   - `V_AC = V_pair(h,m,w) = 2/(h*m) + 4*max(0,m-w)/(h*m^2) - 4/h^2`.
   - `V_CA = V_pair(h,m,2) = 2/(h*m) + 2*(max(0,m-2)+max(0,m-(h-2)))/(h*m^2) - 4/h^2`.
   - `E_s[d(s)^2] = E[I_ac^2] - 2*E[I_ac*I_ca] + E[I_ca^2]`, where `E[I_ac^2]=2*m/h + 2*f(h,m,w)/h`, `E[I_ca^2]=2*m/h + 2*f(h,m,2)/h`, `E[I_ac*I_ca]=(2*f(h,m,1)+2*f(h,m,w-1))/h`.
   - `E_s[D(s)*d(s)] = -2*(f(h,m,w)-f(h,m,2))/(h*m)`.
   - `V_{AA+CC} = V_AC + V_CA + 2*(E[I_ac*I_ca]/m^2 - 4/h^2) = 4*(V_AC + E[D*d]/(2m) - E[d^2]/(4m^2))`.

3. *Exact decomposition (no Cauchy-Schwarz loss).* `V_AC = V_{AA+CC}/4 - E[D*d]/(2m) + E[d^2]/(4m^2)` holds exactly (identity), and the symmetric CA decomposition holds with `d_C=-d`.

4. *Slack over boundary31 CS bound (explicit).* The boundary31/32 Cauchy-Schwarz bound `V_AC <= B_CS := (sqrt(V_{AA+CC})/2 + 1/(2m))^2` holds on `S_{w,2}` but is slack. At `L=1000, m=998, h=2,133,096` (`w=1,066,548`, `t=1,066,546`) one has `V_AC = 9.386041731900981e-10`, `V_{AA+CC} = 4.690134503761596e-09`, `B_CS / V_AC = 305.2260473261628...` (CS is 305.23x looser on this r=2 point; for CA the same B_CS is 152.69x looser than V_CA).

*Proof.* (1) is immediate from the word `A^{w-1}C^{w-1}AC`: AC occurs at the A-run/C-run boundary `w-2` and at the internal AC block `2w-2`; CA occurs at `2w-3` and at the wrap `2w-1`. The cyclic distances follow. The overlap formula is the standard circular two-indicator intersection count. (2) For a pair of 0/1 indicators at distance `delta`, `E[I_p]=m/h`, `E[I_p I_q]=f(h,m,delta)/h`, hence `V_pair(h,m,delta)=2*m/h/m^2 + 2*f(h,m,delta)/(h*m^2) - 4/h^2`; the antipodal case gives the displayed V_AC and distance 2 gives V_CA. The cross moment is the sum over the four ACxCA pairs. Since `I_{AA+CC}=m-I_ac-I_ca` and `f_{AA+CC}=h-4`, `D=4/h-(I_ac+I_ca)/m` and `E[D*d]=-(E[I_ac^2]-E[I_ca^2])/m=-2*(f(h,m,w)-f(h,m,2))/(h*m)`. The two V_{AA+CC} formulas are the direct variance expansion and the AC decomposition identity. (3) is algebraic (verified by finite identity in the verifier). (4) is the boundary31 CS bound evaluated at the displayed point (verifier block C). QED.

## 4. Improved singleton-AC/CA route-D Bernstein certificate on the r=2 subclass

For `S_{w,2}` (`t=w-2=h/2-2`), the singleton-AC (or CA) precision target is `eps = |delta_AC|/(3*h^2) = 2*t/(3*h^2)`. Using the exact V_AC (or V_CA) from Lemma R2-JOINT, the Lemma-CMB route-D Bernstein sufficient condition is

`N_needed_exact(h,L;pair) <= c_B*h^4/L`,

where

`N_needed_exact(h,L;pair) := ln8192 * (2*(3*rho^2/m + V_pair^{(pair)}) / eps^2 + 2*(R^2+1)/(3*eps))`, `V_pair^{(AC)}=V_pair(h,m,w)`, `V_pair^{(CA)}=V_pair(h,m,2)`, `eps=2*(h/2-2)/(3*h^2)`.

**Proposition R2-ACCA-EXACT (exact (D,d)-structure certificate on S_{w,2}).** [proved algebra + finite arithmetic]

1. *Certified subclass (improved constant/threshold over boundary31 class-level CS on this subclass).* For fixed `L>=3, p=2, m=p*floor((L-1)/p)`, the r=2 clumped word `S_{w,2}=A^{w-1}C^{w-1}AC` (`h=2w>=6`, `t=w-2`) is certified by the singleton-AC/CA Lemma-CMB route-D Bernstein certificate using exact V_AC or exact V_CA iff the corresponding `N_needed_exact(h,L;pair) <= c_B*h^4/L`.

2. *Concrete comparison at the boundary31-empty class-level point.* At `L=1000, p=2, m=998, h=2,133,096` (`w=1,066,548`, `t=1,066,546`, just above `H_D`): the boundary31/32 class-level CS t_star is `t_star_AC_CS = 64,492,651 > 1,066,546`, so the class-level CS certificate is empty for `S_{w,2}` at this point. The exact (D,d)-structure certificate is certified for AC with ratio `N_needed_exact/budget = 6.256087932362418e-06` and for CA with ratio `6.256089687047963e-06`.

3. *Small-h exact boundary for the r=2 subclass (L=1000).* For `L=1000,p=2,m=998`, the exact r=2 singleton-AC and singleton-CA certificates are fail-closed at `h=5374` and certified at `h=5376`; they are certified at all sampled larger even `h` (6000, 10000, 50000, 100000, 10^6, 10^7). (Finite arithmetic; no asymptotic claim beyond the sampled/explicit values stated.)

4. *Meaning of the improvement.* The improvement is in spatial-variance control: boundary31/32's class-level threshold uses the generic `V_{AA+CC} <= t/(h*m)` bound together with Cauchy-Schwarz/|d| control, which is far looser than the actual r=2 structure. On the actual r=2 word the CS variance bound is also 305.23x looser than exact V_AC (152.69x for CA) because it does not use the actual four-indicator joint structure. The channel constants, run word, pair, budget, and route-D form are unchanged.

*Proof.* (1) is Bernstein/CMB with the exact V_AC/V_CA from Lemma R2-JOINT. (2),(3) are finite arithmetic (verifier block C). (4) is the coefficient/ratio comparison (verifier blocks B/C). QED.

## 5. What this does not show

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No whole-BAL-class replacement of the boundary31/32 CS bound; the exact formulas here use the r=2 clumped joint structure (`f_AC=f_CA=2`) and do not extend to general r without a new argument.
- No claim that r=2 is worst-case for singleton AC/CA; it is an explicit certified subclass where the exact joint structure is better than the class-level CS threshold.
- No claim that every below-class-level-threshold BAL P=AC word is certified by some other exact joint-structure argument.
- No direct `h`-recovery without the PM(6) winding-count/`C,p` contract.
- No claim for `L=2` (degenerate `m=0` outside route-D meter domain) or for larger alphabets / different run words.
- No Lean proof.

## 6. Verifier

[verify_506_bal_pairmeter_boundary40.py](verify_506_bal_pairmeter_boundary40.py) (stdlib, `python3 -I`). It checks: [A] constants and finite singleton V2 evaluations for AC/CA; [B] r=2 subclass identity (`A^{w-1}C^{w-1}AC`, counts, AC/CA positions and distances), exact V_AC/V_CA/V_{AA+CC}/E[d^2]/E[D*d] closed forms, direct-vs-decomposition V_{AA+CC} agreement, d range, exact decomposition identity, and CS-bound validity on sampled r=2 instances; [C] class-level CS t_star empty-vs-exact-certified comparison at `h=2,133,096` for both AC and CA (`t_star_CS=64,492,651 > t=1,066,546` but exact ratios ~6.256e-6), CS slack ratios (305.23x AC, 152.69x CA), small-h threshold 5374 fail / 5376 pass for AC and CA, sampled larger-h certification, and h=10^7 comparison; [D] exact AC decomposition identity on sampled BAL P=AC words and r=2 joint-structure formula agreement; [L] local links and the no-closure marker. `--mutate` makes one block fail and exits 1.

## 7. Ledger

- Question: give one concrete remaining BAL pair-meter gap/boundary not yet certified on optimal-noisy (boundary39 recommended extending exact (D,d) joint structure to a larger explicit BAL P=AC subclass with fixed `f_AC=f_CA=r>=2`); provide an exact certified subclass or fail-closed obstruction with explicit witness/constants (#506 M2).
- Result: certified subclass with improved constant/threshold. On the r=2 clumped BAL P=AC subclass `S_{w,2}=A^{w-1}C^{w-1}AC` (`h=2w, t=w-2, r=2`), the (D,d) joint structure is exact: AC positions are antipodal (distance `w`) and CA positions have distance 2, with cross distances 1,1,w-1,w-1. Closed forms: `V_AC=2/(h*m)+4*max(0,m-w)/(h*m^2)-4/h^2`, `V_CA=2/(h*m)+2*(max(0,m-2)+max(0,m-(h-2)))/(h*m^2)-4/h^2`, `E[d^2]` and `E[D*d]=-2*(f(h,m,w)-f(h,m,2))/(h*m)` are explicit, and `V_AC=V_{AA+CC}/4-E[D*d]/(2m)+E[d^2]/(4m^2)` holds exactly. At `L=1000,m=998,h=2,133,096` the class-level boundary31 CS t_star is empty (`64,492,651 > t=1,066,546`) but the exact-structure singleton-AC/CA route-D Bernstein certificate is certified (AC ratio 6.256087932362418e-6, CA ratio 6.256089687047963e-6); the CS variance bound is 305.23x looser than exact V_AC on this point. For `L=1000` the exact r=2 AC/CA certificate has small-h boundary 5374 fail / 5376 pass (and sampled larger h certified).
- Epistemic class: proved algebraic identity/decomposition and finite numerical instantiation/boundary.
- Assumptions: scope lock of #506 M2; imported Lemma PM/CMB, boundary31/32 AC spatial identities and BAL-PAC-EXH.
- Evidence: this note, `python3 -I docs/research/verify_506_bal_pairmeter_boundary40.py`.
- Failed approaches: not a failed approach; this extends boundary39's exact-joint-structure route to r=2. The class-level CS threshold remains the fail-closed class-level route on this point.
- Recommended next packet: extend the exact (D,d) joint-structure computation to fixed `r>=3` (or a bounded-r family) for the clumped BAL P=AC subclass, giving either explicit closed/controlled formulas and an improved certified threshold over boundary31, or an explicit obstruction showing the class-level CS threshold cannot be uniformly improved by this route at that r; alternatively move to a non-pair-indicator statistic on a below-floor BAL instance with an explicit budget comparison.
