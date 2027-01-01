# BAL pair-meter boundary 48: r=10 clumped exact (D,d) joint-structure singleton-AC/CA route-D certificate on BAL P=AC (improved over boundary31 class-level CS threshold) (#506 M2, epsilon=1/20)

**Status.** Exact small checked step (certified subclass with explicit improved constant/threshold for one named route: singleton AC/CA route-D on the r=10 clumped BAL P=AC subclass, using the exact (D,d) joint structure rather than the boundary31/32 class-level Cauchy-Schwarz+generic-V_{AA+CC} bound). No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of common length L, the estimator receives neither h nor B, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. Only the M2 BAL pair-meter budget question below is in scope.

"BAL" here means the balanced-letter dominant-run single-letter-obstructed family in the XREP-RM sense ([bal-meter-506.md](bal-meter-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)): `P=AC`, `p=2`, `delta_A=delta_C=0`.

## 0. Question

[bal-pairmeter-boundary47-506.md](bal-pairmeter-boundary47-506.md) certifies the r=9 clumped subclass (`S_{w,9}=A^{w-8}C^{w-8}(AC)^8`, `r=f_AC=f_CA=9`) by an exact (D,d) joint-structure computation and recommends: "extend the exact (D,d) joint-structure computation to fixed `r>=10` (or a bounded-r family with an explicit r-uniform formula/argument) for the clumped BAL P=AC subclass, giving either explicit closed/controlled formulas and an improved certified threshold over boundary31, or an explicit obstruction showing the class-level CS threshold cannot be uniformly improved by this route at that r; ..."

This note takes the first option at fixed `r=10`. On this explicit subclass the (D,d) joint structure is again fully explicit (ten AC and ten CA boundary indicators with fixed cyclic-distance patterns), giving exact V_AC/V_CA/E[d^2]/E[D*d] formulas and an improved singleton-AC/CA route-D Bernstein certificate: at the boundary31/39/40/41/42/43/44/45/46/47 comparison point just above `H_D` (`L=1000, h=2,133,096`) the class-level boundary31 CS t_star is empty for `r=10` (`t=w-10=1,066,538 < t_star_AC_CS=64,492,651`) while the exact (D,d)-structure certificate is certified for both AC and CA with large margin. This is a certified subclass with an improved constant/threshold, not a closure of BAL and not a bounded-r-family theorem.

## 1. Sources

- [bal-pairmeter-boundary47-506.md](bal-pairmeter-boundary47-506.md) (r=9 clumped exact (D,d) structure; recommendation).
- [bal-pairmeter-boundary31-506.md](bal-pairmeter-boundary31-506.md) (singleton AC route-D; Lemma AC-SV / CS bound).
- [bal-pairmeter-boundary32-506.md](bal-pairmeter-boundary32-506.md) (whole BAL P=AC class / alphabet exhaustion; CA route-D).
- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) (Lemma CMB / combined budget).
- [bal-meter-506.md](bal-meter-506.md) (Lemma PM, BAL witness).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock).

## 2. Setup

Use Lemma PM/CMB notation [imported]. Fix `P=AC`, `p=2`, `rho = 3307/3136`, `R = 59/56`, `c_B = 1/52500`, `ln8192 := ln(8192)`, `L >= 3`, `m = p*floor((L-1)/p) >= 2`. For `S` a BAL P=AC circular word of length `h=2w>=4`, `1<=t<=w-1`, Lemma BAL-PAC-EXH gives `f_AA=f_CC=t`, `f_AC=f_CA=w-t`, `n_AC=n_CA=1`, `delta_AC = p*f_AC - n_AC*h = -2t != 0` [imported, boundary31/32].

For an A/C-only window, write `x_i := 1_{S_i=='A'}`, `D(s) := cnt_{AA+CC}(s,m)/m - f_{AA+CC}/h`, `d(s) := cnt_AC(s,m)-cnt_CA(s,m) = x_s-x_{s+m} in {-1,0,1}` (telescoping identity, Lemma AC-TELE, boundary31/32, [imported]; the r=10 clumped subclass has ten AC/CA transitions but the window difference is still in `{-1,0,1}`). The exact singleton-AC decomposition is

`V_AC = V_{AA+CC}/4 - E_s[D(s)*d(s)]/(2m) + E_s[d(s)^2]/(4m^2)`.

Boundary31/32 uses generic control (`V_{AA+CC} <= t/(h*m)` plus Cauchy-Schwarz/`|d|` control) to obtain the class-level t_star threshold. Boundary39/40/41/42/43/44/45/46/47 use the exact (D,d) structure on `r=1..9`. Here we compute the exact structure on `r=10`.

## 3. r=10 clumped subclass and exact (D,d) joint structure

**Definition (r=10 clumped BAL P=AC subclass).** For `w>=11`, let `S_{w,10} := A^{w-9} C^{w-9} (AC)^9` (length `h=2w`, `t=w-10`, `r=w-t=10`). This is the `r=10` member of the clumped family `A^{t+1}C^{t+1}(AC)^{w-t-1}`.

**Lemma R10-JOINT (exact (D,d) structure on S_{w,10}).** [proved] For `S_{w,10}`, `h=2w`, `t=w-10`, `w>=11`, and any window length `1<=m<h`:

1. *Ten boundary indicators and cyclic distances.* The ten AC transition positions are `a0=w-10`, `a1=2w-18`, `a2=2w-16`, `a3=2w-14`, `a4=2w-12`, `a5=2w-10`, `a6=2w-8`, `a7=2w-6`, `a8=2w-4`, `a9=2w-2` (pairwise cyclic-distance multiset `{2,2,2,2,2,2,2,2,4,4,4,4,4,4,4,6,6,6,6,6,6,min(8,h-8),min(8,h-8),min(8,h-8),min(8,h-8),min(8,h-8),min(10,h-10),min(10,h-10),min(10,h-10),min(10,h-10),min(12,h-12),min(12,h-12),min(12,h-12),min(14,h-14),min(14,h-14),min(16,h-16),w-8,w-8,w-6,w-6,w-4,w-4,w-2,w-2,w}`). The ten CA transition positions are `b0=2w-19`, `b1=2w-17`, `b2=2w-15`, `b3=2w-13`, `b4=2w-11`, `b5=2w-9`, `b6=2w-7`, `b7=2w-5`, `b8=2w-3`, `b9=2w-1` (pairwise cyclic-distance multiset `{2,2,2,2,2,2,2,2,2,4,4,4,4,4,4,4,4,6,6,6,6,6,6,6,min(8,h-8),min(8,h-8),min(8,h-8),min(8,h-8),min(8,h-8),min(8,h-8),min(10,h-10),min(10,h-10),min(10,h-10),min(10,h-10),min(10,h-10),min(12,h-12),min(12,h-12),min(12,h-12),min(12,h-12),min(14,h-14),min(14,h-14),min(14,h-14),min(16,h-16),min(16,h-16),min(18,h-18)}`). The one-hundred cross distances are `{1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,5,5,5,5,5,5,5,5,5,5,5,5,5,5,7,7,7,7,7,7,7,7,7,7,7,7,min(9,h-9),min(9,h-9),min(9,h-9),min(9,h-9),min(9,h-9),min(9,h-9),min(9,h-9),min(9,h-9),min(9,h-9),min(9,h-9),min(11,h-11),min(11,h-11),min(11,h-11),min(11,h-11),min(11,h-11),min(11,h-11),min(11,h-11),min(11,h-11),min(13,h-13),min(13,h-13),min(13,h-13),min(13,h-13),min(13,h-13),min(13,h-13),min(15,h-15),min(15,h-15),min(15,h-15),min(15,h-15),min(17,h-17),min(17,h-17),w-9,w-9,w-7,w-7,w-5,w-5,w-3,w-3,w-1,w-1}`. For any two fixed positions at cyclic distance `delta`, the overlap count is `f(h,m,delta) := max(0,m-delta0) + max(0,m-(h-delta0))`, where `delta0=min(delta,h-delta)`.

2. *Exact variances and joint moments.* Let `d8 := min(8,h-8)`, `d10 := min(10,h-10)`, `d12 := min(12,h-12)`, `d14 := min(14,h-14)`, `d16 := min(16,h-16)`, `d18 := min(18,h-18)`, `d9 := min(9,h-9)`, `d11 := min(11,h-11)`, `d13 := min(13,h-13)`, `d15 := min(15,h-15)`, `d17 := min(17,h-17)`.
   - `V_AC = V10_AC(h,m,w) := 10/(h*m) + 2*(8*f(h,m,2) + 7*f(h,m,4) + 6*f(h,m,6) + 5*f(h,m,d8) + 4*f(h,m,d10) + 3*f(h,m,d12) + 2*f(h,m,d14) + 1*f(h,m,d16) + 2*f(h,m,w-8) + 2*f(h,m,w-6) + 2*f(h,m,w-4) + 2*f(h,m,w-2) + 1*f(h,m,w))/(h*m^2) - 100/h^2`.
   - `V_CA = V10_CA(h,m) := 10/(h*m) + 2*(9*f(h,m,2) + 8*f(h,m,4) + 7*f(h,m,6) + 6*f(h,m,d8) + 5*f(h,m,d10) + 4*f(h,m,d12) + 3*f(h,m,d14) + 2*f(h,m,d16) + 1*f(h,m,d18))/(h*m^2) - 100/h^2`.
   - `E_s[I_ac^2] = 10*m/h + 2*(8*f(h,m,2) + 7*f(h,m,4) + 6*f(h,m,6) + 5*f(h,m,d8) + 4*f(h,m,d10) + 3*f(h,m,d12) + 2*f(h,m,d14) + 1*f(h,m,d16) + 2*f(h,m,w-8) + 2*f(h,m,w-6) + 2*f(h,m,w-4) + 2*f(h,m,w-2) + 1*f(h,m,w))/h`.
   - `E_s[I_ca^2] = 10*m/h + 2*(9*f(h,m,2) + 8*f(h,m,4) + 7*f(h,m,6) + 6*f(h,m,d8) + 5*f(h,m,d10) + 4*f(h,m,d12) + 3*f(h,m,d14) + 2*f(h,m,d16) + 1*f(h,m,d18))/h`.
   - `E_s[I_ac*I_ca] = (18*f(h,m,1) + 16*f(h,m,3) + 14*f(h,m,5) + 12*f(h,m,7) + 10*f(h,m,d9) + 8*f(h,m,d11) + 6*f(h,m,d13) + 4*f(h,m,d15) + 2*f(h,m,d17) + 2*f(h,m,w-9) + 2*f(h,m,w-7) + 2*f(h,m,w-5) + 2*f(h,m,w-3) + 2*f(h,m,w-1))/h`.
   - `E_s[d(s)^2] = E[I_ac^2] - 2*E[I_ac*I_ca] + E[I_ca^2]`.
   - `E_s[D(s)*d(s)] = -(E[I_ac^2]-E[I_ca^2])/m = 2*(f(h,m,2) + f(h,m,4) + f(h,m,6) + f(h,m,d8) + f(h,m,d10) + f(h,m,d12) + f(h,m,d14) + f(h,m,d16) + f(h,m,d18) - 2*f(h,m,w-8) - 2*f(h,m,w-6) - 2*f(h,m,w-4) - 2*f(h,m,w-2) - 1*f(h,m,w))/(h*m)`.
   - `V_{AA+CC} = V_AC + V_CA + 2*(E[I_ac*I_ca]/m^2 - 100/h^2) = 4*(V_AC + E[D*d]/(2m) - E[d^2]/(4m^2))`.

3. *Exact decomposition (no Cauchy-Schwarz loss).* `V_AC = V_{AA+CC}/4 - E[D*d]/(2m) + E[d^2]/(4m^2)` holds exactly (identity), and the symmetric CA decomposition holds with `d_C=-d`.

4. *Slack over boundary31 CS bound (explicit).* The boundary31/32 Cauchy-Schwarz bound `V_AC <= B_CS := (sqrt(V_{AA+CC})/2 + 1/(2m))^2` (using the telescoping bound `|d|<=1`, which holds for all A/C-only words regardless of r) holds on `S_{w,10}` but is slack. At `L=1000, m=998, h=2,133,096` (`w=1,066,548`, `t=1,066,538`) one has `V_AC = 3.8270908888532059e-08`, `V_{AA+CC} = 1.6888540534835980e-07`, `B_CS = 4.9911448722422015e-07`, so `B_CS / V_AC = 13.041615726398...` (CS is 13.04x looser on this r=10 point; for CA the same B_CS is 10.701073253612... times looser than `V_CA = 4.6641535423162542e-08`).

*Proof.* (1) is immediate from the word `A^{w-9}C^{w-9}(AC)^9`: AC occurs at the A-run/C-run boundary `w-10` and at the nine internal AC blocks `2w-18, 2w-16, 2w-14, 2w-12, 2w-10, 2w-8, 2w-6, 2w-4, 2w-2`; CA occurs at `2w-19, 2w-17, 2w-15, 2w-13, 2w-11, 2w-9, 2w-7, 2w-5, 2w-3, 2w-1`. The cyclic distances follow by direct modular subtraction (verified in the verifier for sampled `w`, including small-w wrap cases). The overlap formula is the standard circular two-indicator intersection count. (2) For r 0/1 indicators with pairwise distances `delta_{pq}`, `E[(sum I_p)^2]=r*m/h + 2*sum_{p<q} f(h,m,delta_{pq})/h`, hence `Var(sum I_p/m)=r/(h*m)+2*sum_{p<q} f(h,m,delta_{pq})/(h*m^2)-r^2/h^2`; substituting the AC/CA distance multisets gives the displayed V_AC, V_CA. The cross moment is the sum over the one-hundred ACxCA pairs. Since `I_{AA+CC}=m-I_ac-I_ca` and `f_{AA+CC}=h-2r=h-20`, `D=r/h-(I_ac+I_ca)/m` and `E[D*d]=-(E[I_ac^2]-E[I_ca^2])/m`; substituting the AC/CA self-overlap sums gives the displayed formula. The two V_{AA+CC} formulas are the direct variance expansion and the AC decomposition identity. (3) is algebraic (verified by finite identity in the verifier). (4) is the boundary31 CS bound evaluated at the displayed point (verifier block C). QED.

## 4. Improved singleton-AC/CA route-D Bernstein certificate on the r=10 subclass

For `S_{w,10}` (`t=w-10=h/2-10`), the singleton-AC (or CA) precision target is `eps = |delta_AC|/(3*h^2) = 2*t/(3*h^2)`. Using the exact V_AC (or V_CA) from Lemma R10-JOINT, the Lemma-CMB route-D Bernstein sufficient condition is

`N_needed_exact(h,L;pair) <= c_B*h^4/L`,

where

`N_needed_exact(h,L;pair) := ln8192 * (2*(3*rho^2/m + V10_pair^{(pair)}) / eps^2 + 2*(R^2+1)/(3*eps))`, `V10_pair^{(AC)}=V10_AC(h,m,w)`, `V10_pair^{(CA)}=V10_CA(h,m)`, `eps=2*(h/2-10)/(3*h^2)`.

**Proposition R10-ACCA-EXACT (exact (D,d)-structure certificate on S_{w,10}).** [proved algebra + finite arithmetic]

1. *Certified subclass (improved constant/threshold over boundary31 class-level CS on this subclass).* For fixed `L>=3, p=2, m=p*floor((L-1)/p)`, the r=10 clumped word `S_{w,10}=A^{w-9}C^{w-9}(AC)^9` (`h=2w>=22`, `t=w-10`) is certified by the singleton-AC/CA Lemma-CMB route-D Bernstein certificate using exact V_AC or exact V_CA iff the corresponding `N_needed_exact(h,L;pair) <= c_B*h^4/L`.

2. *Concrete comparison at the boundary31-empty class-level point.* At `L=1000, p=2, m=998, h=2,133,096` (`w=1,066,548`, `t=1,066,538`, just above `H_D`): the boundary31/32 class-level CS t_star is `t_star_AC_CS = 64,492,651 > 1,066,538`, so the class-level CS certificate is empty for `S_{w,10}` at this point. The exact (D,d)-structure certificate is certified for AC with ratio `N_needed_exact/budget = 6.2562516509192174e-06` and for CA with ratio `N_needed_exact/budget = 6.2562673164793869e-06`.

3. *Small-h exact boundary for the r=10 subclass (L=1000, m=998, h>m).* For `L=1000,p=2,m=998`, over even `h` with `h>m` (so the fixed-L window length is meaningful), the exact r=10 singleton-AC certificate is fail-closed at `h=5398` and certified at `h=5400`; the exact r=10 singleton-CA certificate is fail-closed at `h=5400` and certified at `h=5402` (CA is slightly tighter at this fixed h). Both are certified at all sampled larger even `h` (6000, 10000, 50000, 100000, 10^6, 10^7). (Finite arithmetic; no asymptotic claim beyond the sampled/explicit values stated.)

4. *Meaning of the improvement.* The improvement is in spatial-variance control: boundary31/32's class-level threshold uses the generic `V_{AA+CC} <= t/(h*m)` bound together with Cauchy-Schwarz/`|d|` control, which is far looser than the actual r=10 structure. On the actual r=10 word the CS variance bound is also 13.04x looser than exact V_AC (10.70x for CA) because it does not use the actual one-hundred-indicator joint structure. The channel constants, run word, pair, budget, and route-D form are unchanged.

*Proof.* (1) is Bernstein/CMB with the exact V_AC/V_CA from Lemma R10-JOINT. (2),(3) are finite arithmetic (verifier block C). (4) is the coefficient/ratio comparison (verifier blocks B/C). QED.

## 5. What this does not show

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No whole-BAL-class replacement of the boundary31/32 CS bound; the exact formulas here use the r=10 clumped joint structure (`f_AC=f_CA=10`) and do not extend to general r without a new argument.
- No claim that r=10 is worst-case for singleton AC/CA; it is an explicit certified subclass where the exact joint structure is better than the class-level CS threshold.
- No bounded-r-family theorem (this is only the `r=10` case).
- No claim that every below-class-level-threshold BAL P=AC word is certified by some other exact joint-structure argument.
- No direct `h`-recovery without the PM(6) winding-count/`C,p` contract.
- No claim for `L=2` (degenerate `m=0` outside route-D meter domain) or for larger alphabets / different run words.
- No Lean proof.

## 6. Verifier

[verify_506_bal_pairmeter_boundary48.py](verify_506_bal_pairmeter_boundary48.py) (stdlib, `python3 -I`). It checks: [A] constants and finite singleton V2 evaluations for AC/CA; [B] r=10 subclass identity (`A^{w-9}C^{w-9}(AC)^9`, counts, AC/CA positions and distances, cross distances), exact V_AC/V_CA/V_{AA+CC}/E[d^2]/E[D*d] closed forms, direct-vs-decomposition V_{AA+CC} agreement, and CS-bound validity on sampled r=10 instances; [C] class-level CS t_star empty-vs-exact-certified comparison at `h=2,133,096` for both AC and CA (`t_star_CS=64,492,651 > t=1,066,538` but exact ratios ~6.25625e-6 / ~6.25627e-6), CS slack ratios (13.04x AC, 10.70x CA), small-h threshold AC 5398 fail / 5400 pass and CA 5400 fail / 5402 pass (over `h>m`), sampled larger-h certification, and h=10^7 comparison; [D] exact AC decomposition identity on sampled BAL P=AC words and r=10 joint-structure formula agreement; [L] local links and the no-closure marker. `--mutate` makes one block fail and exits 1.

## 7. Ledger

- Question: give one concrete remaining BAL pair-meter gap/boundary not yet certified on optimal-noisy (boundary47 recommended extending exact (D,d) joint structure to fixed `r>=10` clumped BAL P=AC subclass); provide an exact certified subclass or fail-closed obstruction with explicit witness/constants (#506 M2).
- Result: certified subclass with improved constant/threshold. On the r=10 clumped BAL P=AC subclass `S_{w,10}=A^{w-9}C^{w-9}(AC)^9` (`h=2w, t=w-10, r=10`), the (D,d) joint structure is exact: AC positions have distances `{2,2,2,2,2,2,2,2,4,4,4,4,4,4,4,6,6,6,6,6,6,min(8,h-8),min(8,h-8),min(8,h-8),min(8,h-8),min(8,h-8),min(10,h-10),min(10,h-10),min(10,h-10),min(10,h-10),min(12,h-12),min(12,h-12),min(12,h-12),min(14,h-14),min(14,h-14),min(16,h-16),w-8,w-8,w-6,w-6,w-4,w-4,w-2,w-2,w}`, CA positions have distances `{2,2,2,2,2,2,2,2,2,4,4,4,4,4,4,4,4,6,6,6,6,6,6,6,min(8,h-8),min(8,h-8),min(8,h-8),min(8,h-8),min(8,h-8),min(8,h-8),min(10,h-10),min(10,h-10),min(10,h-10),min(10,h-10),min(10,h-10),min(12,h-12),min(12,h-12),min(12,h-12),min(12,h-12),min(14,h-14),min(14,h-14),min(14,h-14),min(16,h-16),min(16,h-16),min(18,h-18)}`, cross distances are `{1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,5,5,5,5,5,5,5,5,5,5,5,5,5,5,7,7,7,7,7,7,7,7,7,7,7,7,min(9,h-9),min(9,h-9),min(9,h-9),min(9,h-9),min(9,h-9),min(9,h-9),min(9,h-9),min(9,h-9),min(9,h-9),min(9,h-9),min(11,h-11),min(11,h-11),min(11,h-11),min(11,h-11),min(11,h-11),min(11,h-11),min(11,h-11),min(11,h-11),min(13,h-13),min(13,h-13),min(13,h-13),min(13,h-13),min(13,h-13),min(13,h-13),min(15,h-15),min(15,h-15),min(15,h-15),min(15,h-15),min(17,h-17),min(17,h-17),w-9,w-9,w-7,w-7,w-5,w-5,w-3,w-3,w-1,w-1}`. Closed forms: `V_AC=10/(h*m)+2*(8*f(h,m,2)+7*f(h,m,4)+6*f(h,m,6)+5*f(h,m,d8)+4*f(h,m,d10)+3*f(h,m,d12)+2*f(h,m,d14)+1*f(h,m,d16)+2*f(h,m,w-8)+2*f(h,m,w-6)+2*f(h,m,w-4)+2*f(h,m,w-2)+1*f(h,m,w))/(h*m^2)-100/h^2`, `V_CA=10/(h*m)+2*(9*f(h,m,2)+8*f(h,m,4)+7*f(h,m,6)+6*f(h,m,d8)+5*f(h,m,d10)+4*f(h,m,d12)+3*f(h,m,d14)+2*f(h,m,d16)+1*f(h,m,d18))/(h*m^2)-100/h^2`, `E[I_ac*I_ca]=(18*f(h,m,1)+16*f(h,m,3)+14*f(h,m,5)+12*f(h,m,7)+10*f(h,m,d9)+8*f(h,m,d11)+6*f(h,m,d13)+4*f(h,m,d15)+2*f(h,m,d17)+2*f(h,m,w-9)+2*f(h,m,w-7)+2*f(h,m,w-5)+2*f(h,m,w-3)+2*f(h,m,w-1))/h`, `E[D*d]=2*(f(h,m,2)+f(h,m,4)+f(h,m,6)+f(h,m,d8)+f(h,m,d10)+f(h,m,d12)+f(h,m,d14)+f(h,m,d16)+f(h,m,d18)-2*f(h,m,w-8)-2*f(h,m,w-6)-2*f(h,m,w-4)-2*f(h,m,w-2)-1*f(h,m,w))/(h*m)`, and `V_AC=V_{AA+CC}/4-E[D*d]/(2m)+E[d^2]/(4m^2)` holds exactly. At `L=1000,m=998,h=2,133,096` the class-level boundary31 CS t_star is empty (`64,492,651 > t=1,066,538`) but the exact-structure singleton-AC/CA route-D Bernstein certificate is certified (AC ratio 6.2562516509192174e-06, CA ratio 6.2562673164793869e-06); the CS variance bound is 13.04x looser than exact V_AC on this point (10.70x for CA). For `L=1000,m=998` (over `h>m`) the exact r=10 AC certificate has small-h boundary 5398 fail / 5400 pass and the CA certificate has 5400 fail / 5402 pass (and sampled larger h certified).
- Epistemic class: proved algebraic identity/decomposition and finite numerical instantiation/boundary.
- Assumptions: scope lock of #506 M2; imported Lemma PM/CMB, boundary31/32 AC spatial identities and BAL-PAC-EXH.
- Evidence: this note, `python3 -I docs/research/verify_506_bal_pairmeter_boundary48.py`.
- Failed approaches: not a failed approach; this extends boundary39/40/41/42/43/44/45/46/47's exact-joint-structure route to r=10. The class-level CS threshold remains the fail-closed class-level route on this point.
- Recommended next packet: extend the exact (D,d) joint-structure computation to fixed `r>=11` (or a bounded-r family with an explicit r-uniform formula/argument) for the clumped BAL P=AC subclass, giving either explicit closed/controlled formulas and an improved certified threshold over boundary31, or an explicit obstruction showing the class-level CS threshold cannot be uniformly improved by this route at that r; alternatively move to a non-pair-indicator statistic on a below-floor BAL instance with an explicit budget comparison.
