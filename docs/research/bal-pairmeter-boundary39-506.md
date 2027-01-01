# BAL pair-meter boundary 39: maximal-clump exact (D,d) joint-structure singleton-AC route-D certificate on BAL P=AC (improved over boundary31 CS bound) (#506 M2, epsilon=1/20)

**Status.** Exact small checked step (certified subclass with explicit improved constant/threshold for one named route: singleton AC route-D on the maximal-clump BAL P=AC subclass, using the exact (D,d) joint structure rather than the boundary31/32 Cauchy-Schwarz+|d| bound). No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of common length L, the estimator receives neither h nor B, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. Only the M2 BAL pair-meter budget question below is in scope.

"BAL" here means the balanced-letter dominant-run single-letter-obstructed family in the XREP-RM sense ([bal-meter-506.md](bal-meter-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)): `P=AC`, `p=2`, `delta_A=delta_C=0`.

## 0. Question

[bal-pairmeter-boundary38-506.md](bal-pairmeter-boundary38-506.md) gives a fail-closed obstruction for the V_{AA+CC}-only tightening route on singleton AC/CA (dropping the `1/(2m)` crossing term is false on the maximal-clump witness `A^36 C^36`) and recommends: "a genuinely different tighter-control route that uses actual `(D,d)` joint structure on an explicit BAL P=AC subclass (not just `|d|<=1` and V_{AA+CC} alone), with either an explicit improved certified constant/threshold or an explicit obstruction showing the joint-structure route also cannot beat a stated bound; ..."

This note takes the first option on an explicit subclass. On the maximal-clump BAL P=AC subclass the (D,d) joint structure is fully explicit, giving an exact V_AC formula and an improved singleton-AC route-D Bernstein certificate: at the boundary31 empty point just above `H_D` (`L=1000, h=2,133,096`) the boundary31 Cauchy-Schwarz certificate is empty while this exact (D,d)-structure certificate is certified for the maximal-clump word with large margin. This is a certified subclass with an improved constant/threshold, not a closure of BAL.

## 1. Sources

- [bal-pairmeter-boundary38-506.md](bal-pairmeter-boundary38-506.md) (V_{AA+CC}-only obstruction; recommendation).
- [bal-pairmeter-boundary31-506.md](bal-pairmeter-boundary31-506.md) (singleton AC route-D; Lemma AC-SV / CS bound).
- [bal-pairmeter-boundary32-506.md](bal-pairmeter-boundary32-506.md) (whole BAL P=AC class / alphabet exhaustion).
- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) (Lemma CMB / combined budget).
- [bal-meter-506.md](bal-meter-506.md) (Lemma PM, BAL witness).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock).

## 2. Setup

Use Lemma PM/CMB notation [imported]. Fix `P=AC`, `p=2`, `rho = 3307/3136`, `R = 59/56`, `c_B = 1/52500`, `ln8192 := ln(8192)`, `L >= 3`, `m = p*floor((L-1)/p) >= 2`. For `S` a BAL P=AC circular word of length `h=2w>=4`, `1<=t<=w-1`, Lemma BAL-PAC-EXH gives `f_AA=f_CC=t`, `f_AC=f_CA=w-t`, `n_AC=n_CA=1`, `delta_AC = p*f_AC - n_AC*h = -2t != 0` [imported, boundary31/32].

For an A/C-only window, write `x_i := 1_{S_i=='A'}`, `D(s) := cnt_{AA+CC}(s,m)/m - f_{AA+CC}/h`, `d(s) := cnt_AC(s,m)-cnt_CA(s,m) = x_s-x_{s+m} in {-1,0,1}` (Lemma AC-TELE, boundary31/32, [imported]). The exact singleton-AC decomposition is

`V_AC = V_{AA+CC}/4 - E_s[D(s)*d(s)]/(2m) + E_s[d(s)^2]/(4m^2)`.

Boundary31 uses `|d|<=1` and Cauchy-Schwarz to obtain `V_AC <= (sqrt(V_{AA+CC})/2 + 1/(2m))^2`. Boundary38 shows the V_{AA+CC}-only drop of the crossing term is fail-closed. Here we instead evaluate the actual (D,d) joint structure on an explicit subclass.

## 3. Maximal-clump subclass and exact (D,d) joint structure

**Definition (maximal-clump BAL P=AC subclass).** For `w>=2`, let `S_w := A^w C^w` (length `h=2w`, `t=w-1`). This is BAL P=AC with `f_AA=f_CC=w-1`, `f_AC=f_CA=1`, and up to rotation it is the unique BAL P=AC clumped representative with `f_AC=f_CA=1` (equivalently `t=w-1`) in the family `A^{t+1}C^{t+1}(AC)^{w-t-1}`.

**Lemma MAXCLUMP-JOINT (exact (D,d) structure on S_w).** [proved] For `S_w=A^w C^w`, `h=2w`, and any window length `1<=m<h`:

1. *Single-boundary indicators.* `cnt_AC(s,m)=I_AC(s,m) in {0,1}` is the indicator that the unique AC transition (position `w-1`) lies in the window starting at `s`; `cnt_CA(s,m)=I_CA(s,m)` is the analogous indicator for the unique CA transition (position `h-1`). Hence `E[I_AC]=E[I_CA]=m/h`, `E[I_AC*I_CA]=max(0,2m-h)/h`.

2. *Exact variances and joint moments.*
   - `V_AC = V_CA = (h-m)/(h^2*m)`.
   - `V_{AA+CC} = 1/(w*m) + 2*max(0,m-w)/(w*m^2) - 1/w^2`.
   - `E_s[d(s)^2] = 2m/h - 2*max(0,2m-h)/h`.
   - `E_s[D(s)*d(s)] = 0`.

3. *Exact decomposition (no Cauchy-Schwarz loss).* 
   `V_AC = V_{AA+CC}/4 + E_s[d(s)^2]/(4m^2) = (h-m)/(h^2*m)`.
   The cross term vanishes; the only nonzero crossing contribution is the explicit boundary-crossing variance term `E[d^2]/(4m^2) >= 0`.

4. *Slack over boundary31 CS bound (explicit).* The boundary31/32 Cauchy-Schwarz bound is
   `V_AC <= B_CS := (sqrt(V_{AA+CC})/2 + 1/(2m))^2`.
   It holds on `S_w` but is slack whenever the two boundaries are not in the degenerate boundary38 witness configuration in the same way? (More generally it is slack except the equality case of CS.) In particular at `L=1000, m=998, h=2,133,096` (`w=1,066,548`) one has
   `V_AC = (h-m)/(h^2*m) = 4.695218620548688e-10`,
   `B_CS = 2.6658668088269566e-07`,
   so `B_CS / V_AC = 567.7833183655719...` (CS is 567x looser on this maximal-clump point).

*Proof.* (1) is immediate because A^w C^w has exactly one AC pair and one CA pair. (2) For a 0/1 indicator with mean `m/h`, `Var(I_AC/m)=(m/h)(1-m/h)/m^2=(h-m)/(h^2*m)`. For V_{AA+CC}, `b(s):=I_AC+I_CA` has `E[b]=2m/h`, `E[b^2]=2m/h+2*max(0,2m-h)/h`, hence `V_{AA+CC}=Var(b)/m^2=2/(h*m)+2*max(0,2m-h)/(h*m^2)-4/h^2`, which is the displayed formula with `h=2w`. Also `E[d^2]=E[I_AC]+E[I_CA]-2E[I_AC*I_CA]=2m/h-2*max(0,2m-h)/h`. For the cross term, `D(s)=1/w-(I_AC+I_CA)/m` and `d=I_AC-I_CA`, so `E[D*d]= (1/w)E[d] - (1/m)E[I_AC^2-I_CA^2] = 0 - (1/m)(m/h-m/h)=0`. (3) substitutes `E[D*d]=0` into the decomposition and simplifies to the closed form (algebraic identity; verifier block D). (4) is the boundary31 CS bound evaluated at the displayed point (verifier block B/C). QED.

## 4. Improved singleton-AC route-D Bernstein certificate on the maximal-clump subclass

For `S_w` (`t=w-1=h/2-1`), the singleton-AC precision target is `eps = |delta_AC|/(3*h^2) = 2*t/(3*h^2)`. Using the exact V_AC from Lemma MAXCLUMP-JOINT (instead of the boundary31 CS upper bound), the Lemma-CMB route-D Bernstein sufficient condition is

`N_needed_exact(h,L) <= c_B*h^4/L`,

where

`N_needed_exact(h,L) := ln8192 * (2*(3*rho^2/m + (h-m)/(h^2*m)) / eps^2 + 2*(R^2+1)/(3*eps))`, `eps=2*(h/2-1)/(3*h^2)`.

Equivalently this is the boundary31 inequality with the spatial-variance term `9*h^4*V_AC/(2*t^2)` replaced by its exact value `9*h^2*(h-m)/(2*m*t^2)` (and no CS crossing terms).

**Proposition MAXCLUMP-AC-EXACT (exact (D,d)-structure certificate on S_w).** [proved algebra + finite arithmetic]

1. *Certified subclass (improved constant/threshold over boundary31 CS on this subclass).* For fixed `L>=3, p=2, m=p*floor((L-1)/p)`, the maximal-clump word `S_w=A^wC^w` (`h=2w>=4`, `t=w-1`) is certified by the singleton-AC Lemma-CMB route-D Bernstein certificate using exact V_AC iff `N_needed_exact(h,L) <= c_B*h^4/L`.

2. *Concrete comparison at the boundary31-empty point.* At `L=1000, p=2, m=998, h=2,133,096` (`w=1,066,548`, `t=1,066,547`, just above `H_D`): the boundary31 CS certificate requires `t >= t_star_AC_CS = 64,492,651` but the maximal-clump word has `t=1,066,547 < 64,492,651`, so the boundary31 CS singleton-AC certificate is empty for `S_w` at this point. The exact (D,d)-structure certificate is certified with ratio `N_needed_exact/budget = 6.256075323210824e-06`.

3. *Small-h exact boundary for the maximal-clump subclass (L=1000).* For `L=1000,p=2,m=998`, the exact maximal-clump singleton-AC certificate is fail-closed at `h=5372` and certified at `h=5374`; it is certified at all sampled larger even `h` (6000, 10000, 50000, 100000, 10^6, 10^7). (Finite arithmetic; no asymptotic claim beyond the sampled/explicit values stated.)

4. *Meaning of the improvement.* The improvement is only in the spatial-variance control: boundary31 bounds V_AC by a CS expression that is 567.78x larger than exact V_AC at the point in (2), because it replaces the actual joint structure (`E[D*d]=0`, `E[d^2]` explicit) by `|d|<=1` and Cauchy-Schwarz. The channel constants, run word, pair, budget, and route-D form are unchanged.

*Proof.* (1) is Bernstein/CMB with the exact V_AC from Lemma MAXCLUMP-JOINT. (2),(3) are finite arithmetic (verifier block C). (4) is the coefficient/ratio comparison (verifier blocks B/C). QED.

## 5. What this does not show

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No whole-BAL-class replacement of the boundary31/32 CS bound; the exact formula here uses the maximal-clump joint structure (`f_AC=f_CA=1`, equivalently t=w-1) and does not extend to general t without a new argument.
- No claim that the maximal-clump word is worst-case for singleton AC; it is an explicit certified subclass where the exact joint structure is better than CS.
- No claim that every below-floor/empty-CS BAL P=AC word is certified by some other exact joint-structure argument.
- No direct `h`-recovery without the PM(6) winding-count/`C,p` contract.
- No claim for `L=2` (degenerate `m=0` outside route-D meter domain) or for larger alphabets / different run words.
- No Lean proof.

## 6. Verifier

[verify_506_bal_pairmeter_boundary39.py](verify_506_bal_pairmeter_boundary39.py) (stdlib, `python3 -I`). It checks: [A] constants and finite singleton V2 evaluations for AC/CA; [B] maximal-clump subclass identity (`A^w C^w`, counts, uniqueness of `t=w-1` in the clumped family for `f_AC=1`), exact V_AC/V_{AA+CC} closed forms, d-range, exact decomposition identity, CS bound validity, boundary38 witness fail-closed V_{AA+CC}-only point, and explicit 567.78x CS slack at `L=1000,h=2,133,096`; [C] boundary31 CS empty-vs-exact-certified comparison at `h=2,133,096` (t_star_CS=64,492,651 > 1,066,547 but exact ratio 6.256e-6), h=10^7 comparison, exact maximal-clump small-h threshold 5372 fail / 5374 pass and sampled larger-h certification, and CS coefficient identity; [D] exact AC decomposition identity on sampled BAL P=AC words and maximal-clump joint structure (`E[D*d]=0`, explicit `E[d^2]`, identity); [L] local links and the no-closure marker. `--mutate` makes one block fail and exits 1.

## 7. Ledger

- Question: give one concrete remaining BAL pair-meter gap/boundary not yet certified on optimal-noisy (boundary38 recommended actual (D,d) joint structure on an explicit BAL P=AC subclass giving an explicit improved certified constant/threshold or obstruction); provide an exact certified subclass or fail-closed obstruction with explicit witness/constants (#506 M2).
- Result: certified subclass with improved constant/threshold. On the maximal-clump BAL P=AC subclass `S_w=A^w C^w` (`h=2w,t=w-1`, unique up-to-rotation BAL P=AC clumped representative with `f_AC=f_CA=1`), the (D,d) joint structure is exact: `V_AC=V_CA=(h-m)/(h^2*m)`, `V_{AA+CC}=1/(w*m)+2*max(0,m-w)/(w*m^2)-1/w^2`, `E[d^2]=2m/h-2*max(0,2m-h)/h`, `E[D*d]=0`, and `V_AC=V_{AA+CC}/4+E[d^2]/(4m^2)` (no CS loss). The boundary31 CS bound is 567.78x looser at `L=1000,m=998,h=2,133,096`. Consequently the singleton-AC route-D Bernstein certificate using exact V_AC certifies `S_w` at `h=2,133,096` (ratio 6.256e-6) while the boundary31 CS certificate is empty there (`t_star_CS=64,492,651 > t=1,066,547`). For `L=1000` the exact maximal-clump certificate has small-h boundary 5372 fail / 5374 pass (and sampled larger h certified).
- Epistemic class: proved algebraic identity/decomposition and finite numerical instantiation/boundary.
- Assumptions: scope lock of #506 M2; imported Lemma PM/CMB, boundary31/32 AC spatial identities and BAL-PAC-EXH.
- Evidence: this note, `python3 -I docs/research/verify_506_bal_pairmeter_boundary39.py`.
- Failed approaches: V_{AA+CC}-only tightening is fail-closed by boundary38 (kept as context); this note uses the actual (D,d) joint structure instead on an explicit subclass.
- Recommended next packet: extend the exact (D,d) joint-structure computation to a larger explicit BAL P=AC subclass where `f_AC=f_CA=r>=2` is fixed (or bounded) so that V_AC is still controlled explicitly enough to give an improved certified threshold over boundary31, or give a fail-closed obstruction showing no such uniform improvement exists for that larger subclass; alternatively move to a non-pair-indicator statistic on a below-floor BAL instance with an explicit budget comparison.
