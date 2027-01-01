# BAL pair-meter boundary 38: singleton AC/CA crossing-term obstruction for the V_{AA+CC}-only tightening route on the whole BAL P=AC class (#506 M2, epsilon=1/20)

**Status.** Exact small checked step (fail-closed obstruction for one proposed tightening route: the V_{AA+CC}-only spatial control for singleton AC/CA; explicit witness/constants, with the boundary31/32 Cauchy-Schwarz+|d| bound attained). No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of common length L, the estimator receives neither h nor B, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. Only the M2 BAL pair-meter budget question below is in scope.

"BAL" here means the balanced-letter dominant-run single-letter-obstructed family in the XREP-RM sense ([bal-meter-506.md](bal-meter-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)): `P=AC`, `p=2`, `delta_A=delta_C=0`.

## 0. Question

[bal-pairmeter-boundary31-506.md](bal-pairmeter-boundary31-506.md) / [bal-pairmeter-boundary32-506.md](bal-pairmeter-boundary32-506.md) give the exact singleton AC/CA route-D Bernstein boundaries on the whole BAL P=AC class using the explicit spatial controls
`V_AC <= (sqrt(V_{AA+CC})/2 + 1/(2m))^2`, `V_CA <= (sqrt(V_{AA+CC})/2 + 1/(2m))^2`,
derived from the A/C-only telescoping identity and Cauchy-Schwarz on the boundary-crossing term `d`. [bal-pairmeter-boundary37-506.md](bal-pairmeter-boundary37-506.md) names the next genuinely different gap: "a tighter actual-window V control (beyond the Cauchy-Schwarz bound used in boundary31/32) giving an explicit constant comparison to AA route-D ... or ... give an explicit certified subclass or fail-closed obstruction with constants."

This note gives the fail-closed obstruction for the obvious V_{AA+CC}-only tightening route: dropping the `1/(2m)` crossing term and using `V_AC <= V_{AA+CC}/4` (equivalently `V_CA <= V_{AA+CC}/4`) is false on an explicit BAL P=AC witness. The full boundary31/32 Cauchy-Schwarz+|d| bound is attained on the same witness, so the crossing term is necessary for this route. This obstructs that coefficient-tightening route only; it does not rule out a different tighter control.

## 1. Sources

- [bal-pairmeter-boundary31-506.md](bal-pairmeter-boundary31-506.md) (singleton AC route-D; Lemma AC-SV, named gap).
- [bal-pairmeter-boundary32-506.md](bal-pairmeter-boundary32-506.md) (whole BAL P=AC alphabet exhaustion; singleton CA route-D; Lemma CA-SV).
- [bal-pairmeter-boundary37-506.md](bal-pairmeter-boundary37-506.md) (recommended next packet).
- [bal-pairmeter-routeD-exact-boundary-506.md](bal-pairmeter-routeD-exact-boundary-506.md) (AA route-D coefficients used for comparison).
- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) (Lemma CMB / combined budget).
- [bal-meter-506.md](bal-meter-506.md) (Lemma PM, BAL witness).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock).

## 2. Setup

Use Lemma PM/CMB notation [imported]. Fix `P=AC`, `p=2`, `rho = 3307/3136`, `R = 59/56`, `c_B = 1/52500`, `ln8192 := ln(8192)`. Let `S` be any BAL P=AC circular word of length `h=2w>=4`, `1<=t<=w-1`, with `f_AA=f_CC=t`, `f_AC=f_CA=w-t`, `n_AA=n_CC=0`, `n_AC=n_CA=1` (Lemma BAL-PAC-EXH, [imported from boundary32]).

For an A/C-only word and window length `m>=1`, write `x_i := 1_{S_i=='A'}`, `D(s) := cnt_{AA+CC}(s,m)/m - f_{AA+CC}/h`, `d(s) := cnt_AC(s,m)-cnt_CA(s,m) = x_s-x_{s+m} in {-1,0,1}`, and `d_C(s) := -d(s) = cnt_CA(s,m)-cnt_AC(s,m)` (Lemmas AC-SV / CA-SV, [imported]). The exact variance decompositions are

`V_AC = V_{AA+CC}/4 - E_s[D(s)*d(s)]/(2m) + E_s[d(s)^2]/(4m^2)`,

`V_CA = V_{AA+CC}/4 - E_s[D(s)*d_C(s)]/(2m) + E_s[d_C(s)^2]/(4m^2)`.

The boundary31/32 control applies `|d|<=1` and Cauchy-Schwarz to obtain `V_AC, V_CA <= (sqrt(V_{AA+CC})/2 + 1/(2m))^2`. The proposed V_{AA+CC}-only tightening route would instead discard the crossing term and claim `V_AC <= V_{AA+CC}/4` (and similarly for CA).

## 3. Fail-closed obstruction

**Proposition AC-CA-CROSS-OBSTR (V_{AA+CC}-only tightening is fail-closed).** [proved + finite witness]

1. *Witness (explicit).* Let `w=36`, `t=35`, `h=72`, `S = A^{36}C^{36} = A^{t+1}C^{t+1}(AC)^{w-t-1}` (BAL P=AC, clumped maximal-t case), and `m=36`. Then
   - `f_AA=f_CC=35`, `f_AC=f_CA=1`, `f_{AA+CC}=70`.
   - `cnt_{AA+CC}(s,m)=35` for every window start `s` (constant), hence `V_{AA+CC}=0`.
   - `cnt_AC(s,m) in {0,1}`, `cnt_CA(s,m) in {0,1}`, and `V_AC = V_CA = 1/(4*m^2) = 1/5184 = 0.00019290123456790122...`.
   - `d(s)=cnt_AC(s,m)-cnt_CA(s,m) in {-1,0,1}` and `E_s[d(s)^2]=1`, `E_s[D(s)*d(s)]=0`.
   - Therefore the V_{AA+CC}-only bound is false: `V_AC = 1/(4m^2) > 0 = V_{AA+CC}/4` and `V_CA = 1/(4m^2) > 0 = V_{AA+CC}/4`.

2. *The full boundary31/32 bound is attained on the same witness.* [proved] For this witness,
   `V_AC = (sqrt(V_{AA+CC})/2 + 1/(2m))^2 = (0 + 1/72)^2 = 1/5184`,
   and likewise for `V_CA`. Thus the `1/(2m)` crossing term in the Cauchy-Schwarz+|d| control is necessary on this BAL P=AC instance; it is not removable by the V_{AA+CC}-only route.

3. *Coefficient consequence (obstruction to the comparison route).* [proved algebra + finite arithmetic] The boundary31/32 singleton-AC/CA Bernstein coefficients are
   `A_{AC}=A_{CA}=27*rho^2*h^4/(2*m) + 9*h^4/(8*m^2)`, `B_{AC}=B_{CA}=(R^2+1)*h^2 + 9*h^4/(2*m*sqrt(h*m))`,
   whereas the AA route-D coefficients are `A_D^{AA}=27*rho^2*h^4/(2*m)`, `B_D^{AA}=(R^2+1)*h^2` [imported]. The extra terms are exactly the crossing-term contributions (`+9*h^4/(8*m^2)` from `E[d^2]/(4m^2)`, `+9*h^4/(2*m*sqrt(h*m))` from the Cauchy-Schwarz cross term in the variance/range combination). Dropping them would require the V_{AA+CC}-only bound, which is fail-closed by (1). Numerically at `L=1000,p=2,m=998,h=10^7` this matters: the actual AC/CA boundary is `t_star_AC=t_star_CA=3022`, while the unjustified V_{AA+CC}-only coefficient drop would give `3008` (the AA coefficient value). The obstruction is therefore not vacuous.

*Proof.* (1) is direct finite evaluation of the displayed word/windows (verifier block B). (2) is the same evaluation. (3) is coefficient comparison: the V_{AA+CC}-only route would set the `E[d^2]` and cross-term pieces to zero in the boundary31/32 derivation, giving exactly `A_D^{AA},B_D^{AA}`; the witness in (1) falsifies that route's premise. The numeric thresholds are the boundary31/32/routeD-exact-boundary values (verifier block C). QED.

## 4. What this does not show

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No claim that no tighter control than boundary31/32 exists. A tighter control may still be possible by using the actual joint distribution of `(D(s),d(s))`, the exact `E[d^2]`/cross-term structure on a restricted family, or a different statistic.
- No claim that the boundary31/32 bound is globally tight for the route-D certificate on all BAL P=AC words.
- No claim that AC/CA is worse than AA as a true statistic; only that this specific V_{AA+CC}-only tightening route is fail-closed.
- No direct `h`-recovery without the PM(6) winding-count/`C,p` contract.
- No claim for `L=2` (degenerate `m=0` outside route-D meter domain) or for larger alphabets / different run words.
- No Lean proof.

## 5. Verifier

[verify_506_bal_pairmeter_boundary38.py](verify_506_bal_pairmeter_boundary38.py) (stdlib, `python3 -I`). It checks: [A] constants and finite singleton V2 evaluations for AC/CA/AA/CC; [B] the explicit witness (`A^36 C^36`, `w=36,t=35,h=72,m=36`) including BAL-PAC counts, constant `cnt_{AA+CC}`, AC/CA telescoping, `V_{AA+CC}=0`, `V_AC=V_CA=1/(4m^2)`, attainment of the Cauchy-Schwarz+|d| bound, and falsity of the V_{AA+CC}-only bound, plus a small scan confirming the full CS bound; [C] coefficient-consequence comparison (actual AC/CA vs unjustified V_{AA+CC}-only/AA-coefficient drop; threshold `3022` vs `3008` at `L=1000,h=10^7`) and the exact `1/(4m^2)` variance gap on the witness; [D] exact AC/CA variance-decomposition identity on sampled BAL P=AC words and witness component values (`E[D*d]=0`, `E[d^2]=1`); [L] local links and the no-closure marker. `--mutate` makes one block fail and exits 1.

## 6. Ledger

- Question: give one concrete remaining BAL pair-meter gap/boundary not yet certified on optimal-noisy (boundary37 recommended a tighter singleton AC/CA V control with explicit constant comparison to AA route-D, or an explicit obstruction); provide an exact certified subclass or fail-closed obstruction with explicit witness/constants (#506 M2).
- Result: fail-closed obstruction for the V_{AA+CC}-only tightening route. On the whole BAL P=AC class, singleton AC/CA satisfy the exact decompositions `V_AC = V_{AA+CC}/4 - E[D*d]/(2m) + E[d^2]/(4m^2)` and the symmetric CA form. The proposed tightening `V_AC <= V_{AA+CC}/4` (drop crossing term) is false on the explicit BAL P=AC witness `S=A^36C^36` (`w=36,t=35,h=72,m=36`): `V_{AA+CC}=0` but `V_AC=V_CA=1/(4m^2)`, with `E[D*d]=0`, `E[d^2]=1`, and the boundary31/32 Cauchy-Schwarz+|d| bound attained exactly. Consequently the crossing-term coefficients in `A_{AC/CA},B_{AC/CA}` are not removable by this route; at `L=1000,p=2,m=998,h=10^7` the justified AC/CA threshold is `3022` while the unjustified V_{AA+CC}-only drop would give `3008` (AA-coefficient value).
- Epistemic class: proved algebraic identity/decomposition and finite numerical instantiation/witness.
- Assumptions: scope lock of #506 M2; imported Lemma PM/CMB, boundary31/32 AC/CA spatial identities, boundary32 BAL-PAC-EXH.
- Evidence: this note, `python3 -I docs/research/verify_506_bal_pairmeter_boundary38.py`.
- Failed approaches: V_{AA+CC}-only tightening route (drop `1/(2m)` crossing term) is fail-closed by explicit witness.
- Recommended next packet: a genuinely different tighter-control route that uses actual `(D,d)` joint structure on an explicit BAL P=AC subclass (not just `|d|<=1` and V_{AA+CC} alone), with either an explicit improved certified constant/threshold or an explicit obstruction showing the joint-structure route also cannot beat a stated bound; or move to a non-pair-indicator statistic on a below-floor BAL instance with an explicit budget comparison.
