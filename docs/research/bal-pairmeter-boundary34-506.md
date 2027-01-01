# BAL pair-meter boundary 34: 3-pair {AA,CC,AC} route-D exact Bernstein boundary on the whole BAL P=AC class (#506 M2, epsilon=1/20)

**Status.** Exact small checked step (sharp obstruction/certification boundary for one explicit certificate form: delta-nonzero 3-pair route-D channel, with explicit spatial-variance control inherited from the CA complement). No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of common length L, the estimator receives neither h nor B, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. Only the M2 BAL pair-meter budget question below is in scope.

"BAL" here means the balanced-letter dominant-run single-letter-obstructed family in the XREP-RM sense ([bal-meter-506.md](bal-meter-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)): `P=AC`, `p=2`, `delta_A=delta_C=0`.

## 0. Question

[bal-pairmeter-boundary33-506.md](bal-pairmeter-boundary33-506.md) gives the complete 2-pair delta/route-admissibility classification on the whole BAL P=AC class: the two non-mixed 2-pairs are certified (AA+CC route-A/route-D, AC+CA route-D), the four mixed homo+common 2-pairs are delta-obstructed (`delta=0`, mean equal to pure-periodic), and the four 3-pair channels are delta-nonzero route-D candidates (`delta=+/-2t`, `n_Q=1`) but not certified. Boundary33 names the next packet: "an exact Lemma-CMB route-D Bernstein boundary for one delta-nonzero 3-pair channel on the whole BAL P=AC class (e.g. {AA,CC,AC}, delta=2t, n_Q=1) with explicit V_Q spatial control and constants". This note closes that named gap for `Q3 := {AA,CC,AC}` by giving an explicit spatial-variance control (via the A/C complement identity `Q3` = complement of `CA`) and the resulting exact Lemma-CMB route-D Bernstein boundary. This is a conservative certified subclass / obstruction boundary for this certificate form, not a closure of BAL.

## 1. Sources

- [bal-pairmeter-boundary33-506.md](bal-pairmeter-boundary33-506.md) (2-pair classification; 3-pair delta table; named next packet).
- [bal-pairmeter-boundary32-506.md](bal-pairmeter-boundary32-506.md) (whole BAL P=AC class / alphabet exhaustion; CA spatial control on A/C-only words).
- [bal-pairmeter-boundary31-506.md](bal-pairmeter-boundary31-506.md) (singleton AC route-D; same spatial-control shape).
- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) (Lemma CMB / combined budget).
- [bal-meter-506.md](bal-meter-506.md) (Lemma PM, BAL witness).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock).

## 2. Setup

Use Lemma PM/CMB notation [imported]. Fix `P=AC`, `p=2`, `rho = 3307/3136`, `R = 59/56`, `c_B = 1/52500`, `ln8192 := ln(8192)`, `L >= 3` (so `m = p*floor((L-1)/p) >= 2`; the degenerate `L=2,m=0` case is outside the route-D meter domain). Let `S` be any BAL P=AC circular word of length `h=2w>=4`, `1<=t<=w-1`, with `f_AA=f_CC=t`, `f_AC=f_CA=w-t`, `n_AA=n_CC=0`, `n_AC=n_CA=1` (Lemma BAL-PAC-EXH, [imported from boundary32]).

For `Q3 := {AA,CC,AC}`:
- `f_Q3 = f_AA + f_CC + f_AC = t + t + (w-t) = w+t = h/2+t`.
- `n_Q3 = n_AA + n_CC + n_AC = 0 + 0 + 1 = 1`.
- `delta_Q3 = p*f_Q3 - n_Q3*h = 2*(h/2+t) - h = 2t != 0`.
- Route A does not apply (`n_Q3 != 0`); route D applies (Lemma PM(6), `J=1`, `delta_Q3 != 0`) subject to the spatial condition and the PM(6) margin hypothesis.

The finite channel constant is `V2(Q3) = V2({AA,CC,AC}) = 1.0938656134488238...` (max over `r in {A,C,G,T}^2` attained at `r=('A','A')`; finite channel evaluation, verifier block A). The per-position centered range bound is `|Q3|*R^2+1 = 3*R^2+1`.

## 3. Complement identity and explicit spatial-variance control

**Lemma Q3-COMP (A/C complement identity).** [proved] On any circular word over `{A,C}` and any window length `m>=1`,
`cnt_Q3(s,m) = m - cnt_CA(s,m)`, hence `V_Q3 = V_CA`.

*Proof.* On an A/C-only window every pair is AA, AC, CA, or CC, so `cnt_AA+cnt_CC+cnt_AC+cnt_CA = m`. Therefore `cnt_Q3 = cnt_AA+cnt_CC+cnt_AC = m-cnt_CA`. The mean shifts by the constant `1-f_CA/h`, so the centered variance is identical: `V_Q3 = V_CA`. QED.

**Corollary Q3-SV-BAL (inherited CA spatial control; whole BAL P=AC class).** [proved] On every BAL P=AC word with `h=2w>=4`, `m>=2`, `t=f_AA>=1`,
`V_Q3 = V_CA <= (t/sqrt(h*m) + 1/(2m))^2`,
and therefore the route-D spatial condition holds automatically:
`m*V_Q3 <= (t/sqrt(h) + 1/(2*sqrt(m)))^2 <= 4t^2 = delta_Q3^2`.

*Proof.* Immediate from Lemma Q3-COMP and Corollary CA-SV-BAL in [bal-pairmeter-boundary32-506.md](bal-pairmeter-boundary32-506.md) (which uses the A/C telescoping identity for CA and the universal absent-pair spatial bound `V_{AA+CC} <= 4t^2/(h*m)`, both placement-independent on the whole BAL P=AC class). QED.

## 4. Exact boundary

Define the route-D residual budget and Q3 coefficients

`D_D(h,L,p) := c_B*h^4/(L*ln8192) - 9*h^3/(2*m)` (same route-D floor as boundaries 29--32),

`A_Q3(h,m) := 27*V2(Q3)*h^4/(2*m) + 9*h^4/(8*m^2)`,

`B_Q3(h,m) := (3*R^2+1)*h^2 + 9*h^4/(2*m*sqrt(h*m))`.

The route-D variance bound is `Var(Z_Q3 | S) <= 3*V2(Q3)/m + V_Q3 <= 3*V2(Q3)/m + t^2/(h*m) + t/(m*sqrt(h*m)) + 1/(4*m^2)`, the per-position range bound is `3*R^2+1`, and the precision target is `|delta_Q3|/(3*h^2) = 2*t/(3*h^2)`. The Lemma-CMB route-D sufficient count is within budget `c_B*h^4/L` iff

`D_D(h,L,p) >= A_Q3(h,m)/t^2 + B_Q3(h,m)/t`.

(Algebra: `eps=2t/(3h^2)`, `eps^2=4t^2/(9*h^4)`, Bernstein gives `c_B*h^4/L >= ln8192*(2*Var/eps^2 + 2*(3*R^2+1)/(3*eps)) = ln8192*(27*V2(Q3)*h^4/(2*m*t^2) + 9*h^4*V_Q3/(2*t^2) + (3*R^2+1)*h^2/t)`; substituting the Lemma Q3-SV upper bound for `V_Q3` gives `9*h^4*V_Q3/(2*t^2) <= 9*h^3/(2*m) + 9*h^4/(2*t*m*sqrt(h*m)) + 9*h^4/(8*t^2*m^2)`, which rearranges to the displayed inequality.)

**Proposition Q3-ROUTE-D-BOUND (exact {AA,CC,AC} route-D Bernstein boundary on the whole BAL P=AC class).** [proved algebra + finite arithmetic] Let `S` be any BAL P=AC word, `h=2w`, `t=f_AA=f_CC>=1`, `L>=3`, `p=2`, `m>=2`.

1. *All-t floor obstruction.* If `D_D(h,L,p) <= 0` (equivalently `h <= H_D(L,p) := 9*L*ln8192/(2*m*c_B) = H_floor(L,p)/4`), then no `t>=1` satisfies this Lemma-CMB route-D Q3 certificate.

2. *Exact certified boundary.* If `D_D(h,L,p) > 0`, this Lemma-CMB route-D Q3 certificate holds iff

   `D_D*t^2 - B_Q3(h,m)*t - A_Q3(h,m) >= 0`,

   equivalently

   `t >= t_star_Q3(h,L,p) := ceil((B_Q3(h,m) + sqrt(B_Q3(h,m)^2 + 4*A_Q3(h,m)*D_D(h,L,p))) / (2*D_D(h,L,p)))`.

   The positive real root is unique.

3. *Coefficient comparison.* Relative to singleton CA (boundary32), `A_Q3` is slightly smaller because `V2(Q3)=1.0938656... < rho^2=V2({CA})=1.1120294...`, while `B_Q3` is larger because the range term is `3*R^2+1` instead of `R^2+1` (the spatial-control terms are identical by Lemma Q3-COMP). On the displayed witness scales this makes `t_star_Q3` slightly smaller than `t_star_CA` (e.g. `2997` vs `3022` at `h=10^7,L=1000`); this is a certificate-form comparison only, not a dominance claim for all parameters.

4. *Sharpness on witness scales.* For `L=1000, p=2, m=998`:

   - `h = 10^7` (`h>H_D`, `D_D>0`): `t_star_Q3 = 2997`; `t=2996` fails and `t=2997` passes this exact Bernstein inequality (boundary-tight for this certificate form).
   - `h = 2*H_floor = 17,064,756` (integerized): `t_star_Q3 = 2838`.
   - `h = 2,133,096` (just above `H_D`): `t_star_Q3 = 64,490,469`, which exceeds `w-1 = 1,066,547`; hence no BAL P=AC Q3 route-D certificate of this form exists just above the route-D floor at this `L`.

*Proof.* (1),(2) are the same quadratic rearrangement as boundaries 29--32 after substituting Lemma Q3-COMP / Corollary Q3-SV-BAL. (3) is coefficient comparison. (4) is finite arithmetic (verifier block C). QED.

## 5. Corollary (exact Q3-route-D-certified subclass)

**Corollary Q3-ROUTE-D-CERT.** [proved by Proposition Q3-ROUTE-D-BOUND + Lemma BAL-PAC-EXH + Corollary Q3-SV-BAL] For fixed `L>=3, p=2` and any BAL P=AC word `S` with `h=2w > H_D(L,p)` and `t=f_AA=f_CC>=1`, the 3-pair `Q3={AA,CC,AC}` Lemma-CMB route-D Bernstein certificate (with the explicit CA-complement spatial control) is certified within budget `c_B*h^4/L` iff `t >= t_star_Q3(h,L,p)`. Therefore the exact certified subclass for this certificate form is

`{ S BAL, P=AC : h=2w>H_D(L,p), t=f_AA>=1, t>=t_star_Q3(2w,L,p) }`;

it is empty when the floor fails or when `t_star_Q3(2w,L,p) > w-1`. The same boundary form applies to `Q3'={AA,CC,CA}` by A<->C symmetry (same `V2` on the symmetric worst-case pair, same range, same `delta^2` and spatial control via AC).

## 6. What this does not show

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No claim that the V_Q3 upper bound is tight (it is inherited from the CA complement / AA+CC spatial bound).
- No claim that Q3 is better than CA/AC/AA route-D as a true statistic, only as this explicit Bernstein certificate on the displayed scales.
- No claim that route A applies to Q3 (it does not: `n_Q3=1`).
- No direct `h`-recovery without the PM(6) winding-count/`C,p` contract.
- No claim for `L=2` (degenerate `m=0` outside route-D meter domain).
- No claim about the other delta-nonzero 3-pair channels {AA,AC,CA},{CC,AC,CA} (they have `delta=-2t`, `n_Q=2`, and need their own V_Q/range treatment).
- No claim about larger alphabets beyond the P=AC alphabet-exhaustion consequence, or about BAL families with different run word `P`.
- No Lean proof.

## 7. Verifier

[verify_506_bal_pairmeter_boundary34.py](verify_506_bal_pairmeter_boundary34.py) (stdlib, `python3 -I`). It checks: [A] constants and finite `V2` evaluations for Q3={AA,CC,AC}, Q3'={AA,CC,CA}, CA, AC, AA, AA+CC; [B] whole-class BAL-PAC count identities, A/C complement identity `cnt_Q3=m-cnt_CA`, V_Q3=V_CA numeric identity on sampled windows, route-A non-applicability (`n_Q3!=0`), and automatic spatial condition via the inherited CA bound; [C] exact boundary arithmetic (floor obstruction, quadratic root, boundary-tight witness `2996/2997`, `2*H_floor` and just-above-H_D emptiness) and coefficient comparison with CA; [D] quadratic/original Bernstein inequality equivalence (using the stated V_Q3 bound) plus monotone tail; [L] local links and the no-closure marker. `--mutate` makes one block fail and exits 1.

## 8. Ledger

- Question: give one concrete remaining BAL pair-meter gap/boundary not yet certified on optimal-noisy (boundary33 recommended a delta-nonzero 3-pair channel, e.g. {AA,CC,AC}); provide an exact certified subclass or fail-closed obstruction with explicit witness/constants (#506 M2).
- Result: on the whole BAL P=AC class (`h=2w,f_AA=f_CC=t,f_AC=f_CA=w-t`), the 3-pair channel `Q3={AA,CC,AC}` has `f_Q3=h/2+t`, `n_Q3=1`, `delta_Q3=2t!=0` (route D). The A/C complement identity gives `cnt_Q3=m-cnt_CA` and `V_Q3=V_CA <= (t/sqrt(h*m)+1/(2m))^2`, so the route-D spatial condition is automatic (`m*V_Q3 <= 4t^2`). The Lemma-CMB route-D Bernstein boundary is: obstructed for all `t` when `h <= H_D = H_floor/4`; otherwise certified iff `t >= t_star_Q3(h,L,p) = ceil((B_Q3 + sqrt(B_Q3^2 + 4*A_Q3*D_D))/(2*D_D))`, with `D_D = c_B*h^4/(L*ln8192) - 9*h^3/(2*m)`, `A_Q3 = 27*V2(Q3)*h^4/(2*m) + 9*h^4/(8*m^2)`, `V2(Q3)=1.0938656134488238...`, `B_Q3 = (3*R^2+1)*h^2 + 9*h^4/(2*m*sqrt(h*m))`. At `L=1000,p=2`: `h=10^7` is boundary-tight at `2997` (`2996` fails), `h=17,064,756` gives `2838`, `h=2,133,096` is empty (`64,490,469 > 1,066,547`).
- Epistemic class: proved algebraic identity/bound/equivalence and finite numerical instantiation.
- Assumptions: scope lock of #506 M2; imported Lemma PM/CMB and boundary32 BAL-PAC-EXH / CA spatial control.
- Evidence: this note, `python3 -I docs/research/verify_506_bal_pairmeter_boundary34.py`.
- Failed approaches: none (identity/boundary note; no closure attempted).
- Recommended next packet: an exact Lemma-CMB route-D Bernstein boundary for a 3-pair channel with `n_Q=2` (e.g. {AA,AC,CA}, delta=-2t) on the whole BAL P=AC class, with explicit V_Q spatial control and constants (note its complement in A/C pairs is {CC}, giving a different spatial-control route than Q3).
