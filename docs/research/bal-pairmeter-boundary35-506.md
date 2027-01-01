# BAL pair-meter boundary 35: 3-pair {AA,AC,CA} route-D exact Bernstein boundary on the whole BAL P=AC class (#506 M2, epsilon=1/20)

**Status.** Exact small checked step (sharp obstruction/certification boundary for one explicit certificate form: delta-nonzero 3-pair route-D channel with `n_Q=2`, with an explicit count-cap spatial-variance control; the CA-telescoping control route of boundary34 is fail-closed for this channel). No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of common length L, the estimator receives neither h nor B, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. Only the M2 BAL pair-meter budget question below is in scope.

"BAL" here means the balanced-letter dominant-run single-letter-obstructed family in the XREP-RM sense ([bal-meter-506.md](bal-meter-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)): `P=AC`, `p=2`, `delta_A=delta_C=0`.

## 0. Question

[bal-pairmeter-boundary34-506.md](bal-pairmeter-boundary34-506.md) certifies the 3-pair `Q3={AA,CC,AC}` (`delta=2t`, `n_Q=1`) on the whole BAL P=AC class via the A/C complement identity `Q3 = complement of CA` and the CA telescoping spatial control. It names the next packet: "an exact Lemma-CMB route-D Bernstein boundary for a 3-pair channel with `n_Q=2` (e.g. {AA,AC,CA}, delta=-2t) on the whole BAL P=AC class, with explicit V_Q spatial control and constants (note its complement in A/C pairs is {CC}, giving a different spatial-control route than Q3)." This note closes that named gap for `Q4 := {AA,AC,CA}` by recording the fail-closed obstruction for the CA-telescoping route and giving an alternative explicit count-cap/Bhatia-Davis spatial control and the resulting exact Lemma-CMB route-D Bernstein boundary. This is a conservative certified subclass / obstruction boundary for this certificate form, not a closure of BAL.

## 1. Sources

- [bal-pairmeter-boundary34-506.md](bal-pairmeter-boundary34-506.md) (Q3 boundary; named next packet).
- [bal-pairmeter-boundary33-506.md](bal-pairmeter-boundary33-506.md) (3-pair delta table: Q4 has `f=h-t, n=2, delta=-2t`).
- [bal-pairmeter-boundary32-506.md](bal-pairmeter-boundary32-506.md) (whole BAL P=AC class / alphabet exhaustion; CA/CC spatial-control context).
- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) (Lemma CMB / combined budget).
- [bal-meter-506.md](bal-meter-506.md) (Lemma PM, BAL witness).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock).

## 2. Setup

Use Lemma PM/CMB notation [imported]. Fix `P=AC`, `p=2`, `rho = 3307/3136`, `R = 59/56`, `c_B = 1/52500`, `ln8192 := ln(8192)`, `L >= 3` (so `m = p*floor((L-1)/p) >= 2`; the degenerate `L=2,m=0` case is outside the route-D meter domain). Let `S` be any BAL P=AC circular word of length `h=2w>=4`, `1<=t<=w-1`, with `f_AA=f_CC=t`, `f_AC=f_CA=w-t`, `n_AA=n_CC=0`, `n_AC=n_CA=1` (Lemma BAL-PAC-EXH, [imported from boundary32]).

For `Q4 := {AA,AC,CA}`:
- `f_Q4 = f_AA + f_AC + f_CA = t + (w-t) + (w-t) = h-t`.
- `n_Q4 = n_AA + n_AC + n_CA = 0 + 1 + 1 = 2`.
- `delta_Q4 = p*f_Q4 - n_Q4*h = 2*(h-t) - 2*h = -2t != 0`.
- Route A does not apply (`n_Q4 != 0`); route D applies (Lemma PM(6), `J=1`, `delta_Q4 != 0`) subject to the spatial condition and the PM(6) margin hypothesis.

The finite channel constant is `V2(Q4) = V2({AA,AC,CA}) = 1.0938656134488238...` (max over `r in {A,C,G,T}^2` attained at `r=('A','C')`; finite channel evaluation, verifier block A). The per-position centered range bound is `|Q4|*R^2+1 = 3*R^2+1`.

## 3. Complement identity and the CA-telescoping obstruction

**Lemma Q4-COMP (A/C complement identity).** [proved] On any circular word over `{A,C}` and any window length `m>=1`,
`cnt_Q4(s,m) = m - cnt_CC(s,m)`, hence `V_Q4 = V_CC`.

*Proof.* On an A/C-only window every pair is AA, AC, CA, or CC, so `cnt_AA+cnt_AC+cnt_CA+cnt_CC = m`. Therefore `cnt_Q4 = cnt_AA+cnt_AC+cnt_CA = m-cnt_CC`. The mean shifts by the constant `1-f_CC/h`, so the centered variance is identical: `V_Q4 = V_CC`. QED.

**Obstruction Q4-TELE (CA-telescoping route is fail-closed for CC/Q4).** [proved + finite witness] The boundary34/32 CA-telescoping spatial-control route does not transfer to Q4:

1. *No CA/AC-type bounded telescoping for CC.* [proved] On an A/C-only circular word, with `x_i := 1_{S_i=='A'}` and `N_A(s,m) := sum_{i=0}^{m-1} x_{s+i}`,
   `cnt_CC(s,m) - cnt_AA(s,m) = m - 2*N_A(s,m) + (x_s-x_{s+m})`,
   which depends on the window A-composition and is not bounded by a constant independent of window content (unlike `cnt_CA-cnt_AC in {-1,0,1}`).
2. *V_CC can exceed V_{AA+CC}.* [finite witness] The BAL P=AC clumped word `S = A^{t+1} C^{t+1} (AC)^{w-t-1}` with `w=5,t=3,h=10,m=2` has `V_CC = V_AA = 0.16` but `V_{AA+CC} = 0.14`; thus `V_Q4 = V_CC > V_{AA+CC}`. (Verifier block B.)
3. *Consequence.* The boundary34 automatic spatial condition `V_Q4 <= (t/sqrt(h*m)+1/(2m))^2` is not implied by the CA-telescoping/V_{AA+CC} argument for Q4. This obstructs that certificate route only; it does not rule out a different spatial control.

*Proof of (1).* Write `y_i=1-x_i`. Then `cnt_CC - cnt_AA = sum_{i=0}^{m-1}((1-x_i)(1-x_{i+1}) - x_i x_{i+1}) = sum_{i=0}^{m-1}(1-x_i-x_{i+1}) = m - (sum_{i=0}^{m-1}x_i + sum_{i=1}^{m}x_i) = m - 2*N_A(s,m) + x_s-x_{s+m}`. QED.

## 4. Explicit count-cap spatial-variance control

**Lemma Q4-CAP (count-cap / Bhatia-Davis bound for CC on the whole BAL P=AC class).** [proved] For every BAL P=AC word `S` (`h=2w`, `f_CC=t>=1`) and every window length `m>=1`,
`0 <= cnt_CC(s,m) <= t`, `E_s[cnt_CC(s,m)] = m*t/h`, and
`V_Q4 = V_CC = Var_s(cnt_CC(s,m)/m) <= t^2*(h-m)/(h^2*m) = t^2/(h*m) - t^2/h^2`.

Consequently the route-D spatial condition holds automatically:
`m*V_Q4 <= t^2*(h-m)/h^2 <= t^2 <= 4t^2 = delta_Q4^2`.

*Proof.* A circular window contains a subset of the word positions, hence `cnt_CC(s,m) = sum_{i=0}^{m-1} 1_{S_{s+i}S_{s+i+1}=CC} <= sum_{j=0}^{h-1} 1_{S_jS_{j+1}=CC} = f_CC = t`; also `cnt_CC(s,m) >= 0`. The window-average identity gives `E_s[cnt_CC(s,m)] = m*f_CC/h = m*t/h`. By the Bhatia-Davis / bounded-support variance bound (for a random variable in `[0,M]` with mean `mu`, `Var <= mu*(M-mu)`), with `M=t`, `mu=m*t/h`,
`Var_s(cnt_CC(s,m)) <= (m*t/h)*(t-m*t/h) = m*t^2*(h-m)/h^2`.
Dividing by `m^2` gives `V_CC <= t^2*(h-m)/(h^2*m)`. QED.

## 5. Exact boundary

Define the route-D residual budget and Q4 coefficients

`D_{D,CC}(h,L,p) := c_B*h^4/(L*ln8192) - 9*h^3/(2*m) + 9*h^2/2`,

`A_Q4(h,m) := 27*V2(Q4)*h^4/(2*m)`,

`B_Q4(h,m) := (3*R^2+1)*h^2`.

The route-D variance bound is `Var(Z_Q4 | S) <= 3*V2(Q4)/m + V_Q4 <= 3*V2(Q4)/m + t^2*(h-m)/(h^2*m)`, the per-position range bound is `3*R^2+1`, and the precision target is `|delta_Q4|/(3*h^2) = 2*t/(3*h^2)`. The Lemma-CMB route-D sufficient count is within budget `c_B*h^4/L` iff

`D_{D,CC}(h,L,p) >= A_Q4(h,m)/t^2 + B_Q4(h,m)/t`.

(Algebra: `eps=2t/(3h^2)`, `eps^2=4t^2/(9*h^4)`, Bernstein gives `c_B*h^4/L >= ln8192*(2*Var/eps^2 + 2*(3*R^2+1)/(3*eps)) = ln8192*(27*V2(Q4)*h^4/(2*m*t^2) + 9*h^4*V_Q4/(2*t^2) + (3*R^2+1)*h^2/t)`; substituting the Lemma Q4-CAP bound `V_Q4 <= t^2*(h-m)/(h^2*m)` gives `9*h^4*V_Q4/(2*t^2) <= 9*h^3/(2*m) - 9*h^2/2`, which rearranges to the displayed inequality.)

**Proposition Q4-ROUTE-D-BOUND (exact {AA,AC,CA} route-D Bernstein boundary on the whole BAL P=AC class).** [proved algebra + finite arithmetic] Let `S` be any BAL P=AC word, `h=2w`, `t=f_AA=f_CC>=1`, `L>=3`, `p=2`, `m>=2`.

1. *All-t floor obstruction.* If `D_{D,CC}(h,L,p) <= 0`, then no `t>=1` satisfies this Lemma-CMB route-D Q4 certificate. (For the relevant large-`h` regime this is essentially the same threshold as `h <= H_D(L,p)`; at the displayed `L=1000,p=2` the positive large-`h` root of `D_{D,CC}=0` is `~2,132,096`, just below `H_D=2,133,094.467...`.)

2. *Exact certified boundary.* If `D_{D,CC}(h,L,p) > 0`, this Lemma-CMB route-D Q4 certificate holds iff

   `D_{D,CC}*t^2 - B_Q4(h,m)*t - A_Q4(h,m) >= 0`,

   equivalently

   `t >= t_star_Q4(h,L,p) := ceil((B_Q4(h,m) + sqrt(B_Q4(h,m)^2 + 4*A_Q4(h,m)*D_{D,CC}(h,L,p))) / (2*D_{D,CC}(h,L,p)))`.

   The positive real root is unique.

3. *Spatial-control comparison.* Relative to Q3 (boundary34), Q4 has the same `|delta|=2t` and the same range term `3*R^2+1`, but a tighter spatial bound (`V_CC <= t^2/(h*m)-t^2/h^2` versus `V_CA <= t^2/(h*m)+t/(m*sqrt(h*m))+1/(4*m^2)`), which removes the cross terms from `A,B` and adds `+9*h^2/2` to the residual budget. Consequently `t_star_Q4` is smaller than `t_star_Q3` on the displayed witness scales (e.g. `2983` vs `2997` at `h=10^7,L=1000`; `122,224` vs `64,490,469` at `h=2,133,096`, where Q4 is certified but Q3 is empty). This is a certificate-form comparison only, not a dominance claim for all parameters.

4. *Sharpness on witness scales.* For `L=1000, p=2, m=998`:

   - `h = 10^7` (`D_{D,CC}>0`): `t_star_Q4 = 2983`; `t=2982` fails and `t=2983` passes this exact Bernstein inequality (boundary-tight for this certificate form).
   - `h = 2*H_floor = 17,064,756` (integerized): `t_star_Q4 = 2829` (boundary-tight: `2828` fails, `2829` passes).
   - `h = 2,133,096` (just above `H_D`): `t_star_Q4 = 122,224`, which is <= `w-1 = 1,066,547`; hence this Q4 route-D certificate is non-empty just above the H_D floor at this `L` (unlike Q3 at the same point).

*Proof.* (1),(2) are the quadratic rearrangement after substituting Lemma Q4-COMP / Lemma Q4-CAP. (3) is coefficient comparison. (4) is finite arithmetic (verifier block C). QED.

## 6. Corollary (exact Q4-route-D-certified subclass)

**Corollary Q4-ROUTE-D-CERT.** [proved by Proposition Q4-ROUTE-D-BOUND + Lemma BAL-PAC-EXH + Lemma Q4-CAP] For fixed `L>=3, p=2` and any BAL P=AC word `S` with `h=2w>=4` and `t=f_AA=f_CC>=1`, the 3-pair `Q4={AA,AC,CA}` Lemma-CMB route-D Bernstein certificate (with the explicit count-cap spatial control) is certified within budget `c_B*h^4/L` iff `D_{D,CC}(2w,L,p) > 0` and `t >= t_star_Q4(2w,L,p)`. Therefore the exact certified subclass for this certificate form is

`{ S BAL, P=AC : h=2w>=4, t=f_AA>=1, D_{D,CC}(2w,L,p)>0, t>=t_star_Q4(2w,L,p) }`;

it is empty when the floor fails or when `t_star_Q4(2w,L,p) > w-1`. The same boundary form applies to `Q4'={CC,AC,CA}` by A<->C symmetry (complement `{AA}`, same count-cap bound `V_AA <= t^2*(h-m)/(h^2*m)`, same `V2` worst-case magnitude, same `delta^2` and range).

## 7. What this does not show

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No claim that the V_CC count-cap bound is tight for the worst-case window structure.
- No claim that Q4 is better than Q3/CA/AC/AA route-D as a true statistic, only as this explicit Bernstein certificate on the displayed scales.
- No claim that route A applies to Q4 (it does not: `n_Q4=2`).
- No direct `h`-recovery without the PM(6) winding-count/`C,p` contract.
- No claim for `L=2` (degenerate `m=0` outside route-D meter domain).
- No claim about the symmetric n_Q=2 channel {CC,AC,CA} beyond the stated symmetry corollary.
- No claim about larger alphabets beyond the P=AC alphabet-exhaustion consequence, or about BAL families with different run word `P`.
- No Lean proof.

## 8. Verifier

[verify_506_bal_pairmeter_boundary35.py](verify_506_bal_pairmeter_boundary35.py) (stdlib, `python3 -I`). It checks: [A] constants and finite `V2` evaluations for Q4={AA,AC,CA}, Q4'={CC,AC,CA}, Q3, CA, CC, AA; [B] whole-class BAL-PAC count identities, A/C complement identity `cnt_Q4=m-cnt_CC`, V_Q4=V_CC numeric identity on sampled windows, the CA-telescoping obstruction witness (`V_CC > V_{AA+CC}` at the stated clumped word), and the count-cap spatial condition `V_CC <= t^2*(h-m)/(h^2*m)` and automatic route-D spatial condition; [C] exact boundary arithmetic (floor/root, boundary-tight witnesses at `h=10^7` and `h=17,064,756`, and the just-above-H_D point showing Q4 non-empty while Q3 is empty) and coefficient comparison with Q3; [D] quadratic/original Bernstein inequality equivalence (using the stated V_CC bound) plus monotone tail; [L] local links and the no-closure marker. `--mutate` makes one block fail and exits 1.

## 9. Ledger

- Question: give one concrete remaining BAL pair-meter gap/boundary not yet certified on optimal-noisy (boundary34 recommended an n_Q=2 3-pair channel, e.g. {AA,AC,CA}, delta=-2t); provide an exact certified subclass or fail-closed obstruction with explicit witness/constants (#506 M2).
- Result: on the whole BAL P=AC class (`h=2w,f_AA=f_CC=t,f_AC=f_CA=w-t`), the 3-pair channel `Q4={AA,AC,CA}` has `f_Q4=h-t`, `n_Q4=2`, `delta_Q4=-2t!=0` (route D). The A/C complement identity gives `cnt_Q4=m-cnt_CC` and `V_Q4=V_CC`, but the CA/AC telescoping route is fail-closed for CC (no bounded telescoping; witness `w=5,t=3,m=2,h=10`: `V_CC=0.16 > V_{AA+CC}=0.14`). The count-cap bound gives the explicit spatial control `V_CC <= t^2*(h-m)/(h^2*m)` (hence `m*V_CC <= t^2 <= 4t^2`, automatic). The Lemma-CMB route-D Bernstein boundary is: obstructed for all `t` when `D_{D,CC}(h,L,p) := c_B*h^4/(L*ln8192) - 9*h^3/(2*m) + 9*h^2/2 <= 0`; otherwise certified iff `t >= t_star_Q4(h,L,p) = ceil((B_Q4 + sqrt(B_Q4^2 + 4*A_Q4*D_{D,CC}))/(2*D_{D,CC}))`, with `A_Q4 = 27*V2(Q4)*h^4/(2*m)`, `V2(Q4)=1.0938656134488238...`, `B_Q4 = (3*R^2+1)*h^2`. At `L=1000,p=2`: `h=10^7` is boundary-tight at `2983` (`2982` fails), `h=17,064,756` is boundary-tight at `2829` (`2828` fails), `h=2,133,096` is certified at `122,224 <= 1,066,547` (unlike Q3 which is empty there).
- Epistemic class: proved algebraic identity/bound/equivalence and finite numerical instantiation.
- Assumptions: scope lock of #506 M2; imported Lemma PM/CMB and boundary32 BAL-PAC-EXH.
- Evidence: this note, `python3 -I docs/research/verify_506_bal_pairmeter_boundary35.py`.
- Failed approaches: CA-telescoping/V_{AA+CC} spatial-control route fails for CC/Q4 (explicit witness `V_CC>V_{AA+CC}`); replaced by count-cap/Bhatia-Davis bound.
- Recommended next packet: an exact Lemma-CMB route-D Bernstein boundary for the symmetric n_Q=2 3-pair channel `Q4'={CC,AC,CA}` (complement `{AA}`, same count-cap route) stated as an explicit corollary/witness only if a new obstruction appears; otherwise move to a remaining genuinely different BAL gap (e.g. a non-3-pair or non-pair statistic, or a different P!=AC BAL family) with an explicit obstruction/certified subclass and constants.
