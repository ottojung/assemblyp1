# BAL pair-meter boundary 37: 3-pair {AA,CC,CA} route-D exact Bernstein boundary on the whole BAL P=AC class (symmetric Q3' / AC-complement) (#506 M2, epsilon=1/20)

**Status.** Exact small checked step (symmetric certified-subclass boundary for one explicit certificate form: delta-nonzero 3-pair route-D channel with `n_Q=1`, with explicit AC-telescoping spatial-variance control inherited by A/C symmetry; no new obstruction appears). No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of common length L, the estimator receives neither h nor B, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. Only the M2 BAL pair-meter budget question below is in scope.

"BAL" here means the balanced-letter dominant-run single-letter-obstructed family in the XREP-RM sense ([bal-meter-506.md](bal-meter-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)): `P=AC`, `p=2`, `delta_A=delta_C=0`.

## 0. Question

[bal-pairmeter-boundary34-506.md](bal-pairmeter-boundary34-506.md) certifies `Q3={AA,CC,AC}` (`delta=2t`, `n_Q=1`) on the whole BAL P=AC class via the CA-complement identity and the inherited CA-telescoping spatial control, and leaves open the other delta-nonzero 3-pair channels. [bal-pairmeter-boundary35-506.md](bal-pairmeter-boundary35-506.md)/[bal-pairmeter-boundary36-506.md](bal-pairmeter-boundary36-506.md) certify the `n_Q=2` pair `Q4/Q4'`. This note closes the remaining symmetric `n_Q=1` mate `Q3' := {AA,CC,CA}` (complement of `AC`, `delta=2t`). No new obstruction appears: the AC-telescoping spatial control has the same bound as CA by the same A/C-only argument, and the resulting Bernstein boundary is coefficient-identical to Q3 by symmetry (`V2(Q3')=V2(Q3)`). This is a conservative certified subclass / obstruction boundary for this certificate form, not a closure of BAL.

## 1. Sources

- [bal-pairmeter-boundary34-506.md](bal-pairmeter-boundary34-506.md) (Q3 boundary; named gap context).
- [bal-pairmeter-boundary33-506.md](bal-pairmeter-boundary33-506.md) (3-pair delta table: Q3' has `f=w+t, n=1, delta=2t`).
- [bal-pairmeter-boundary32-506.md](bal-pairmeter-boundary32-506.md) (whole BAL P=AC class / alphabet exhaustion; CA spatial control shape).
- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) (Lemma CMB / combined budget).
- [bal-meter-506.md](bal-meter-506.md) (Lemma PM, BAL witness).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock).

## 2. Setup

Use Lemma PM/CMB notation [imported]. Fix `P=AC`, `p=2`, `rho = 3307/3136`, `R = 59/56`, `c_B = 1/52500`, `ln8192 := ln(8192)`, `L >= 3` (so `m = p*floor((L-1)/p) >= 2`; the degenerate `L=2,m=0` case is outside the route-D meter domain). Let `S` be any BAL P=AC circular word of length `h=2w>=4`, `1<=t<=w-1`, with `f_AA=f_CC=t`, `f_AC=f_CA=w-t`, `n_AA=n_CC=0`, `n_AC=n_CA=1` (Lemma BAL-PAC-EXH, [imported from boundary32]).

For `Q3' := {AA,CC,CA}`:
- `f_Q3' = f_AA + f_CC + f_CA = t + t + (w-t) = w+t = h/2+t`.
- `n_Q3' = n_AA + n_CC + n_CA = 0 + 0 + 1 = 1`.
- `delta_Q3' = p*f_Q3' - n_Q3'*h = 2*(h/2+t) - h = 2t != 0`.
- Route A does not apply (`n_Q3' != 0`); route D applies (Lemma PM(6), `J=1`, `delta_Q3' != 0`) subject to the spatial condition and the PM(6) margin hypothesis.

The finite channel constant is `V2(Q3') = V2({AA,CC,CA}) = 1.0938656134488238...` (max over `r in {A,C,G,T}^2`, attained at `r=('A','A')`; finite channel evaluation, verifier block A). This equals `V2(Q3)` (same value and worst-case `r=('A','A')` on this symmetric channel). The per-position centered range bound is `|Q3'|*R^2+1 = 3*R^2+1`.

## 3. Complement identity and explicit spatial-variance control

**Lemma Q3P-COMP (A/C complement identity).** [proved] On any circular word over `{A,C}` and any window length `m>=1`,
`cnt_Q3'(s,m) = m - cnt_AC(s,m)`, hence `V_Q3' = V_AC`.

*Proof.* On an A/C-only window every pair is AA, AC, CA, or CC, so `cnt_AA+cnt_CC+cnt_CA+cnt_AC = m`. Therefore `cnt_Q3' = cnt_AA+cnt_CC+cnt_CA = m-cnt_AC`. The mean shifts by the constant `1-f_AC/h`, so the centered variance is identical: `V_Q3' = V_AC`. QED.

**Lemma AC-TELE (AC telescoping on A/C-only words).** [proved] On any circular word over `{A,C}`, with `x_i := 1_{S_i=='A'}`,
`cnt_AC(s,m) - cnt_CA(s,m) = x_s - x_{s+m} in {-1,0,1}` and
`cnt_AC(s,m) + cnt_CA(s,m) = m - cnt_{AA+CC}(s,m)`.
Consequently `cnt_AC(s,m) = (m - cnt_{AA+CC}(s,m) - d(s,m))/2` for some `d(s,m):=cnt_CA(s,m)-cnt_AC(s,m) in {-1,0,1}`.

*Proof.* For an A/C-only pair, `1_{AC}(S_i,S_{i+1}) - 1_{CA}(S_i,S_{i+1}) = x_i - x_{i+1}`. Summing over `i=s,...,s+m-1` telescopes to `x_s-x_{s+m}`, so `cnt_AC-cnt_CA = x_s-x_{s+m}`. The sum identity is the A/C-only pair partition. QED.

**Corollary Q3P-SV-BAL (inherited AC spatial control; whole BAL P=AC class).** [proved] On every BAL P=AC word with `h=2w>=4`, `m>=2`, `t=f_AA>=1`,
`V_Q3' = V_AC <= (t/sqrt(h*m) + 1/(2m))^2`,
and therefore the route-D spatial condition holds automatically:
`m*V_Q3' <= (t/sqrt(h) + 1/(2*sqrt(m)))^2 <= 4t^2 = delta_Q3'^2`.

*Proof.* By Lemma Q3P-COMP, `V_Q3'=V_AC`. By Lemma AC-TELE, `cnt_AC/m = (1 - cnt_{AA+CC}/m - d/m)/2` with `|d|<=1`, so `|cnt_AC/m - E[cnt_AC/m]| <= (1/2)|cnt_{AA+CC}/m - E[cnt_{AA+CC}/m]| + 1/(2m)` and hence `sqrt(V_AC) <= (1/2)sqrt(V_{AA+CC}) + 1/(2m)`. The universal BAL count-cap gives `V_{AA+CC} <= 4t^2/(h*m)` because `0 <= cnt_{AA+CC}(s,m) <= f_{AA+CC}=2t` and `E[cnt_{AA+CC}(s,m)]=m*2t/h` (Bhatia-Davis / bounded-support variance bound, as in boundary32/boundary29 route). Therefore `V_AC <= (t/sqrt(h*m) + 1/(2m))^2`. QED.

## 4. Exact boundary

Define the route-D residual budget and Q3' coefficients

`D_D(h,L,p) := c_B*h^4/(L*ln8192) - 9*h^3/(2*m)` (same route-D floor as boundaries 29--32,34),

`A_Q3'(h,m) := 27*V2(Q3')*h^4/(2*m) + 9*h^4/(8*m^2)`,

`B_Q3'(h,m) := (3*R^2+1)*h^2 + 9*h^4/(2*m*sqrt(h*m))`.

The route-D variance bound is `Var(Z_Q3' | S) <= 3*V2(Q3')/m + V_Q3' <= 3*V2(Q3')/m + t^2/(h*m) + t/(m*sqrt(h*m)) + 1/(4*m^2)`, the per-position range bound is `3*R^2+1`, and the precision target is `|delta_Q3'|/(3*h^2) = 2*t/(3*h^2)`. The Lemma-CMB route-D sufficient count is within budget `c_B*h^4/L` iff

`D_D(h,L,p) >= A_Q3'(h,m)/t^2 + B_Q3'(h,m)/t`.

(Algebra: identical to boundary34 with AC/CA swapped; `eps=2t/(3h^2)`, `eps^2=4t^2/(9*h^4)`, Bernstein gives the displayed inequality after substituting the Corollary Q3P-SV-BAL bound for `V_Q3'`.)

**Proposition Q3P-ROUTE-D-BOUND (exact {AA,CC,CA} route-D Bernstein boundary on the whole BAL P=AC class).** [proved algebra + finite arithmetic] Let `S` be any BAL P=AC word, `h=2w`, `t=f_AA=f_CC>=1`, `L>=3`, `p=2`, `m>=2`.

1. *All-t floor obstruction.* If `D_D(h,L,p) <= 0` (equivalently `h <= H_D(L,p) := 9*L*ln8192/(2*m*c_B) = H_floor(L,p)/4`), then no `t>=1` satisfies this Lemma-CMB route-D Q3' certificate.

2. *Exact certified boundary.* If `D_D(h,L,p) > 0`, this Lemma-CMB route-D Q3' certificate holds iff

   `D_D*t^2 - B_Q3'(h,m)*t - A_Q3'(h,m) >= 0`,

   equivalently

   `t >= t_star_Q3'(h,L,p) := ceil((B_Q3'(h,m) + sqrt(B_Q3'(h,m)^2 + 4*A_Q3'(h,m)*D_D(h,L,p))) / (2*D_D(h,L,p)))`.

   The positive real root is unique.

3. *Symmetry/no-new-obstruction.* `D_D` is shared, `A_Q3'=A_Q3`, `B_Q3'=B_Q3`, and `t_star_Q3'=t_star_Q3` because `V2(Q3')=V2(Q3)` and the AC spatial-control bound has the same form as the CA bound. No new obstruction appears: this is the A<->C symmetric mate of boundary34 (complement of AC rather than CA), with identical constants/thresholds.

4. *Sharpness on witness scales.* For `L=1000, p=2, m=998`:

   - `h = 10^7` (`h>H_D`, `D_D>0`): `t_star_Q3' = 2997`; `t=2996` fails and `t=2997` passes this exact Bernstein inequality (boundary-tight for this certificate form).
   - `h = 2*H_floor = 17,064,756` (integerized): `t_star_Q3' = 2838` (boundary-tight: `2837` fails, `2838` passes).
   - `h = 2,133,096` (just above `H_D`): `t_star_Q3' = 64,490,469`, which exceeds `w-1 = 1,066,547`; hence no BAL P=AC Q3' route-D certificate of this form exists just above the route-D floor at this `L`.

*Proof.* (1),(2) are the quadratic rearrangement after substituting Lemma Q3P-COMP / Corollary Q3P-SV-BAL. (3) is coefficient equality by A<->C symmetry and the finite V2 evaluation. (4) is finite arithmetic (verifier block C). QED.

## 5. Corollary (exact Q3'-route-D-certified subclass)

**Corollary Q3P-ROUTE-D-CERT.** [proved by Proposition Q3P-ROUTE-D-BOUND + Lemma BAL-PAC-EXH + Corollary Q3P-SV-BAL] For fixed `L>=3, p=2` and any BAL P=AC word `S` with `h=2w > H_D(L,p)` and `t=f_AA=f_CC>=1`, the 3-pair `Q3'={AA,CC,CA}` Lemma-CMB route-D Bernstein certificate (with the explicit AC-complement spatial control) is certified within budget `c_B*h^4/L` iff `t >= t_star_Q3'(h,L,p)`. Therefore the exact certified subclass for this certificate form is

`{ S BAL, P=AC : h=2w > H_D(L,p), t=f_CC>=1, t>=t_star_Q3'(h,L,p) }`;

it is empty when the floor fails or when `t_star_Q3'(h,L,p) > w-1`. This is the A<->C symmetric mate of boundary34's Q3 subclass and has identical constants/thresholds.

## 6. What this does not show

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No claim that the AC-telescoping/Cauchy-Schwarz spatial bound is tight for the worst-case window structure.
- No claim that Q3' is better than Q3/CA/AC/AA route-D as a true statistic, only as this explicit Bernstein certificate on the displayed scales.
- No claim that route A applies to Q3' (it does not: `n_Q3'=1`).
- No direct `h`-recovery without the PM(6) winding-count/`C,p` contract.
- No claim for `L=2` (degenerate `m=0` outside route-D meter domain).
- No claim about larger alphabets beyond the P=AC alphabet-exhaustion consequence, or about BAL families with different run word `P`.
- No Lean proof.

## 7. Verifier

[verify_506_bal_pairmeter_boundary37.py](verify_506_bal_pairmeter_boundary37.py) (stdlib, `python3 -I`). It checks: [A] constants and finite `V2` evaluations for Q3'={AA,CC,CA}, Q3={AA,CC,AC}, AC, CA and equality `V2(Q3')=V2(Q3)`; [B] whole-class BAL-PAC count identities, A/C complement identity `cnt_Q3'=m-cnt_AC`, AC telescoping identity, V_Q3'=V_AC numeric identity on sampled windows, the AC spatial bound and automatic route-D spatial condition; [C] exact boundary arithmetic (floor/root, boundary-tight witnesses at `h=10^7` and `h=17,064,756`, and the just-above-H_D empty point) and equality with Q3 thresholds; [D] quadratic/original Bernstein inequality equivalence (using the stated V_AC bound) plus monotone tail; [L] local links and the no-closure marker. `--mutate` makes one block fail and exits 1.

## 8. Ledger

- Question: give one concrete remaining BAL pair-meter gap/boundary not yet certified on optimal-noisy (symmetric n_Q=1 3-pair mate Q3'={AA,CC,CA}); provide an exact certified subclass or fail-closed obstruction with explicit witness/constants (#506 M2).
- Result: on the whole BAL P=AC class (`h=2w,f_AA=f_CC=t,f_AC=f_CA=w-t`), the 3-pair channel `Q3'={AA,CC,CA}` has `f_Q3'=h/2+t`, `n_Q3'=1`, `delta_Q3'=2t!=0` (route D). The A/C complement identity gives `cnt_Q3'=m-cnt_AC` and `V_Q3'=V_AC`; AC telescoping gives `cnt_AC-cnt_CA = x_{s+m}-x_s in {-1,0,1}` and the inherited spatial control `V_AC <= (t/sqrt(h*m)+1/(2m))^2` (automatic `m*V_Q3' <= 4t^2`). No new obstruction appears: this is the A<->C symmetric mate of boundary34. The Lemma-CMB route-D Bernstein boundary is: obstructed for all `t` when `h <= H_D = H_floor/4`; otherwise certified iff `t >= t_star_Q3'(h,L,p) = ceil((B_Q3' + sqrt(B_Q3'^2 + 4*A_Q3'*D_D))/(2*D_D))`, with `D_D = c_B*h^4/(L*ln8192) - 9*h^3/(2*m)`, `A_Q3' = 27*V2(Q3')*h^4/(2*m) + 9*h^4/(8*m^2)`, `V2(Q3')=1.0938656134488238...`, `B_Q3' = (3*R^2+1)*h^2 + 9*h^4/(2*m*sqrt(h*m))`. At `L=1000,p=2`: `h=10^7` is boundary-tight at `2997` (`2996` fails), `h=17,064,756` is boundary-tight at `2838` (`2837` fails), `h=2,133,096` is empty (`64,490,469 > 1,066,547`).
- Epistemic class: proved algebraic identity/bound/equivalence and finite numerical instantiation.
- Assumptions: scope lock of #506 M2; imported Lemma PM/CMB and boundary32 BAL-PAC-EXH / CA spatial-control shape.
- Evidence: this note, `python3 -I docs/research/verify_506_bal_pairmeter_boundary37.py`.
- Failed approaches: none (symmetric identity/boundary note; no new obstruction beyond the symmetric spatial-control route already handled).
- Recommended next packet: a remaining genuinely different BAL gap (not the symmetric Q3/Q3' or Q4/Q4' mate): e.g. an exact route-D Bernstein boundary for singleton AC or CA on the whole BAL P=AC class with a tighter actual-window V control (beyond the Cauchy-Schwarz bound used in boundary31/32) giving an explicit constant comparison to AA route-D, or a non-pair-indicator / non-mean statistic on a below-floor BAL instance with an explicit budget comparison; give an explicit certified subclass or fail-closed obstruction with constants.
