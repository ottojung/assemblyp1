# BAL pair-meter boundary 32: whole BAL P=AC alphabet exhaustion + singleton CA common-pair route-D exact Bernstein boundary (#506 M2, epsilon=1/20)

**Status.** Exact small checked step (alphabet-exhaustion characterization + sharp obstruction/certification boundary for one explicit certificate form, singleton common-pair route-D CA channel, on the whole BAL P=AC class). No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of common length L, the estimator receives neither h nor B, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. Only the M2 BAL pair-meter budget question below is in scope.

"BAL" here means the balanced-letter dominant-run single-letter-obstructed family in the XREP-RM sense ([bal-meter-506.md](bal-meter-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)): `P=AC`, `p=2`, `delta_A=delta_C=0`.

## 0. Question

[bal-pairmeter-boundary31-506.md](bal-pairmeter-boundary31-506.md) gives the exact singleton AC route-D boundary on BAL-AC and names a remaining gap: "no claim about non-BAL-AC balanced families...". [bal-pairmeter-boundary30-506.md](bal-pairmeter-boundary30-506.md) likewise names "an exact boundary for a genuinely different family/channel..." as a next packet. This note closes one concrete part of that gap: it proves that for `P=AC` the BAL condition already forces the word to be A/C-only (alphabet exhaustion), so the "non-BAL-AC balanced family" for `P=AC` does not exist; and it gives the explicit singleton CA route-D exact Bernstein boundary on that whole BAL P=AC class (the A<->C symmetric common-pair companion to boundary31, made explicit with witness/constants). This is a fail-closed scope characterization plus a certified subclass/obstruction boundary for this certificate form, not a closure of BAL.

## 1. Sources

- [bal-pairmeter-boundary31-506.md](bal-pairmeter-boundary31-506.md) (singleton AC route-D; named non-BAL-AC-family gap).
- [bal-pairmeter-boundary30-506.md](bal-pairmeter-boundary30-506.md) (AC+CA combined route-D).
- [bal-pairmeter-routeD-exact-boundary-506.md](bal-pairmeter-routeD-exact-boundary-506.md) (single-AA route-D exact boundary).
- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) (Lemma CMB / combined budget).
- [bal-meter-506.md](bal-meter-506.md) (Lemma PM, BAL witness).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock).

## 2. Alphabet-exhaustion characterization (whole BAL P=AC class)

Use Lemma PM notation [imported]. Fix `P=AC`, `p=2`.

**Lemma BAL-PAC-EXH (P=AC BAL alphabet exhaustion).** [proved] Let `S` be a circular word of length `h>=2` over `{A,C,G,T}` with run word `P=AC` and BAL condition `delta_A=delta_C=0`. Then `h` is even, `f_A=f_C=h/2`, `f_G=f_T=0`, and `S` is A/C-only. Moreover for every such A/C-only circular word, `f_AA=f_CC=:t` and `f_AC=f_CA=h/2-t` for some integer `0 <= t <= h/2-1` (with `t=0` iff `S` is a pure alternation rotation of `(AC)^{h/2}`).

*Proof.* For `P=AC`, `n_A=n_C=1`, `n_G=n_T=0`. The BAL conditions are `0 = delta_A = p*f_A - n_A*h = 2*f_A-h` and `0 = delta_C = 2*f_C-h`, hence `f_A=f_C=h/2` and `h` is even. Since `f_A+f_C+f_G+f_T=h`, we get `f_G+f_T=0`; with nonnegative integer counts this forces `f_G=f_T=0`. Thus `S` is over `{A,C}` only.

For an A/C-only circular word, every position is A or C, so `f_A = f_AA + f_AC = f_AA + f_CA = h/2` and `f_C = f_CC + f_CA = f_CC + f_AC = h/2`, which implies `f_AA=f_CC=:t` and `f_AC=f_CA=h/2-t`. The partition `f_AA+f_AC+f_CA+f_CC=h` gives `2t + 2(h/2-t)=h`. Integer nonnegativity gives `0<=t<=h/2`; `t=h/2` is impossible for a circular word (it would force all A or all C but then f_A=h or 0), so `t<=h/2-1 = w-1` for `h=2w`. Finally `t=0` iff no AA/CC occurs iff every A is followed by C and every C by A iff `S` is a rotation of `(AC)^w`. QED.

**Consequence (scope of the BAL P=AC gap).** [proved] There is no non-A/C-only balanced-letter family for `P=AC`. Therefore the "non-BAL-AC balanced family" gap named by boundary31 is fail-closed for `P=AC`: the whole BAL P=AC class is exactly the A/C-only circular balanced class characterized by `(h=2w, t, f_AA=f_CC=t, f_AC=f_CA=w-t)`. The placement of the `t` AA/CC defects is arbitrary subject to these counts (the S_{w,t} witness is one placement); placement-independent bounds (Lemma PI / universal absent-pair spatial bound) apply to the whole class.

## 3. Singleton CA setup

Fix `rho = 3307/3136`, `R = 59/56`, `c_B = 1/52500`, `ln8192 := ln(8192)`, `p = 2`, `L >= 3` (so `m = p*floor((L-1)/p) >= 2`; the degenerate `L=2,m=0` case is outside the route-D meter domain). The singleton channel constant is `V2({CA}) = rho^2 = 1.1120294319098811...` (singleton-pair finite channel evaluation; verifier block A).

For any whole-class BAL P=AC word (Lemma BAL-PAC-EXH), `f_CA=w-t=h/2-t`, `n_CA=1`, `delta_CA = p*f_CA - n_CA*h = -2t != 0` for `t>=1`. Route A does **not** apply (`n_CA != 0`). Route D applies (Lemma PM(6), J=1, delta_CA != 0), subject to the spatial condition and the PM(6) margin hypothesis.

## 4. Explicit spatial-variance control (CA)

**Lemma CA-SV (singleton CA spatial control on A/C-only words).** [proved] Let `S` be any circular word over `{A,C}` and let `m>=1`. For every window start `s`,

`cnt_CA(s,m) - cnt_AC(s,m) = 1_{S[s]=='C'} - 1_{S[s+m]=='C'} in {-1,0,1}`,

and

`cnt_CA(s,m) = (m - cnt_{AA+CC}(s,m) + d_C(s,m))/2`, where `d_C(s,m) := cnt_CA(s,m)-cnt_AC(s,m)`.

Consequently, with `D(s) := cnt_{AA+CC}(s,m)/m - f_{AA+CC}/h`,

`V_CA = V_{AA+CC}/4 - E_s[D(s)*d_C(s)]/(2m) + E_s[d_C(s)^2]/(4m^2) <= (sqrt(V_{AA+CC})/2 + 1/(2m))^2`.

*Proof.* For an A/C-only window, write `y_i := 1_{s_i=='C'}`. Then `1_{CA}(i)=y_i(1-y_{i+1})`, `1_{AC}(i)=(1-y_i)y_{i+1}`, so their difference telescopes to `y_0-y_m in {-1,0,1}`. The rest is identical to Lemma AC-SV in [bal-pairmeter-boundary31-506.md](bal-pairmeter-boundary31-506.md), with `CA,d_C` in place of `AC,d` and the same A/C-only partition `cnt_AC+cnt_CA=m-cnt_{AA+CC}`. QED.

**Corollary CA-SV-BAL (whole-class automatic spatial condition).** [proved] On every BAL P=AC word with `h=2w>=4`, `m>=2`, `t=f_AA>=1`,

`V_{AA+CC} <= 4t^2/(h*m)`, `V_CA <= (t/sqrt(h*m) + 1/(2m))^2`, and therefore `m*V_CA <= (t/sqrt(h) + 1/(2*sqrt(m)))^2 <= 4t^2 = delta_CA^2`.

*Proof.* Same as Corollary AC-SV-BAL in boundary31: the first inequality is the universal absent-pair spatial bound (Lemma PM(5) / Lemma PI, [imported]) for `Q={AA,CC}` with `f_Q=2t`; the second substitutes into Lemma CA-SV; the third uses `t/sqrt(h)+1/(2*sqrt(m)) <= (t+0.5)/sqrt(2) <= 2t` for `t>=1`. QED.

## 5. Exact boundary

Define the route-D residual budget and singleton-CA coefficients

`D_D(h,L,p) := c_B*h^4/(L*ln8192) - 9*h^3/(2*m)`,

`A_CA(h,m) := 27*rho^2*h^4/(2*m) + 9*h^4/(8*m^2)`,

`B_CA(h,m) := (R^2+1)*h^2 + 9*h^4/(2*m*sqrt(h*m))`.

The route-D variance bound is `Var(Z_CA | S) <= 3*rho^2/m + V_CA <= 3*rho^2/m + t^2/(h*m) + t/(m*sqrt(h*m)) + 1/(4*m^2)`, the per-position range bound is `R^2+1`, and the precision target is `|delta_CA|/(3*h^2) = 2*t/(3*h^2)`. The Lemma-CMB route-D sufficient count is within budget `c_B*h^4/L` iff

`D_D(h,L,p) >= A_CA(h,m)/t^2 + B_CA(h,m)/t`.

(Algebra: identical to Proposition AC-ROUTE-D-BOUND in boundary31 with CA in place of AC.)

**Proposition CA-ROUTE-D-BOUND (exact singleton-CA route-D Bernstein boundary on the whole BAL P=AC class).** [proved algebra + finite arithmetic] Let `S` be any BAL P=AC word, `h=2w`, `t=f_AA=f_CC>=1`, `L>=3`, `p=2`, `m>=2`.

1. *All-t floor obstruction.* If `D_D(h,L,p) <= 0` (equivalently `h <= H_D(L,p) := 9*L*ln8192/(2*m*c_B) = H_floor(L,p)/4`), then no `t>=1` satisfies this Lemma-CMB route-D singleton-CA certificate.

2. *Exact certified boundary.* If `D_D(h,L,p) > 0`, this Lemma-CMB route-D singleton-CA certificate holds iff

   `D_D*t^2 - B_CA(h,m)*t - A_CA(h,m) >= 0`,

   equivalently

   `t >= t_star_CA(h,L,p) := ceil((B_CA(h,m) + sqrt(B_CA(h,m)^2 + 4*A_CA(h,m)*D_D(h,L,p))) / (2*D_D(h,L,p)))`.

   The positive real root is unique.

3. *Symmetry / identity with AC.* The coefficients are identical to boundary31's `A_AC,B_AC,t_star_AC` (same `rho,R,c_B,L,m,h` and same explicit V bound). Thus `t_star_CA=t_star_AC` as certificate boundaries; the certified channel is different (`CA`, `n_CA=1`, `delta_CA=-2t`) and the CA telescoping identity uses `1_{s==C}-1_{s+m==C}`.

4. *Sharpness on witness scales.* For `L=1000, p=2, m=998`:

   - `h = 10^7` (`h>H_D`, `D_D>0`): `t_star_CA = 3022`; `t=3021` fails and `t=3022` passes this exact Bernstein inequality (boundary-tight for this certificate form).
   - `h = 2*H_floor = 17,064,756` (integerized): `t_star_CA = 2862`.
   - `h = 2,133,096` (just above `H_D`): `t_star_CA = 64,492,651`, which exceeds `w-1 = 1,066,547`; hence no BAL P=AC singleton-CA route-D certificate of this form exists just above the route-D floor at this `L`.

*Proof.* (1),(2) are the same quadratic rearrangement as boundary31 after substituting Lemma CA-SV. (3) is coefficient identity. (4) is finite arithmetic (verifier block C). QED.

## 6. Corollary (exact singleton-CA-route-D-certified whole BAL P=AC class)

**Corollary CA-ROUTE-D-CERT.** [proved by Proposition CA-ROUTE-D-BOUND + Lemma BAL-PAC-EXH + Corollary CA-SV-BAL] For fixed `L>=3, p=2` and any BAL P=AC word `S` with `h=2w > H_D(L,p)` and `t=f_AA=f_CC>=1`, the singleton CA Lemma-CMB route-D Bernstein certificate (with the explicit Lemma CA-SV spatial control) is certified within budget `c_B*h^4/L` iff `t >= t_star_CA(h,L,p)`. Therefore the exact certified subclass for this certificate form is

`{ S BAL, P=AC : h=2w>H_D(L,p), t=f_AA>=1, t>=t_star_CA(2w,L,p) }`;

it is empty when the floor fails or when `t_star_CA(2w,L,p) > w-1`. The same boundary applies by A<->C symmetry to AC (boundary31), but CA is here certified explicitly.

## 7. What this does not show

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No claim that the V_CA upper bound is tight; a sharper V_CA control could lower `t_star_CA`.
- No claim that CA singleton route-D is stronger or weaker than AA route-D as a true statistic, only as this explicit Bernstein certificate.
- No claim that route A applies to CA (it does not: `n_CA=1`).
- No claim for `L=2` (degenerate `m=0` outside route-D meter domain).
- No direct `h`-recovery without the PM(6) winding-count/`C,p` contract.
- No claim about larger alphabets beyond the P=AC alphabet-exhaustion consequence, or about BAL families with different run word `P`.
- No claim that other mixed-pair channels (e.g. {AA,AC}) are certified.
- No Lean proof.

## 8. Verifier

[verify_506_bal_pairmeter_boundary32.py](verify_506_bal_pairmeter_boundary32.py) (stdlib, `python3 -I`). It checks: [A] constants and finite singleton `V2({CA})`/`V2({AC})`/`V2({AA})`/`V2({CC})` evaluation; [B] P=AC alphabet-exhaustion/count identities, BAL-AC family identities, route-A non-applicability (`n_CA!=0`), CA telescoping identity, partition, explicit V_CA bound and automatic spatial condition on sampled parameters; [C] exact boundary arithmetic (floor obstruction, quadratic root, boundary-tight witness `3021/3022`, `2*H_floor` and just-above-floor emptiness) for CA; [D] quadratic/original Bernstein inequality equivalence (using the stated V_CA bound) plus monotone tail; [L] local links and the no-closure marker. `--mutate` makes one block fail and exits 1.

## 9. Ledger

- Question: give one explicit certified BAL subclass/family or sharp obstruction, explicit, for the BAL pair meter in XREP-RM / BL-balanced residual (#506 M2), closing the boundary31-named "non-BAL-AC balanced family" gap for P=AC and giving the explicit singleton CA route-D boundary.
- Result: for P=AC, BAL (`delta_A=delta_C=0`) forces `f_A=h/2,f_C=h/2,f_G=f_T=0` (alphabet exhaustion), so the whole BAL P=AC class is A/C-only with `f_AA=f_CC=t`, `f_AC=f_CA=h/2-t`, `t>=0`; there is no non-A/C-only BAL P=AC family. On this whole class, singleton CA has telescoping control `cnt_CA-cnt_AC = 1_{s==C}-1_{s+m==C}` giving `V_CA <= (sqrt(V_{AA+CC})/2 + 1/(2m))^2 <= (t/sqrt(h*m)+1/(2m))^2`, making the route-D spatial condition automatic. The Lemma-CMB route-D Bernstein boundary is: obstructed for all `t` when `h <= H_D = H_floor/4`; otherwise certified iff `t >= t_star_CA(h,L,p) = ceil((B_CA + sqrt(B_CA^2 + 4*A_CA*D_D))/(2*D_D))`, with the same coefficients as AC boundary31. At `L=1000,p=2`: `h=10^7` is boundary-tight at `3022` (`3021` fails), `h=17,064,756` gives `2862`, `h=2,133,096` is empty (`64,492,651 > 1,066,547`).
- Epistemic class: proved algebraic identity/bound/equivalence/characterization and finite numerical instantiation.
- Assumptions: scope lock of #506 M2; imported Lemma PM/CMB/Lemma PI.
- Evidence: this note, `python3 -I docs/research/verify_506_bal_pairmeter_boundary32.py`.
- Failed approaches: none (identity/boundary/characterization note; no closure attempted).
- Recommended next packet: a tighter singleton-CA/AC V_CA control using the actual BAL P=AC window structure (exact V_{AA+CC} for the class) with an explicit comparison to the AA route-D boundary; or an exact boundary for a mixed-pair channel (e.g. {AA,AC}) on the whole BAL P=AC class with explicit constants.
