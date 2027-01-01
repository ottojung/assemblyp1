# BAL pair-meter boundary 31: singleton AC common-pair route-D exact Bernstein boundary on BAL-AC (#506 M2, epsilon=1/20)

**Status.** Exact small checked step (sharp obstruction/certification boundary for one explicit certificate form, singleton common-pair route-D channel, with explicit spatial-variance control). No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of common length L, the estimator receives neither h nor B, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. Only the M2 BAL pair-meter budget question below is in scope.

"BAL" here means the balanced-letter dominant-run single-letter-obstructed family in the XREP-RM sense ([bal-meter-506.md](bal-meter-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)): `P=AC`, `p=2`, `delta_A=delta_C=0`.

## 0. Question

[bal-pairmeter-boundary30-506.md](bal-pairmeter-boundary30-506.md) gives the exact Lemma-CMB route-D Bernstein boundary for the combined common-pair channel `AC+CA` on BAL-AC and names a remaining gap: "No claim that the AC or CA singleton common-pair route-D boundary has the same clean spatial identity (it does not follow from Lemma AC-CA-SV alone)." This note closes that named singleton-gap for the explicit BAL-AC family by giving an explicit spatial-variance control for the singleton `AC` pair (and symmetrically `CA`) and the resulting exact Lemma-CMB route-D Bernstein boundary. This is a conservative certified subclass / obstruction boundary for this certificate form, not a closure of BAL.

## 1. Sources

- [bal-pairmeter-boundary30-506.md](bal-pairmeter-boundary30-506.md) (AC+CA combined route-D; named singleton gap).
- [bal-pairmeter-boundary29-506.md](bal-pairmeter-boundary29-506.md) (AA+CC route-D exact boundary).
- [bal-pairmeter-routeD-exact-boundary-506.md](bal-pairmeter-routeD-exact-boundary-506.md) (single-AA route-D exact boundary).
- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) (Lemma CMB / combined budget).
- [bal-meter-506.md](bal-meter-506.md) (Lemma PM, BAL witness).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock).

## 2. Setup

Use Lemma PM/CMB notation [imported]. Fix `rho = 3307/3136`, `R = 59/56`, `c_B = 1/52500`, `ln8192 := ln(8192)`, `p = 2`, `L >= 3` (so `m = p*floor((L-1)/p) >= 2`; the degenerate `L=2,m=0` case is outside the route-D meter domain because Lemma PM divides by `m`). The singleton channel constant is `V2({AC}) = rho^2 = 1.1120294319098811...` (singleton-pair finite channel evaluation; verifier block A).

For the BAL-AC word `S_{w,t}=A^{t+1}C^{t+1}(AC)^{w-t-1}` (`w>=2`, `1<=t<=w-1`, `h=2w`) [imported], only letters `A,C` appear. The pair counts are `f_AC=f_CA=w-t=h/2-t`, `n_AC=n_CA=1`, `f_AA=f_CC=t`, `n_AA=n_CC=0`. Therefore for `Q={AC}`:

- `f_Q = w-t`, `n_Q = 1`, `delta_Q = p*f_Q - n_Q*h = 2*(h/2-t) - h = -2t != 0`.
- Route A does **not** apply (`n_Q != 0`).
- Route D applies (Lemma PM(6), J=1, delta_Q != 0), subject to the spatial condition `m*V_AC <= delta_Q^2 = 4t^2` and the PM(6) margin hypothesis.

This is the same route classification as AC+CA (common pair, route-D-only), but singleton rather than combined.

## 3. Explicit spatial-variance control

**Lemma AC-SV (singleton AC spatial control on A/C-only words).** [proved] Let `S` be any circular word over `{A,C}` and let `m>=1`. For every window start `s`,

`cnt_AC(s,m) - cnt_CA(s,m) = 1_{S[s]=='A'} - 1_{S[s+m]=='A'} in {-1,0,1}`,

and

`cnt_AC(s,m) = (m - cnt_{AA+CC}(s,m) + d(s,m))/2`, where `d(s,m) := cnt_AC(s,m)-cnt_CA(s,m)`.

Consequently, with `D(s) := cnt_{AA+CC}(s,m)/m - f_{AA+CC}/h`,

`V_AC = V_{AA+CC}/4 - E_s[D(s)*d(s)]/(2m) + E_s[d(s)^2]/(4m^2) <= (sqrt(V_{AA+CC})/2 + 1/(2m))^2`.

*Proof.* For an A/C-only window of `m` pair positions and `m+1` symbols `s_0,...,s_m`, write `x_i := 1_{s_i=='A'}`. Then `1_{AC}(i)=x_i(1-x_{i+1})`, `1_{CA}(i)=(1-x_i)x_{i+1}`, so their difference is `x_i-x_{i+1}` and telescopes to `x_0-x_m in {-1,0,1}`. Since every pair is AA,AC,CA, or CC, `cnt_AC+cnt_CA = m-cnt_{AA+CC}`, which gives the displayed formula for `cnt_AC`. Taking means gives `f_AC/h = 1/2 - f_{AA+CC}/(2h)`, hence `cnt_AC(s,m)/m - f_AC/h = -D(s)/2 + d(s)/(2m)`. Squaring and averaging gives the identity for `V_AC`. Finally `|d(s)|<=1` and Cauchy--Schwarz (`E_s[D*d] <= sqrt(V_{AA+CC}*E_s[d^2]) <= sqrt(V_{AA+CC})`) give the upper bound. QED.

**Corollary AC-SV-BAL (BAL-AC automatic spatial condition).** [proved] On every BAL-AC word `S_{w,t}` with `h=2w>=4`, `m>=2`, `t>=1`,

`V_{AA+CC} <= 4t^2/(h*m)`, `V_AC <= (t/sqrt(h*m) + 1/(2m))^2`,

and therefore the route-D spatial condition holds automatically:

`m*V_AC <= (t/sqrt(h) + 1/(2*sqrt(m)))^2 <= 4t^2 = delta_AC^2`.

*Proof.* The first bound is the universal absent-pair spatial bound (Lemma PM(5) / Lemma PI, [imported]) for `Q={AA,CC}` with `f_Q=2t`. The second substitutes it into Lemma AC-SV. For the last inequality, `t/sqrt(h) + 1/(2*sqrt(m)) <= t/sqrt(2) + 1/(2*sqrt(2)) = (t+0.5)/sqrt(2) <= 2t` for `t>=1`. QED.

The same bounds hold for `CA` by A<->C symmetry of the BAL-AC family (or by the same telescoping identity with sign reversed).

## 4. Exact boundary

Define the route-D residual budget and singleton-AC coefficients

`D_D(h,L,p) := c_B*h^4/(L*ln8192) - 9*h^3/(2*m)` (same as AA route-D),

`A_AC(h,m) := 27*rho^2*h^4/(2*m) + 9*h^4/(8*m^2)`,

`B_AC(h,m) := (R^2+1)*h^2 + 9*h^4/(2*m*sqrt(h*m))`.

The route-D variance bound is `Var(Z_AC | S) <= 3*rho^2/m + V_AC <= 3*rho^2/m + t^2/(h*m) + t/(m*sqrt(h*m)) + 1/(4*m^2)`, the per-position range bound is `R^2+1`, and the precision target is `|delta_AC|/(3*h^2) = 2*t/(3*h^2)`. The Lemma-CMB route-D sufficient count is within budget `c_B*h^4/L` iff

`D_D(h,L,p) >= A_AC(h,m)/t^2 + B_AC(h,m)/t`.

(Algebra: `eps=2t/(3h^2)`, `eps^2=4t^2/(9h^4)`, Bernstein gives `c_B*h^4/L >= ln8192*(2*Var/eps^2 + 2*(R^2+1)/(3*eps)) = ln8192*(27*rho^2*h^4/(2*m*t^2) + 9*h^4*V_AC/(2*t^2) + (R^2+1)*h^2/t)`; substituting the Lemma AC-SV upper bound for `V_AC` gives `9*h^4*V_AC/(2*t^2) <= 9*h^3/(2*m) + 9*h^4/(2*t*m*sqrt(h*m)) + 9*h^4/(8*t^2*m^2)`, which rearranges to the displayed inequality.)

**Proposition AC-ROUTE-D-BOUND (exact singleton-AC route-D Bernstein boundary on BAL-AC, explicit V_AC control).** [proved algebra + finite arithmetic] Let `S_{w,t}` be BAL-AC, `h=2w`, `L>=3`, `p=2`, `m>=2`.

1. *All-t floor obstruction.* If `D_D(h,L,p) <= 0` (equivalently `h <= H_D(L,p) := 9*L*ln8192/(2*m*c_B) = H_floor(L,p)/4`), then no `t>=1` satisfies this Lemma-CMB route-D singleton-AC certificate.

2. *Exact certified boundary.* If `D_D(h,L,p) > 0`, this Lemma-CMB route-D singleton-AC certificate holds iff

   `D_D*t^2 - B_AC(h,m)*t - A_AC(h,m) >= 0`,

   equivalently

   `t >= t_star_AC(h,L,p) := ceil((B_AC(h,m) + sqrt(B_AC(h,m)^2 + 4*A_AC(h,m)*D_D(h,L,p))) / (2*D_D(h,L,p)))`.

   The positive real root is unique.

3. *Conservative relative to AA route-D.* The coefficients satisfy `A_AC >= A_D^{AA} = 27*rho^2*h^4/(2*m)` and `B_AC >= B_D^{AA} = (R^2+1)*h^2`, with the extra terms coming only from the explicit `d(s,m)/(2m)` boundary-crossing control in Lemma AC-SV. Therefore this singleton-AC certificate is sufficient but (on this bound) no easier than the AA route-D certificate; the gap is the looseness of the V_AC control, not a proved obstruction for AC itself.

4. *Sharpness on witness scales.* For `L=1000, p=2, m=998`:

   - `h = 10^7` (`h>H_D`, `D_D>0`): `t_star_AC = 3022`; `t=3021` fails and `t=3022` passes this exact Bernstein inequality (boundary-tight for this certificate form).
   - `h = 2*H_floor = 17,064,756` (integerized): `t_star_AC = 2862`.
   - `h = 2,133,096` (just above `H_D`): `t_star_AC = 64,492,651`, which exceeds `w-1 = 1,066,547`; hence no BAL-AC singleton-AC route-D certificate of this form exists just above the route-D floor at this `L`.

*Proof.* (1),(2) are the same quadratic rearrangement as boundary29/30 after substituting Lemma AC-SV. (3) is coefficient comparison. (4) is finite arithmetic (verifier block C). QED.

## 5. Corollary (exact singleton-AC-route-D-certified BAL-AC subclass)

**Corollary AC-ROUTE-D-CERT.** [proved by Proposition AC-ROUTE-D-BOUND + Corollary AC-SV-BAL] For fixed `L>=3, p=2` and any BAL-AC word `S_{w,t}` with `h=2w > H_D(L,p)`, the singleton AC Lemma-CMB route-D Bernstein certificate (with the explicit Lemma AC-SV spatial control) is certified within budget `c_B*h^4/L` iff `t >= t_star_AC(h,L,p)`. Therefore the exact certified subclass for this certificate form is

`{ S_{w,t} : w>=2, 1<=t<=w-1, 2w>H_D(L,p), t>=t_star_AC(2w,L,p) }`;

it is empty when the floor fails or when `t_star_AC(2w,L,p) > w-1`. The same statement holds for `CA` by A<->C symmetry.

## 6. What this does not show

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No claim that this V_AC upper bound is tight; a sharper V_AC control could lower `t_star_AC`.
- No claim that AC singleton route-D is stronger or weaker than AA route-D as a true statistic, only as this explicit Bernstein certificate.
- No claim that route A applies to AC (it does not: `n_AC=1`).
- No direct `h`-recovery without the PM(6) winding-count/`C,p` contract.
- No claim about larger alphabets, non-BAL-AC balanced families, or a different statistic below the route-D floor.
- No Lean proof.

## 7. Verifier

[verify_506_bal_pairmeter_boundary31.py](verify_506_bal_pairmeter_boundary31.py) (stdlib, `python3 -I`). It checks: [A] constants and finite singleton `V2({AC})` / `V2({CA})` evaluation; [B] BAL-AC family identities, route-A non-applicability (`n_AC!=0`), telescoping identity `cnt_AC-cnt_CA in {-1,0,1}`, partition, explicit V_AC bound and automatic spatial condition on sampled parameters; [C] exact boundary arithmetic (floor obstruction, quadratic root, boundary-tight witness `3021/3022`, `2*H_floor` and just-above-floor emptiness) and coefficient comparison with AA route-D; [D] quadratic/original Bernstein inequality equivalence (using the stated V_AC bound) plus monotone tail; [L] local links and the no-closure marker. `--mutate` makes one block fail and exits 1.

## 8. Ledger

- Question: give one explicit certified BAL subclass/family or sharp obstruction, explicit, for the BAL pair meter in XREP-RM / BL-balanced residual (#506 M2), for the singleton common-pair AC route-D gap named by boundary30 (needs explicit V_AC control).
- Result: on BAL-AC (and any A/C-only word), the telescoping identity `cnt_AC-cnt_CA = 1_{s==A}-1_{s+m==A}` gives explicit control `V_AC <= (sqrt(V_{AA+CC})/2 + 1/(2m))^2 <= (t/sqrt(h*m)+1/(2m))^2`, making the route-D spatial condition automatic (`m*V_AC <= 4t^2`). The resulting Lemma-CMB route-D Bernstein boundary is: obstructed for all `t` when `h <= H_D = H_floor/4`; otherwise certified iff `t >= t_star_AC(h,L,p) = ceil((B_AC + sqrt(B_AC^2 + 4*A_AC*D_D))/(2*D_D))`, with `D_D = c_B*h^4/(L*ln8192) - 9*h^3/(2*m)`, `A_AC = 27*rho^2*h^4/(2*m) + 9*h^4/(8*m^2)`, `B_AC = (R^2+1)*h^2 + 9*h^4/(2*m*sqrt(h*m))`. At `L=1000,p=2`: `h=10^7` is boundary-tight at `3022` (`3021` fails), `h=17,064,756` gives `2862`, `h=2,133,096` is empty (`64,492,651 > 1,066,547`). CA is symmetric.
- Epistemic class: proved algebraic identity/bound/equivalence and finite numerical instantiation.
- Assumptions: scope lock of #506 M2; imported Lemma PM/CMB/BAL-AC/Lemma PI.
- Evidence: this note, `python3 -I docs/research/verify_506_bal_pairmeter_boundary31.py`.
- Failed approaches: none (identity/boundary note; no closure attempted).
- Recommended next packet: a tighter singleton-AC V_AC control (e.g. using the actual BAL-AC window structure rather than Cauchy--Schwarz on the boundary-crossing term) with an explicit comparison to AA route-D; or an exact boundary for a genuinely different non-BAL-AC balanced family/channel with explicit constants.
