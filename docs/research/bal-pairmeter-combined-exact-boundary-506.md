# BAL pair-meter combined AA+CC: exact Bernstein boundary on BAL-AC (#506 M2, epsilon=1/20)

**Status.** Exact small checked step (sharp obstruction/certification boundary for
one explicit family). No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular
singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`,
branching permitted, n iid uniform-start oriented reads of common length L, the
estimator receives neither h nor B, target `N_A <= C N*(B,L,delta)` uniformly in
`B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1`
including preprocessing and output. Only the BAL (pair meter) residual inside
XREP-RM / BL-balanced is in scope.

"BAL" here means the balanced-letter dominant-run single-letter-obstructed family
in the XREP-RM sense
([bal-meter-506.md](bal-meter-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)):
`P=AC`, `p=2`, `delta_A=delta_C=0`.

## 0. Question

[bal-pairmeter-combined-certified-subclass-506.md](bal-pairmeter-combined-certified-subclass-506.md)
gives a certified BAL-AC subclass via the combined AA+CC route-A meter, with the
sufficient threshold `T_comb` obtained by a finite scan (e.g. `6967` at
`(h,L)=(10^7,1000)`), plus the leading-term/spatial/combinatorial obstructions.
The aa-exact-boundary note (merged packet, read from commit `f84601b2b`) gives
the analogous *exact* quadratic boundary for the *single*-AA certificate and shows
it is boundary-tight (`t_star = 13927` at `(10^7,1000)`). This note closes the
same gap for the *combined* certificate: it gives the exact Lemma-CMB AA+CC
boundary as an explicit quadratic in `t`, a boundary-tight witness, and shows the
combined certificate strictly enlarges the certified subclass relative to the
single-AA certificate. No M2 closure claim.

## 1. Sources

- [bal-pairmeter-combined-certified-subclass-506.md](bal-pairmeter-combined-certified-subclass-506.md)
  (BAL-AC family, combined certificate, `T_comb`, obstructions).
- bal-pairmeter-aa-exact-boundary-506.md (merged packet, read from commit
  `f84601b2b`; exact quadratic method).
- [bal-pairmeter-combined-placement-506.md](bal-pairmeter-combined-placement-506.md)
  (placement-independence of the combined certificate).
- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) (Lemma
  CMB).
- [bal-meter-506.md](bal-meter-506.md) (Lemma PM, BAL witness).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock).

## 2. Setup

Use Lemma PM/CMB notation [imported]. Fix `rho = 3307/3136`, `R = 59/56`,
`c_B = 1/52500`, `ln8192 := ln(8192)`, `p = 2`, `L >= 2`,
`m = p*floor((L-1)/p)`, and `H_floor(L,p) := 18*ln8192*L/(m*c_B)`. The
combined channel constant is `V2_combined := V2({AA,CC}) = 1.1130441254945858...`
(finite channel evaluation; see
[bal-pairmeter-combined-certified-subclass-506.md](bal-pairmeter-combined-certified-subclass-506.md)
block A).

For the BAL-AC word `S_{w,t}=A^{t+1}C^{t+1}(AC)^{w-t-1}` (`w>=2`,
`1<=t<=w-1`, `h=2w`) [imported], the combined absent-pair set is
`Q={AA,CC}` with total count `f_Q = 2t`, `|Q|=2`.

Define the residual budget and quadratic coefficients (combined case):

`D(h,L,p) := c_B*h^4/(L*ln8192) - 18*h^3/m`,

`A_comb(h,m) := 54*V2_combined*h^4/(4*m)`,

`B_comb(h) := (2*R^2+1)*h^2`.

The Lemma-CMB combined sufficient count is within budget `c_B*h^4/L` iff
CT(i)-(ii) hold iff (with positive denominators)

`D(h,L,p) >= A_comb(h,m)/t^2 + B_comb(h)/t`.

## 3. Exact boundary

**Proposition COMBINED-BOUND (exact combined AA+CC Bernstein boundary on
BAL-AC).** [proved algebra + finite arithmetic] Let `S_{w,t}` be BAL-AC,
`h=2w`, `L>=2`, `p=2`.

1. *All-t floor obstruction.* If `D(h,L,p) <= 0` (equivalently
   `h <= H_floor(L,p)`), then no `t>=1` satisfies the Lemma-CMB combined
   certificate; this is exactly the VFO obstruction on this family.

2. *Exact certified boundary.* If `D(h,L,p) > 0` (equivalently
   `h > H_floor(L,p)`), the Lemma-CMB combined certificate holds iff

   `D*t^2 - B_comb(h)*t - A_comb(h,m) >= 0`,

   equivalently

   `t >= t_star_comb(h,L,p) := ceil((B_comb(h) + sqrt(B_comb(h)^2 + 4*A_comb(h,m)*D(h,L,p))) / (2*D(h,L,p)))`.

   The positive real root is unique.

3. *Monotone obstruction side.* For fixed `L,p` and fixed `t`, failure at `h`
   with `D<=0` is the floor obstruction; for fixed `h` with `D>0`, the feasible
   set is an upper tail `{t_star_comb, ..., w-1}`.

4. *Sharpness on the witness scale.* For `L=1000, p=2, m=998`:

   - `h = 10^7` (`h>H_floor`, `D>0`): `t_star_comb = 6967`; indeed
     `t=6966` fails and `t=6967` passes the exact Lemma-CMB inequality, so the
     concrete witness of
     [bal-pairmeter-combined-certified-subclass-506.md](bal-pairmeter-combined-certified-subclass-506.md)
     is boundary-tight for the combined certificate (and matches the scan value
     `T_comb = 6967`).
   - `h = 2*H_floor` (integerized, `h = 17,064,756`): `t_star_comb = 3775`,
     strictly below the single-AA boundary `7546` at the same `h` (the combined
     certificate strictly enlarges the certified subclass).
   - `h = 8,532,378` (just above `H_floor`): `t_star_comb = 21,532,630`,
     which exceeds `w-1 = h/2 - 1`; hence no BAL-AC combined certificate exists
     just above the floor at this `L`.

*Proof.* (1) When `D<=0`, the right side `A_comb/t^2 + B_comb/t` is positive
for `t>=1`, so the inequality cannot hold; equivalence with `h<=H_floor` is the
same rearrangement as VFO. (2) For `D>0`, multiply
`D >= A_comb/t^2 + B_comb/t` by the positive `t^2` to get the equivalent
quadratic `D*t^2 - B_comb*t - A_comb >= 0`; since `A_comb>0` and `D>0`, the
quadratic has one negative and one positive real root, so the integer solutions
are exactly the upper tail from its ceiling. (3) is immediate from (1)-(2).
(4) is finite arithmetic (verifier block C). QED.

## 4. Corollary (exact combined-certified BAL-AC subclass)

**Corollary COMBINED-CERT.** [proved by Proposition COMBINED-BOUND] For fixed
`L>=2, p=2` and any BAL-AC word `S_{w,t}` with `h=2w > H_floor(L,p)`, the
combined AA+CC Lemma-CMB Bernstein certificate is certified within budget
`c_B*h^4/L` iff `t >= t_star_comb(h,L,p)`. Therefore the exact combined-certified
BAL-AC subclass is

`{ S_{w,t} : w>=2, 1<=t<=w-1, 2w>H_floor(L,p), t>=t_star_comb(2w,L,p) }`;

it is empty when the floor fails or when `t_star_comb(2w,L,p) > w-1`.

Because `t_star_comb(h,L,p) < t_star_AA(h,L,p)` for the displayed scales (e.g.
`6967 < 13927` at `(10^7,1000)`), the combined certificate strictly enlarges
the certified subclass relative to the single-AA certificate. The bound is
placement-independent: by
[bal-pairmeter-combined-placement-506.md](bal-pairmeter-combined-placement-506.md)
(Lemma PI) the certificate uses only `f_Q`, `h`, `L`, `m` and the universal
spatial bound, so the subclass and threshold apply to every BAL-AC word with the
stated counts.

*Proof.* Immediate from Proposition COMBINED-BOUND, Lemma BAL-AC, and Lemma PI.
QED.

## 5. What this does not show

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No claim that the combined Bernstein certificate is optimal among statistics;
  this is a boundary for the Lemma-CMB combined certificate form only.
- No claim about route D, larger alphabets, or non-BAL-AC balanced families.
- No claim that the empty/nonempty boundary above has been characterized for all
  `L`; only the displayed finite instantiations are checked.
- No Lean proof.

## 6. Verifier

[verify_506_bal_pairmeter_combined_exact_boundary.py](verify_506_bal_pairmeter_combined_exact_boundary.py)
(stdlib, `python3 -I`). It checks: [A] constants, `H_floor`, and the finite
`V2({AA,CC})` channel evaluation; [B] BAL-AC family identities; [C] exact
boundary arithmetic (floor obstruction, quadratic root, boundary-tight witness
`6966/6967`, `2*H_floor` comparison with the single-AA boundary, just-above-floor
emptiness, and agreement with the scan `T_comb`); [D] quadratic/original
equivalence on sampled cases and the monotone tail; [L] local links and the
no-closure marker. `--mutate` makes one block fail and exits 1.

## 7. Ledger

- Question: give one explicit certified BAL subclass/family or sharp obstruction,
  explicit, for the BAL pair meter in XREP-RM / BL-balanced residual (#506 M2),
  reconciling the combined-certified-subclass and aa-exact-boundary notes.
- Result: for the BAL-AC family, the Lemma-CMB combined AA+CC certificate has an
  exact quadratic boundary: obstructed for all `t` when `h <= H_floor`; otherwise
  certified iff `t >= t_star_comb(h,L,p) = ceil((B_comb + sqrt(B_comb^2 +
  4*A_comb*D))/(2*D))`. At `L=1000, p=2`: `h=10^7` is boundary-tight at
  `6967` (`6966` fails); `h=2*H_floor` gives `3775` (below the single-AA
  `7546`); `h=8,532,378` (just above floor) is empty (`t_star_comb > w-1`).
- Epistemic class: proved algebraic equivalence and finite numerical
  instantiation.
- Assumptions: scope lock of #506 M2; imported VFO/CT/CMB/BAL-AC/Lemma PI.
- Evidence: this note, `python3 -I docs/research/verify_506_bal_pairmeter_combined_exact_boundary.py`.
- Failed approaches: none (sharp boundary note; no closure attempted).
- Recommended next packet: a non-Bernstein or non-pair-indicator statistic for
  below-floor / small-signal BAL instances with an explicit budget comparison.
