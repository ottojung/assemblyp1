# BAL-AC pair meter: exact route-D Bernstein boundary (#506 M2, epsilon=1/20)

**Status.** Exact small checked step (sharp obstruction/certification boundary
for one explicit family, route D). No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive
circular singleton own-length L-spectrum fibre truths of unknown length
`h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of
common length L, estimator receives neither h nor B, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output.
Only the M2 BAL pair-meter budget question below is in scope.

"BAL" here means the balanced-letter dominant-run single-letter-obstructed
family in the XREP-RM sense
([bal-meter-506.md](bal-meter-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)):
`P=AC`, `p=2`, `delta_A=delta_C=0`.

## 0. Question

The merged `bal-pairmeter-aa-exact-boundary-506.md` gives the exact
Lemma-CMB boundary for the route-A (absent-pair) certificate of the
singleton `AA` pair on the BAL-AC family, with precision target
`f_AA/(3h^2)=t/(3h^2)` and recovery of `h` directly. The same pair `AA`
also carries a nonzero J=1 delta `delta_AA = 2t != 0`, so Lemma PM(6) route
D applies to it with the looser precision target `|delta_AA|/(3h^2)=2t/(3h^2)`
and recovery of the winding count `w`. This note closes the corresponding
gap: it gives the exact Lemma-CMB route-D boundary for the `AA` pair on
BAL-AC as an explicit quadratic in `t`, together with the floor obstruction,
the boundary-tight witness, and the certified subclass. This is a sharper
parameterization of the same pair, not a closure of BAL.

## 1. Sources

- Merged `bal-pairmeter-aa-exact-boundary-506.md` (exact-boundary method).
- Merged `bal-pairmeter-certified-subclass-506.md` (BAL-AC family).
- [bal-meter-506.md](bal-meter-506.md) (Lemma PM, especially PM(5),(6), BAL witness).
- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) (route-D
  candidate comparison on the BAL witness).
- [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) (BAL
  witness, XREP-RM).
- [xreprm-remaining-506.md](xreprm-remaining-506.md) (residual).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock).

## 2. Setup

Use Lemma PM/CMB notation [imported]. Fix
`rho = 3307/3136`, `R = 59/56`, `c_B = 1/52500`, `ln8192 = ln(8192)`,
`p = 2`, `L >= 2`, `m = p*floor((L-1)/p)`, and the route-A floor
`H_floor(L,p) := 18*ln8192 * L / (m*c_B)`.

For the BAL-AC word `S_{w,t}=A^{t+1}C^{t+1}(AC)^{w-t-1}` (`w>=2`,
`1<=t<=w-1`, `h=2w`) [imported], the pair `AA` is absent from the run word
`P=AC`, so `n_AA = 0`, and its counts are `f_AA = t`, `delta_AA = 2t != 0`.
Route A applies (absent pair) and route D applies (J=1, delta != 0, p=2 <= h/4
for h large).

Because `AA` is absent, the universal spatial bound (Lemma PM(5)) gives
`V_AA <= f_AA^2/(h*m) = t^2/(h*m)`; hence the route-D spatial condition
`m*V_AA <= delta_AA^2` becomes `t^2/h <= 4*t^2`, i.e. `h >= 1/4`, which
holds for every `h >= L >= 2`. So the spatial condition is automatic on this
family.

The route-D variance bound is `Var(Z_AA | S) <= 3*rho^2/m + t^2/(h*m)`,
the per-position range bound is `R^2+1`, and the precision target is
`|delta_AA|/(3*h^2) = 2*t/(3*h^2)`. Define the route-D residual budget and
quadratic coefficients:

`D_D(h,L,p) := c_B*h^4/(L*ln8192) - (9/2)*h^3/m`,

`A_D(h,m) := (27/2)*rho^2*h^4/m`,

`B_D(h) := (R^2+1)*h^2`.

The Lemma-CMB route-D sufficient count is within budget `c_B*h^4/L` iff

`D_D(h,L,p) >= A_D(h,m)/t^2 + B_D(h)/t`.

## 3. Exact boundary

**Proposition ROUTE-D-BOUND (exact route-D Bernstein boundary on BAL-AC).**
Let `S_{w,t}` be BAL-AC, `h=2w`, `L>=2`, `p=2`.

1. *All-t floor obstruction.* If `D_D(h,L,p) <= 0` (equivalently
   `h <= H_D(L,p) := 9*L*ln8192/(2*m*c_B) = H_floor(L,p)/4`), then no
   `t>=1` satisfies the Lemma-CMB route-D certificate.

2. *Exact certified boundary.* If `D_D(h,L,p) > 0`, the Lemma-CMB route-D
   certificate holds iff `D_D*t^2 - B_D(h)*t - A_D(h,m) >= 0`, equivalently
   `t >= t_star_D(h,L,p) := ceil((B_D(h) + sqrt(B_D(h)^2 + 4*A_D(h,m)*D_D(h,L,p))) / (2*D_D(h,L,p)))`.
   The positive real root is unique.

3. *Monotone obstruction side.* For fixed `L,p` and fixed `t`, failure at `h`
   with `D_D<=0` is the floor obstruction; for fixed `h` with `D_D>0`, the
   feasible set is an upper tail `{t_star_D, ..., w-1}`.

4. *Sharpness on the standard witness scale.* For `L=1000,p=2,m=998`,
   `h=10^7`, `t_star_D = 3008`; indeed `t=3007` fails and `t=3008` passes
   the exact Lemma-CMB route-D inequality. For `h = 2,133,096` (just above
   `H_D`), `t_star_D = 3,147,107`, which exceeds `w-1 = 1,066,547`; hence no
   BAL-AC route-D certificate exists just above the route-D floor at this `L`.

## 4. Corollary (exact certified BAL-AC route-D subclass)

For fixed `L>=2,p=2` and any BAL-AC word `S_{w,t}` with `h=2w > H_D(L,p)`,
the route-D Lemma-CMB Bernstein certificate is certified within budget
`c_B*h^4/L` iff `t >= t_star_D(h,L,p)`. The exact route-D-certified BAL-AC
subclass is `{S_{w,t} : w>=2, 1<=t<=w-1, 2w>H_D(L,p), t>=t_star_D(2w,L,p)}`;
it is empty when the floor fails or when `t_star_D(2w,L,p) > w-1`.

In particular, at `(h,L)=(10^7,1000)`, every BAL-AC word with
`w=5*10^6` and `t >= 3008` is certified by the route-D `AA` meter, a
strictly larger certified subclass than the route-A `AA` certificate
(`t >= 13927` at the same `(h,L)`).

## 5. Comparison with route A and with the BAL witness

- The route-A `AA` certificate uses precision `t/(3h^2)` and recovers `h`
  directly, with floor `H_floor = H_D*4` and threshold `13927` at
  `(10^7,1000)`. Route D uses the same pair but the looser precision
  `2t/(3h^2)` and recovers the winding count, cutting the floor by a factor
  of 4 and the threshold by a factor of about 4.6.
- The route-D certificate remains a Lemma-PM/Lemma-CMB Bernstein certificate
  for a pair indicator average. It does not change the status of the actual
  BAL witness (`h=5000,L=1000`): there `h << H_D`, so the floor obstruction
  still applies. This is consistent with
  [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md).
- Combining the `AA` and `CC` route-D channels or the combined `AA+CC`
  route-A channel is a separate packet; this note covers the single `AA`
  route-D channel only.

## 6. What this does not show

- No closure of BAL, no new XREP-RM branch, no change to `c_RM` or any open
  label.
- No claim that the route-D certificate is optimal among statistics.
- No claim about route D on common pairs, combined pairs, larger alphabets,
  or non-BAL-AC balanced families beyond the stated formula.
- No claim that the empty/nonempty boundary has been characterized for all
  `L`; only the displayed finite instantiations are checked.
- No Lean proof.

## 7. Verifier

[verify_506_bal_pairmeter_routeD_exact_boundary.py](verify_506_bal_pairmeter_routeD_exact_boundary.py)
(stdlib, `python3 -I`). It checks: [A] constants and `H_D`; [B] BAL-AC family
identities for reference parameters; [C] exact boundary arithmetic (floor
obstruction, quadratic root, boundary-tight witness `t=3007/3008`,
just-above-floor emptiness); [D] equivalence of the quadratic and original
inequality on sampled cases; [L] local links. `--mutate` makes one block fail
and exits 1.

## 8. Ledger

- Question: give one explicit certified BAL subclass/family or sharp
  obstruction, explicit, for the BAL pair meter in XREP-RM / BL-balanced
  residual (#506 M2).
- Result: for the BAL-AC family, the Lemma-CMB route-D (`AA`) certificate has
  an exact quadratic boundary: obstructed for all `t` when `h <= H_D`
  (`H_D = H_floor/4`); otherwise certified iff
  `t >= t_star_D(h,L,p)=ceil((B_D+sqrt(B_D^2+4*A_D*D_D))/(2*D_D))`.
  At `L=1000,p=2`, `h=10^7` this is boundary-tight at `t_star_D=3008`
  (`3007` fails), and just above the route-D floor (`h=2,133,096`) it is
  empty (`t_star_D > w-1`). The certified subclass is
  `{S_{w,t}: 2w>H_D, t>=t_star_D(2w,L,p)}`.
- Epistemic class: proved algebraic equivalence and finite numerical
  instantiation.
- Assumptions: scope lock of #506 M2; imported Lemma PM/CMB/BAL-AC.
- Evidence: this note, `python3 -I docs/research/verify_506_bal_pairmeter_routeD_exact_boundary.py`.
- Failed approaches: none (sharp boundary note; no closure attempted).
- Recommended next packet: a non-Bernstein or non-pair-indicator statistic for
  below-floor / small-signal BAL instances with an explicit budget comparison;
  or the combined route-D channel on BAL-AC.
