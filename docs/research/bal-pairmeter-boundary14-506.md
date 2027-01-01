# BAL pair-meter boundary14: exact combined route-D AA+CC Bernstein boundary on BAL-AC (#506 M2, epsilon=1/20)

**Status.** Small exact checked boundary note (research note, not audited, not Lean-checked). No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive
circular singleton own-length L-spectrum fibre truths of unknown length
`h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of
common length L, the estimator receives neither h nor B, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output.
Only the M2 BAL pair-meter gap is in scope.

"BAL-AC" means the balanced-letter dominant-run single-letter-obstructed family
in the XREP-RM sense
([bal-meter-506.md](bal-meter-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)):
`P=AC`, `p=2`, `delta_A=delta_C=0`.

## 0. Question

HANDOVER priority 4 (BAL pair-meter followup): pick one concrete remaining BAL
pair-meter gap/boundary not yet certified on `origin/optimal-noisy`, and give an
exact certified subclass or a fail-closed obstruction with explicit
witness/constants.

The merged exact-boundary notes cover the single-AA route-A certificate
([bal-pairmeter-aa-exact-boundary-506.md](bal-pairmeter-aa-exact-boundary-506.md)),
the combined AA+CC route-A certificate
([bal-pairmeter-combined-exact-boundary-506.md](bal-pairmeter-combined-exact-boundary-506.md)),
and the single-AA route-D certificate
([bal-pairmeter-routeD-exact-boundary-506.md](bal-pairmeter-routeD-exact-boundary-506.md)).
The combined AA+CC route-D certificate is a remaining concrete gap: it uses the
same absent-pair set as the combined route-A certificate but the route-D
precision `|delta_Q|/(3*h^2)` (Lemma PM(6)), which is looser by factor `p=2`
for an absent-pair set (`delta_Q = p*f_Q - n_Q*h = 2*f_Q` when `n_Q=0`). This
note gives the exact Lemma-CMB route-D Bernstein boundary for `Q={AA,CC}` on
BAL-AC as an explicit quadratic in `t`, with a boundary-tight witness and an
explicit certified subclass. No M2 closure claim.

## 1. Sources

- [bal-meter-506.md](bal-meter-506.md) (Lemma PM; route A / route D; spatial
  bound `V_q <= f_q^2/(h*m)` for absent patterns).
- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) (Lemma CMB,
  `V2({AA,CC})`).
- [bal-pairmeter-combined-exact-boundary-506.md](bal-pairmeter-combined-exact-boundary-506.md)
  (combined route-A exact boundary).
- [bal-pairmeter-routeD-exact-boundary-506.md](bal-pairmeter-routeD-exact-boundary-506.md)
  (single-AA route-D exact boundary).
- [bal-pairmeter-aa-exact-boundary-506.md](bal-pairmeter-aa-exact-boundary-506.md)
  (single-AA route-A exact boundary).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock).

## 2. Setup

Use Lemma PM/CMB notation [imported]. Fix
`rho = 3307/3136`, `R = 59/56`, `c_B = 1/52500`, `ln8192 := ln(8192)`,
`p = 2`, `L >= 2`, `m = p*floor((L-1)/p)`. The combined channel constant is
`V2_combined := V2({AA,CC}) = 1.1130441254945858...` (finite channel evaluation,
recomputed by the verifier; same value as the combined route-A note).

For the BAL-AC word `S_{w,t}=A^{t+1}C^{t+1}(AC)^{w-t-1}` (`w>=2`,
`1<=t<=w-1`, `h=2w`) [imported], the combined absent-pair set is `Q={AA,CC}`
with
`n_Q = n_AA + n_CC = 0`,
`f_Q = f_AA + f_CC = 2t`,
`delta_Q = p*f_Q - n_Q*h = 4t != 0`,
`|Q|=2`, `Rrange = |Q|*R^2 + 1 = 2*R^2 + 1`.

Route-D applicability (Lemma PM(6) / CMB): `delta_Q != 0` and the spatial
condition is automatic because the universal absent-pair spatial bound gives
`V_Q <= f_Q^2/(h*m) = 4t^2/(h*m)`, hence `m*V_Q <= 4t^2 <= 16t^2 = delta_Q^2`
for every `h>=2`.

The route-D variance/range data are
`Var(Z_Q | S) <= 3*V2_combined/m + f_Q^2/(h*m) = 3*V2_combined/m + 4t^2/(h*m)`
and per-position range bound `Rrange = 2*R^2+1`. The precision target is
`|delta_Q|/(3*h^2) = 4t/(3*h^2)`.

Define the route-D combined residual budget and quadratic coefficients:

`D_Dcomb(h,L,p) := c_B*h^4/(L*ln8192) - (9/2)*h^3/m`,

`A_Dcomb(h,m) := 27*V2_combined*h^4/(8*m)`,

`B_Dcomb(h) := (2*R^2+1)*h^2/2`.

The floor is `H_D(L,p) := 9*L*ln8192/(2*m*c_B) = H_floor(L,p)/4`, the same as
the single-AA route-D floor (the absent-pair spatial ratio
`f_Q^2/delta_Q^2 = (2t)^2/(4t)^2 = 1/4` is unchanged by combining the two
absent AA/CC pairs).

The Lemma-CMB route-D sufficient count is

`Bpair_Dcomb(Q) = ceil(ln8192*(27*V2_combined*h^4/(8*m*t^2) + 9*h^3/(2*m) + (2*R^2+1)*h^2/(2*t)))`.

It is within budget `c_B*h^4/L` iff `D_Dcomb(h,L,p) >= A_Dcomb(h,m)/t^2 + B_Dcomb(h)/t`.

## 3. Exact boundary

**Proposition B14 (exact combined route-D Bernstein boundary on BAL-AC).**
[proved algebra + finite arithmetic]

Let `S_{w,t}` be BAL-AC, `h=2w`, `L>=2`, `p=2`.

1. *All-t floor obstruction.* If `D_Dcomb(h,L,p) <= 0` (equivalently
   `h <= H_D(L,p)`), then no `t>=1` satisfies the Lemma-CMB combined route-D
   certificate.

2. *Exact certified boundary.* If `D_Dcomb(h,L,p) > 0` (equivalently
   `h > H_D(L,p)`), the Lemma-CMB combined route-D certificate holds iff

   `D_Dcomb*t^2 - B_Dcomb(h)*t - A_Dcomb(h,m) >= 0`,

   equivalently

   `t >= t_star_Dcomb(h,L,p) := ceil((B_Dcomb(h) + sqrt(B_Dcomb(h)^2 + 4*A_Dcomb(h,m)*D_Dcomb(h,L,p))) / (2*D_Dcomb(h,L,p)))`.

   The positive real root is unique.

3. *Monotone obstruction side.* For fixed `L,p` and fixed `t`, failure at `h`
   with `D_Dcomb<=0` is the floor obstruction; for fixed `h` with `D_Dcomb>0`,
   the feasible set is an upper tail `{t_star_Dcomb, ..., w-1}`.

4. *Sharpness / comparison on displayed scales.* For `L=1000, p=2, m=998`:

   - `h = 10^7` (`h>H_D`, `D_Dcomb>0`): `t_star_Dcomb = 1505`; indeed
     `t=1504` fails and `t=1505` passes the exact Lemma-CMB route-D
     inequality. This is strictly below the single-AA route-D threshold
     `3008`, the combined route-A threshold `6967`, and the single-AA route-A
     threshold `13927` at the same `(h,L)`.
   - `h = 2,133,096` (just above `H_D = 2,133,094.467...`): `t_star_Dcomb =
     1,574,312`, which exceeds `w-1 = 1,066,547`; hence no BAL-AC combined
     route-D certificate exists just above the floor at this `L`.
   - `h = 4,266,188` (`2*H_D` rounded to even): `t_star_Dcomb = 1888`,
     which is feasible (`<= w-1 = 2,133,093`).

*Proof.* (1) When `D_Dcomb<=0`, the right side `A_Dcomb/t^2 + B_Dcomb/t` is
positive for `t>=1`, so the inequality cannot hold; equivalence with
`h<=H_D` is the same rearrangement as the route-D floor. (2) For `D_Dcomb>0`,
multiply `D_Dcomb >= A_Dcomb/t^2 + B_Dcomb/t` by the positive `t^2` to get the
equivalent quadratic `D_Dcomb*t^2 - B_Dcomb*t - A_Dcomb >= 0`; since
`A_Dcomb>0` and `D_Dcomb>0`, the quadratic has one negative and one positive
real root, so the integer solutions are exactly the upper tail from its
ceiling. (3) is immediate from (1)-(2). (4) is finite arithmetic (verifier
blocks C,D). QED.

## 4. Corollary (exact combined-route-D certified BAL-AC subclass)

**Corollary B14-CERT.** [proved by Proposition B14]

For fixed `L>=2, p=2` and any BAL-AC word `S_{w,t}` with `h=2w > H_D(L,p)`, the
combined AA+CC route-D Lemma-CMB Bernstein certificate is within budget
`c_B*h^4/L` iff `t >= t_star_Dcomb(h,L,p)`. Therefore the exact
combined-route-D certified BAL-AC subclass is

`{ S_{w,t} : w>=2, 1<=t<=w-1, 2w>H_D(L,p), t>=t_star_Dcomb(2w,L,p) }`;

it is empty when the floor fails or when `t_star_Dcomb(2w,L,p) > w-1`.

The bound is placement-independent in the same sense as the other BAL-AC
pair-meter certificates: the certificate uses only `f_Q`, `delta_Q`, `h`, `L`,
`m`, `V2(Q)`, and the universal absent-pair spatial bound.

## 5. What this does not show

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No claim that the combined route-D Bernstein certificate is optimal among
  statistics; this is a boundary for one Lemma-CMB certificate form only.
- No claim about common-pair route-D channels, larger alphabets, p>2, J>=2, or
  non-BAL-AC balanced families.
- No claim that the empty/nonempty boundary above has been characterized for
  all `L`; only the displayed finite instantiations are checked.
- No Lean proof.

## 6. Verifier and artifacts

- [verify_506_bal_pairmeter_boundary14.py](verify_506_bal_pairmeter_boundary14.py)

Run: `python3 -I docs/research/verify_506_bal_pairmeter_boundary14.py`
Expected: `OK: bal-pairmeter-boundary14 verifier passed (5 blocks)`

Checks:
- [A] constants, `H_floor`, `H_D=H_floor/4`, and finite recomputation of
  `V2({AA,CC})`.
- [B] BAL-AC family identities (`f_AA=f_CC=t`, `f_AC=f_CA=w-t`,
  `n_AA=n_CC=0`, `delta_Q=4t`) and automatic route-D spatial condition.
- [C] exact boundary arithmetic: floor obstruction, quadratic root,
  boundary-tight witness `1504/1505` at `h=10^7`, monotone tail,
  just-above-floor emptiness, `2*H_D` feasibility, and threshold comparison.
- [D] quadratic/original Bernstein inequality equivalence on sampled cases.
- [L] local link targets exist.

## 7. Ledger

**Question.** One concrete remaining BAL pair-meter gap/boundary not yet
certified on `origin/optimal-noisy` (M2, epsilon=1/20): give an exact certified
subclass or a fail-closed obstruction with explicit witness/constants.

**Result.** Exact combined route-D AA+CC Bernstein boundary on the BAL-AC
family. For `Q={AA,CC}` (`f_Q=2t`, `delta_Q=4t`, `n_Q=0`), the Lemma-CMB
route-D certificate is obstructed for all `t` when `h <= H_D = H_floor/4`;
otherwise it is certified iff `t >= t_star_Dcomb(h,L,p) = ceil((B_Dcomb +
sqrt(B_Dcomb^2 + 4*A_Dcomb*D_Dcomb))/(2*D_Dcomb))`. At `L=1000,p=2`:
`h=10^7` is boundary-tight at `1505` (`1504` fails), strictly below single-AA
route-D `3008`, combined route-A `6967`, and single-AA route-A `13927`;
`h=2,133,096` (just above `H_D`) is empty (`1,574,312 > w-1`); `h=4,266,188`
(`2*H_D`) is feasible (`1888`).

**Epistemic class.** [proved] algebraic reduction/quadratic equivalence from
Lemma PM/CMB. [finite-checked] `V2({AA,CC})` recomputation, boundary
inequalities, sampled quadratic/original equivalence, and displayed
instantiations.

**Assumptions.** Scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); imported
Lemma PM/CMB and BAL-AC family definitions as cited; exact `epsilon=1/20`
channel.

**Evidence.** [verify_506_bal_pairmeter_boundary14.py](verify_506_bal_pairmeter_boundary14.py)
(`python3 -I docs/research/verify_506_bal_pairmeter_boundary14.py`).

**Failed approaches.** None (boundary/certified-subclass note; no closure
attempted).

**Recommended next packet.** A non-Bernstein or non-pair-indicator statistic for
below-floor / small-signal BAL instances with an explicit budget comparison, or
a combined common-pair route-D boundary on a non-BAL-AC balanced family; either
must remain below M2 closure.

**Branch and commit.** `research/506-bal-pairmeter-boundary14-20270101` (this
packet), based on `origin/optimal-noisy`.
