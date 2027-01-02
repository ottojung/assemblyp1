# BAL pair-meter boundary 98: exact combined route-A + delta-precision four-certificate union boundary for the two 3-pair complement classes on BAL-AC (#506 M2, epsilon=1/20)

**Status (BOUNDARY-98).** Exact small checked step (checked combined-union
comparison plus fail-closed all-four-certificate gap witnesses for the two
explicit 3-pair-complement classes, in both route-A and delta-precision form).
No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive
circular singleton own-length L-spectrum fibre truths of unknown length
`h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of
common length L, the estimator receives neither h nor B, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output.
Only the M2 BAL pair-meter budget question below is in scope.

"BAL" here means the balanced-letter dominant-run single-letter-obstructed
family in the XREP-RM sense
([bal-meter-506.md](bal-meter-506.md),
[medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)):
`P=AC`, `p=2`, `delta_A=delta_C=0`.

## 0. Question

Boundary 96 certified the route-A cross-class union boundary for the two
3-pair-complement classes on BAL-AC (mirror identity, fail-closed middle gaps,
checked union-coverage at larger `h`). Boundary 97 certified the delta-precision
cross-class union boundary for the same two classes (non-mirror, floor
asymmetry, checked large-`h` crossover). Boundary 97 explicitly left open
whether the route-A and delta-precision unions together cover BAL-AC. The
combined four-certificate union boundary -- whether adding delta-precision
(run+cross) enlarges the B96 route-A union on explicit `h` values, and where the
combined union still has an explicit all-four gap -- was not yet certified as
an explicit note/verifier on optimal-noisy.

This note gives that exact combined union boundary on the BAL-AC family
`S_{w,t}`, as a checked containment comparison plus fail-closed all-four gap
witnesses. No closure claim.

## 1. Sources

- [bal-pairmeter-boundary96-506.md](bal-pairmeter-boundary96-506.md) (route-A
  cross-class union/mirror boundary; imported as B96).
- [bal-pairmeter-boundary97-506.md](bal-pairmeter-boundary97-506.md)
  (delta-precision cross-class union boundary; imported as B97).
- [bal-pairmeter-boundary84-506.md](bal-pairmeter-boundary84-506.md),
  [bal-pairmeter-boundary85-506.md](bal-pairmeter-boundary85-506.md),
  [bal-pairmeter-boundary86-506.md](bal-pairmeter-boundary86-506.md),
  [bal-pairmeter-boundary87-506.md](bal-pairmeter-boundary87-506.md),
  [bal-pairmeter-boundary88-506.md](bal-pairmeter-boundary88-506.md),
  [bal-pairmeter-boundary89-506.md](bal-pairmeter-boundary89-506.md),
  [bal-pairmeter-boundary90-506.md](bal-pairmeter-boundary90-506.md),
  [bal-pairmeter-boundary91-506.md](bal-pairmeter-boundary91-506.md) (the
  four class boundaries whose formulas are used).
- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) (Lemma
  CMB).
- [bal-meter-506.md](bal-meter-506.md) (Lemma PM, BAL witness).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope
  lock).

## 2. Setup

Use Lemma PM/CMB notation [imported]. Fix `rho = 3307/3136`, `R = 59/56`,
`c_B = 1/52500`, `ln8192 := ln(8192)`, `p = 2`, `L >= 2`,
`m = p*floor((L-1)/p) = 998`, `V2 = 1.0938656134488238...` (common V2 for the
four 3-pair complements on this channel, B84-B91).

**BAL-AC family.** [imported] For integers `w >= 2` and `1 <= t <= w-1`, let
`S_{w,t} := A^{t+1} C^{t+1} (AC)^{w-t-1}` (circular), `h=2w`, `r=w-t`.

**Four direct bound-form Lemma-CMB ratios** (all imported from B86/B87/B84/B85
formula forms; the B88/B89/B90/B91 classes have the same numeric ratio shapes
by the B93/B95 symmetry sanity checks, so checking these four covers the two
class families):

- route-A run-singleton (`Q_run={AC,CA,CC}` or `{AA,AC,CA}`, `f=h-t`,
  `eps_A=(h-t)/(3*h^2)`, `V_Q<=t^2/(h*m)`):
  `R_run(h,t) := ((2*(3*V2/m + t^2/(h*m))/eps_A^2 + 2*(3*R^2+1)/(3*eps_A)) * ln8192) / (c_B*h^4/L)`.
- route-A cross-pair (`Q_cross={AA,CA,CC}` or `{AA,AC,CC}`, `f=w+t`,
  `eps_A=(w+t)/(3*h^2)`, `V_Q<=r^2/(h*m)`, `r=w-t`):
  `R_cross(h,t) := ((2*(3*V2/m + r^2/(h*m))/eps_A^2 + 2*(3*R^2+1)/(3*eps_A)) * ln8192) / (c_B*h^4/L)`.
- delta-precision run-singleton (`eps_D=2t/(3*h^2)`, `V_Q<=t^2/(h*m)`):
  `RD_run(h,t) := ((54*V2*h^4/(4*m*t^2) + 9*h^3/(2*m) + (3*R^2+1)*h^2/t) * ln8192) / (c_B*h^4/L)`.
- delta-precision cross-pair (`eps_D=2t/(3*h^2)`, `V_Q<=r^2/(h*m)`):
  `RD_cross(h,t) := ((54*V2*h^4/(4*m*t^2) + 9*r^2*h^3/(2*m*t^2) + (3*R^2+1)*h^2/t) * ln8192) / (c_B*h^4/L)`.

Define the route-A union, delta union, and combined union on `S_{w,t}`:

`U_RA(h) := {t in {1,...,w-1} : R_run(h,t) <= 1 or R_cross(h,t) <= 1}`,

`U_RD(h) := {t in {1,...,w-1} : RD_run(h,t) <= 1 or RD_cross(h,t) <= 1}`,

`U_all(h) := U_RA(h) union U_RD(h)`.

## 3. Exact combined-union boundary

**Proposition B98 (combined route-A + delta-precision four-certificate union
boundary on BAL-AC).** [proved by imported B96/B97 structure + finite
arithmetic] Let `S_{w,t}` be BAL-AC, `h=2w`, `L>=2`, `p=2`.

1. *All-four empty union (small `h`).* For `h=100` (`w=50`) and `h=1000`
   (`w=500`), no `t in {1,...,w-1}` is certified by any of the four
   certificates: at the symmetric midpoint witnesses `h=100,t=25` and
   `h=1000,t=250` all four ratios exceed 1 (`R_run=R_cross=19920.63033249463`,
   `RD_run=RD_cross=40724.57029020984` for `h=100`; `1003.2819147217854`,
   `2253.287460166114` for `h=1000`), and B96/B97 give the checked
   empty-union/threshold facts on these `h` values. Thus `U_all(100)=U_all(1000)=empty`.

2. *All-four middle-gap obstruction, equal to the B96 route-A gap (checked).*
   For the intermediate `h` values below, the route-A union has the B96 middle
   gap and the delta-precision union adds no point inside that gap (checked
   threshold containment + explicit all-four-fail witnesses):
   - `h=10,000` (`w=5000`): `U_RA={1,...,278} union {4722,...,4999}` (B96),
     `U_RD={4733,...,4999}` (delta cross only; delta run empty by the
     `D_D3<=0` floor obstruction, B97), so `U_RD subset U_RA` and
     `U_all=U_RA`. Explicit all-four-fail gap witnesses:
     `t=279`: `R_run=1.0033558482537406` (fail), `R_cross=683.4058019167161`,
     `RD_run=303.3092047774293`, `RD_cross=61165.87278587264`;
     `t=3000`: `157.2944221558657`, `53.76997999466589`, `214.0940476988289`,
     `95.5887995194294`;
     `t=4721`: `683.4058019167161`, `1.0033558482537406`,
     `213.6278563059678`, `1.0633996716965497`.
   - `h=100,000`: `U_RA={1,...,9753} union {40247,...,49999}`,
     `U_RD={41117,...,49999}` (delta run empty), `U_RD subset U_RA`,
     all-four-fail witness `t=25000`: `9.485403063350171`,
     `9.485403063350171`, `21.34215279568993`, `21.34215279568993`.
   - `h=500,000`: `U_RA={1,...,97441} union {152559,...,249999}`,
     `U_RD={168454,...,249999}` (delta run empty), `U_RD subset U_RA`,
     all-four-fail witness `t=125000`: `1.896283124431474`,
     `1.896283124431474`, `4.2666369971960325`, `4.2666369971960325`.

3. *Checked containment `U_RD subset U_RA` (no delta enlargement) on the named
   `h` values.* On every checked `h` in
   `{100,1000,10000,100000,500000,1000000,1500000,2000000,2133094,2133096,3000000,5000000,8532376,10000000}`,
   the delta-precision union is contained in the route-A union (`U_RD subset
   U_RA`), hence `U_all(h)=U_RA(h)` on these checked values. The route-A and
   delta thresholds (run max / cross min for route-A; run min / cross min for
   delta, `None`/empty when absent) are:
   - `h=1,000,000`: RA `{1..255030} union {244970..499999}` (full), RD
     `{296796..499999}`.
   - `h=1,500,000`: RA `{1..443126} union {306874..749999}` (full), RD
     `{407930..749999}`.
   - `h=2,000,000`: RA `{1..652423} union {347577..999999}` (full), RD
     `{508057..999999}`.
   - `h=2,133,094` (`D_D3<0`): RA `{1..711027} union {355520..1066546}` (full),
     RD `{533277..1066546}` (cross only; run empty by floor).
   - `h=2,133,096` (just above `D_D3` floor): RA
     `{1..711028} union {355520..1066547}` (full), RD `{533278..1066547}`
     (cross only; run empty, B97).
   - `h=3,000,000`: RA `{1..1116711} union {383289..1499999}` (full), RD
     `{4922..1499999}` (run starts 4922, cross 686213).
   - `h=5,000,000`: RA `{1..2167952} union {332048..2499999}` (full), RD
     `{3495..2499999}`.
   - `h=8,532,376`: RA `{1..4266186} union {2..4266187}` (full), RD
     `{3056..4266187}`.
   - `h=10,000,000`: RA `{1..4999999} union {1..4999999}` (full), RD
     `{2983..4999999}`.

4. *Strict containment witnesses (route-A certifies, all delta fail).* On the
   checked values the containment is strict at explicit points, e.g.
   `h=10,000,t=100`: `R_run=0.3768777683096477` (route-A pass) but
   `RD_run=913.5098955027993`, `RD_cross=512856.1820305086` (both delta fail);
   `h=2,133,094,t=533276`: `R_run=0.4444610384837812`,
   `R_cross=0.44444992605518463` (route-A both pass) but
   `RD_run=1.0000248343948337`, `RD_cross=1.000006082462794` (both delta fail).

*Proof.* (1)-(4) are finite evaluations of the four explicit ratio formulas at
the named `h,t` points together with the imported B96 route-A threshold/shape
facts and B97 delta threshold/shape facts (threshold scans reproduced by the
verifier). The containment `U_RD subset U_RA` is witnessed by the endpoint
inequalities `crossD_min(h) >= crossA_min(h)` (or both empty/full in the stated
sense) and `runD_min(h) >= 1` while `runA_max(h)` already covers the whole
lower range on the checked full-coverage cases; for the gap cases delta run is
empty and delta cross starts no earlier than route-A cross. Every displayed
gap/containment witness is evaluated directly. QED.

## 4. What this does not show

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No global theorem that `U_RD(h) subset U_RA(h)` for every `h` (only checked
  named `h` values), and no global theorem that the combined four-certificate
  union misses a middle gap for every intermediate `h`.
- No lower bound or impossibility for non-route-A / non-delta certificates,
  other pair sets, larger mixed statistics, other concentration inequalities,
  or any actual algorithm.
- No claim that route-A is globally stronger than delta in every possible sense;
  only the checked union containment on this BAL-AC family and these four
  certificate forms is reported.
- No claim about non-BAL-AC words, different run words `P != AC`, larger
  alphabets, `L!=1000`, or other noise rates.
- No Lean proof.

## 5. Verifier

[verify_506_bal_pairmeter_boundary98.py](verify_506_bal_pairmeter_boundary98.py)
(stdlib, `python3 -I`). It checks: [A] constants and finite
`V2` values for the four 3-pair complements and the `D_D3` floor; [B] BAL-AC
family identities and the B96 mirror identity on sampled points; [C] all-four
empty-union witnesses at `h=100,1000`; [D] all-four middle-gap witnesses at
`h=10,000;100,000;500,000` with threshold values and containment; [E] checked
containment `U_RD subset U_RA` / combined-union-equals-route-A-union on named
`h` values with threshold witnesses; [F] strict-containment witnesses where
route-A passes and all delta fail; [L] local links and the no-closure marker.

## 6. Ledger

- Question: pick one concrete remaining BAL pair-meter gap/boundary not yet
  certified on optimal-noisy (B97 left the combined route-A + delta-precision
  union boundary across the two 3-pair-complement classes open); give an exact
  certified subclass or fail-closed obstruction with explicit
  witness/constants (#506 M2).
- Result: on BAL-AC `S_{w,t}` (`h=2w`), the combined four-certificate union
  `U_all(h)=U_RA(h) union U_RD(h)` (route-A run/cross + delta run/cross, the two
  3-pair-complement classes) is fail-closed empty at `h=100,1000` (all-four
  ratios > 1 at midpoint witnesses `19920.63033249463`/`40724.57029020984` and
  `1003.2819147217854`/`2253.287460166114`). For `h=10,000;100,000;500,000` it
  has the same middle gap as B96 route-A (`{279..4721}`, `{9754..40246}`,
  `{97442..152558}`) because the delta union is contained in the route-A union
  on these checked values (`U_RD={4733..4999}`, `{41117..49999}`,
  `{168454..249999}`; delta run empty by `D_D3` floor). On every checked `h` in
  `{100,1000,10000,100000,500000,1000000,1500000,2000000,2133094,2133096,3000000,5000000,8532376,10000000}`,
  `U_RD subset U_RA` and therefore `U_all(h)=U_RA(h)` (explicit thresholds
  recorded). Strict containment witnesses: `h=10,000,t=100` route-A run passes
  (`0.3768777683096477`) while both delta fail (`913.5098955027993`,
  `512856.1820305086`); `h=2,133,094,t=533276` both route-A pass
  (`0.4444610384837812`, `0.44444992605518463`) while both delta fail
  (`1.0000248343948337`, `1.000006082462794`).
- Epistemic class: proved algebraic/structural imports (B96 mirror, B97
  non-mirror/floor) plus finite numerical witness evaluation / threshold scans.
- Assumptions: scope lock of #506 M2; imported B84-B91/B96/B97/PM/CMB
  identities and threshold facts.
- Evidence: this note, `python3 -I docs/research/verify_506_bal_pairmeter_boundary98.py`.
- Failed approaches: none (comparison/boundary note; no closure attempted).
- Recommended next packet: if a concrete gap remains, certify a different
  non-route-A/non-delta certificate form (e.g. a mixed or differently-normalized
  statistic) on an explicit BAL-AC middle-gap point such as
  `h=10,000,t=3000` or `h=500,000,t=125,000`, or give a fail-closed obstruction
  showing that the same Lemma-CMB budget cannot certify that point under an
  explicitly named broader certificate family.
- Branch and commit: `506-bal-pairmeter-boundary98-20270102` (this commit)
