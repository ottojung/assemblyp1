# BAL pair-meter boundary 109: fail-closed all-subset CMB count/delta obstruction at the B98 empty-union point `h=100,t=25` on BAL-AC (#506 M2, epsilon=1/20)

**Status (BOUNDARY-109).** Exact small checked step (fail-closed obstruction for
one explicit certificate family on one explicit B98 empty-union point, using
actual spatial variance). No closure claim for milestone 2.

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

Boundary 98 certified the combined route-A + delta-precision four-certificate
union boundary on BAL-AC and recorded an all-four empty union at the small
heights `h=100` and `h=1,000` (`w=50,25` at `h=100`, symmetric
`t=w/2=25`): no `t` is certified by any of the four bound-form certificates,
with all four ratios at the symmetric midpoint exceeding 1
(`19920.63033249463` and `40724.57029020984`). Boundary 99 then gave a
fail-closed obstruction for the broader all-subset direct Lemma-CMB
count/delta family at the B98 middle-gap point `h=10,000,t=3,000`, using exact
actual spatial variance, and Boundary 108 gave the analogous obstruction at
the B98 empty-union point `h=1,000,t=250`.

The corresponding all-subset actual-`V_Q` obstruction at the B98 small-height
empty-union point `h=100,t=25` was not yet certified on optimal-noisy. This
note gives that fail-closed obstruction. No closure claim.

## 1. Sources

- [bal-pairmeter-boundary98-506.md](bal-pairmeter-boundary98-506.md) (combined
  route-A + delta-precision four-certificate union boundary; B98 small-height
  empty-union and midpoint witnesses).
- [bal-pairmeter-boundary99-506.md](bal-pairmeter-boundary99-506.md) (all-subset
  actual-`V_Q` CMB obstruction at `h=10,000,t=3,000`, imported as the method
  template).
- [bal-pairmeter-boundary108-506.md](bal-pairmeter-boundary108-506.md)
  (analogous all-subset obstruction at `h=1,000,t=250`).
- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) (Lemma
  CMB Bernstein formula shape).
- [bal-meter-506.md](bal-meter-506.md) (Lemma PM, `V_Q` definition, BAL
  witness).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope
  lock).

## 2. Setup

Use Lemma PM/CMB notation [imported]. Fix `rho = 3307/3136`, `R = 59/56`,
`c_B = 1/52500`, `ln8192 := ln(8192)`, `p = 2`, `L >= 2`,
`m = p*floor((L-1)/p) = 998`.

**BAL-AC family.** [imported] For integers `w >= 2` and `1 <= t <= w-1`, let
`S_{w,t} := A^{t+1} C^{t+1} (AC)^{w-t-1}` (circular), `h=2w`, `r=w-t`. Pair
counts are `f_AA=f_CC=t`, `f_AC=f_CA=w-t`; deltas are
`delta_AA=delta_CC=2t`, `delta_AC=delta_CA=-2t`.

**Actual spatial variance.** [imported definition] For a pair-set `Q` and
window length `m`,
`V_Q(S) := (1/h) sum_{s=0}^{h-1} (cnt_Q(s,m)/m - f_Q/h)^2`,
where `cnt_Q(s,m)` counts window positions whose cyclic pair lies in `Q`.
Since the pair indicator is 0/1, `V_Q(S)=V_{Q^c}(S)` for the complement
`Q^c`. At `h=100` the window length `m=998` exceeds `h`, so the cyclic
window wraps around roughly ten times; the variance is still well-defined and
is computed by tiling the cyclic indicator.

**Named certificate family `F_CMB^{count,delta}(S_{w,t})`.** [definition,
imported from B99] A certificate instance is a pair `(Q, margin)` where
`Q ⊂ {AA,AC,CA,CC}` is non-empty and proper (14 subsets) and `margin` is one
of:
- *count margin*: `eps_count(Q) := f_Q/(3*h^2)`, applicable when `f_Q >= 1`;
- *delta margin*: `eps_delta(Q) := |delta_Q|/(3*h^2)`, applicable when
  `delta_Q != 0`.

For an applicable instance, the direct Lemma-CMB Bernstein sufficient count is

`N(Q,eps;S) := (2*(3*V2(Q)/m + V_Q(S))/eps^2 + 2*(|Q|*R^2+1)/(3*eps)) * ln8192`,

where `V2(Q)` is the finite channel constant computed by exhaustive
evaluation, and the instance certifies within the M2 budget iff
`N(Q,eps;S) <= c_B*h^4/L`. Using the exact actual `V_Q(S)` (rather than a
generic upper bound) makes a failure stronger.

## 3. Fail-closed obstruction at `h=100, t=25`

**Proposition B109 (all-subset actual-`V_Q` CMB obstruction at
`h=100,t=25`).** [finite evaluation] Let `S=S_{50,25}`, `h=100`,
`L=1000`, `p=2`, `m=998`. For every applicable instance
`(Q,margin) in F_CMB^{count,delta}(S)`,

`N(Q,eps;S) > c_B*h^4/L`.

Concretely (all 24 applicable of 28 instances fail; 4 delta-margin instances
are inapplicable because `delta_Q=0`):

- The closest-to-passing applicable instance is `Q={AC,CA}` (and its
  complement `{AA,CC}`), delta margin: `f_Q=50`, `delta_Q=-100`,
  `V2(Q)=1.1130441254945858`, `V_Q(S)=9.63851550796935e-07`,
  ratio `N/B = 5896.508607914475 > 1`.
- The next are the 3-pair complements `Q={AA,AC,CC}` and
  `Q={AA,CA,CC}` in count margin with ratio `10440.590454890344`
  (`f_Q=75`, `V2=1.0938656134488238`).
- The B98 bound-form empty-union ratios are reproduced as upper bounds of the
  corresponding actual-`V_Q` ratios: at `h=100,t=25`,
  `R_run=R_cross=19920.63033249463` and
  `RD_run=RD_cross=40724.57029020984`, all `> 1`, and every corresponding
  actual ratio is `<=` the bound-form value and still `> 1`.
- The four inapplicable delta-margin instances are exactly
  `Q in {{AA,AC},{AA,CA},{CC,AC},{CC,CA}}` (`delta_Q=0`); their count-margin
  instances are applicable and also fail.

*Proof.* Finite exhaustive evaluation over all 14 non-empty proper subsets and
both margins, with `V2(Q)` computed by exhaustive channel evaluation and
`V_Q(S)` computed exactly by window prefix sums over the explicit word
`S_{50,25}` (with cyclic wrap-around because `m=998 > h=100`). The verifier
prints the sorted applicable ratios and checks every one is `> 1`. QED.

## 4. Relation to the B98 bound-form gap and to B99/B108

As at `h=10,000,t=3,000` (B99) and `h=1,000,t=250` (B108), the B98
empty-union at `h=100,t=25` is not merely a bound-form artifact for this
named family: even with the exact actual spatial variance, no applicable
instance certifies. This is the strongest of the three small-height points
(best ratio `5896.508607914475` here versus `31.545868408498883` at
`h=1,000` and the B99 middle-gap point). By contrast, at the B98
middle-gap point `h=500,000,t=125,000`, the same bound-form gap is not an
actual-`V_Q` obstruction (best actual ratio
`0.003973604736898166...`, `Q={AA,CA,CC}`, count margin).

## 5. What this does not show

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No general lower bound for all `h,t` or for algorithms outside this named
  direct CMB Bernstein count/delta family.
- No obstruction for certificates using a different statistic, a different
  concentration inequality, a larger read/window design, or non-CMB margins.
- No claim that the actual-`V_Q` certificate is implementable by the estimator
  (the estimator does not know `S` or `V_Q(S)`); actual-`V_Q` is used here only
  to strengthen the fail-closed obstruction.
- No claim about non-BAL-AC words, different run words `P != AC`, larger
  alphabets, `L!=1000`, or other noise rates.
- No Lean proof.

## 6. Verifier

[verify_506_bal_pairmeter_boundary109.py](verify_506_bal_pairmeter_boundary109.py)
(stdlib, `python3 -I`). It checks: [A] finite `V2` values for the relevant
3-complements/singletons/2-sets; [B] BAL-AC family identities and deltas at
`h=100,t=25`; [C] the all-subset fail-closed obstruction at `h=100,t=25`
(all 24 applicable instances fail with actual `V_Q(S)`, B98 bound-based
values reproduced, actual ratios below bound-based ratios); [D] the
`h=500,000,t=125,000` contrast (bound-form B98 gap but actual-`V_Q`
pass); [E] exact actual-`V_Q` matches naive window sums (including cyclic
wrap-around because `m=998 > h=100`) and complement identity
`V_Q=V_{Q^c}`; [L] local links and no-closure markers.

## 7. Ledger

- Question: pick one concrete remaining BAL pair-meter gap/boundary not yet
  certified on optimal-noisy (B98 left an all-four empty union at the
  small-height point `h=100,t=25`; B99 and B108 certified the analogous
  all-subset obstruction at `h=10,000,t=3,000` and `h=1,000,t=250`); give an
  exact certified subclass or fail-closed obstruction with explicit
  witness/constants (#506 M2).
- Result: at the explicit B98 empty-union point `S_{50,25}`
  (`h=100`, `t=25`, `L=1000`, `m=998`), every applicable direct
  Lemma-CMB count/delta Bernstein certificate over every non-empty proper
  pair-subset `Q ⊂ {AA,AC,CA,CC}` fails even with the exact actual spatial
  variance `V_Q(S)`. The 24 applicable instances (of 28; 4 delta instances
  have `delta_Q=0`) all have ratio `N/B > 1`; best is `Q={AC,CA}` (and
  complement `{AA,CC}`), delta margin, ratio `5896.508607914475`
  (`f_Q=50`, `V2=1.1130441254945858`,
  `V_Q(S)=9.63851550796935e-07`). B98's bound-based empty-union ratios
  (`19920.63033249463`, `40724.57029020984`) are reproduced and sit above
  the corresponding actual-`V_Q` ratios. Contrast: at
  `h=500,000,t=125,000` the same bound-form gap is not an actual-`V_Q`
  obstruction (best actual ratio `0.003973604736898166...`).
- Epistemic class: finite numerical witness evaluation (exhaustive over the
  named family and exact over the explicit word).
- Assumptions: scope lock of #506 M2; imported Lemma-PM/CMB formula shape and
  B98 empty-union point context.
- Evidence: this note,
  `python3 -I docs/research/verify_506_bal_pairmeter_boundary109.py`.
- Failed approaches: none (obstruction/boundary note; no closure attempted).
- Recommended next packet: if a concrete gap remains, either certify another
  explicit B98 point by a proved (non-actual-`V_Q`) bound stronger than the B98
  spatial bound for an explicit named Q/margin, or give a fail-closed
  obstruction at a point where actual-`V_Q` also fails for a larger named
  statistic family (e.g. mixed/linear-combination pair-statistics), keeping the
  actual-vs-bound distinction explicit.
- Branch and commit: `506-s51-bal-pairmeter-boundary109-20270102` (this commit)
