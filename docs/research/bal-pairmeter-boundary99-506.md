# BAL pair-meter boundary 99: fail-closed all-subset CMB count/delta obstruction at the B98 middle-gap point on BAL-AC (#506 M2, epsilon=1/20)

**Status (BOUNDARY-99).** Exact small checked step (fail-closed obstruction for
one explicit certificate family on one explicit B98 middle-gap point, using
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
union boundary for the two 3-pair-complement classes on BAL-AC and left open a
different non-route-A/non-delta certificate form on an explicit middle-gap
point such as `h=10,000,t=3000`, or a fail-closed obstruction showing that the
same Lemma-CMB budget cannot certify that point under an explicitly named
broader certificate family.

This note gives that fail-closed obstruction on the single explicit point
`h=10,000,t=3000` (`w=5000`) for the named family of all non-empty proper
pair-subsets `Q ⊂ {AA,AC,CA,CC}` under both CMB-style margins (count and
delta), evaluated with the exact actual spatial variance `V_Q(S_{w,t})` of the
word (which is stronger than the generic bound-form obstruction). It also
records a checked contrast showing that the B98 bound-form gap at
`h=500,000,t=125,000` is not an actual-`V_Q` obstruction. No closure claim.

## 1. Sources

- [bal-pairmeter-boundary98-506.md](bal-pairmeter-boundary98-506.md) (combined
  route-A + delta-precision four-certificate union boundary; B98 middle-gap
  witnesses imported as context).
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
where `cnt_Q(s,m)` is the number of window positions `c in {0,...,m-1}` whose
cyclic pair `S[s+c,s+c+2)` lies in `Q`. Since the pair indicator is 0/1,
`V_Q(S)=V_{Q^c}(S)` for the complement `Q^c`.

**Named certificate family `F_CMB^{count,delta}(S_{w,t})`.** [definition] A
certificate instance is a pair `(Q, margin)` where `Q ⊂ {AA,AC,CA,CC}` is
non-empty and proper (14 subsets) and `margin` is one of:
- *count margin*: `eps_count(Q) := f_Q/(3*h^2)`, applicable when `f_Q >= 1`;
- *delta margin*: `eps_delta(Q) := |delta_Q|/(3*h^2)`, applicable when
  `delta_Q != 0` (equivalently when the signed run/non-run balance
  `1_{AA in Q}+1_{CC in Q}-1_{AC in Q}-1_{CA in Q}` is nonzero).

For an applicable instance, the direct Lemma-CMB Bernstein sufficient count is

`N(Q,eps;S) := (2*(3*V2(Q)/m + V_Q(S))/eps^2 + 2*(|Q|*R^2+1)/(3*eps)) * ln8192`,

where `V2(Q) := max_{r in {A,C,G,T}^2} E[G_Q(Y,c)^2 | S[s+c,s+c+2)=r]` is the
finite channel constant (computed exactly by exhaustive evaluation). The
instance certifies within the M2 budget iff `N(Q,eps;S) <= c_B*h^4/L`.

*Notes on the family.* The count margin for a `Q` containing run pairs
(`AC` or `CA`) is not a route-A Lemma-PM certificate (route-A requires
`n_{j,q}=0`), but it is the same Bernstein mean-estimation form targeting
`f_Q/h`; it is included so the obstruction covers this whole CMB-style formula
family. The delta margin is the B84-B91/B97 delta-precision form. Using actual
`V_Q(S)` makes failure stronger than using a generic upper bound.

## 3. Fail-closed obstruction at `h=10,000, t=3000`

**Proposition B99 (all-subset actual-`V_Q` CMB obstruction at `h=10,000,t=3000`).**
[finite evaluation] Let `S=S_{5000,3000}`, `h=10000`, `L=1000`, `p=2`, `m=998`.
For every applicable instance `(Q,margin) in F_CMB^{count,delta}(S)`,

`N(Q,eps;S) > c_B*h^4/L`.

Concretely (all 24 applicable of 28 instances fail; 4 delta-margin instances
are inapplicable because `delta_Q=0`):

- The closest-to-passing applicable instance is `Q={AA,CA,CC}` (complement of
  `AC`), count margin: `f_Q=8000`, `delta_Q=6000`,
  `V2(Q)=1.0938656134488238`, `V_Q(S)=0.051633466933866...`,
  ratio `N/B = 7.312542346... > 1`.
- The next is `Q={AA,AC,CC}` (complement of `CA`), count margin, ratio
  `7.319181603...`.
- The best delta-margin instances are `Q={AC,CA}` and `Q={AA,CC}` with ratio
  `12.419479191...` (`V_Q(S)=0.206633466934...`, `V2=1.113044125495...`).
- The four B98 3-complement witnesses are reproduced as bound-form upper
  bounds of the corresponding actual-`V_Q` ratios (actual still > 1):
  `Q_hat_AA={AC,CA,CC}` count margin actual `31.290337937...` (B98 bound
  `157.2944221558657`), `Q_hat_AC={AA,CA,CC}` count margin actual
  `7.312542346...` (B98 bound `53.76997999466589`), `Q_hat_AA` delta margin
  actual `42.588488623...` (B98 bound `214.0940476988289`), `Q_hat_AC` delta
  margin actual `12.997799255...` (B98 bound `95.5887995194294`).

The four inapplicable delta-margin instances are exactly
`Q in {{AA,AC},{AA,CA},{CC,AC},{CC,CA}}` (`delta_Q=0`); their count-margin
instances are applicable and also fail (ratios `127.528785656...` /
`126.288289789...`).

*Proof.* Finite exhaustive evaluation over all 14 non-empty proper subsets and
both margins, with `V2(Q)` computed by exhaustive channel evaluation and
`V_Q(S)` computed exactly by window prefix sums over the explicit word
`S_{5000,3000}`. The verifier prints the sorted applicable ratios and checks
every one is > 1. QED.

## 4. Checked contrast (bound-form gap is not an actual-`V_Q` obstruction here)

At `h=500,000, t=125,000` (`w=250000`, the B98 middle-gap symmetric point),
the B98 bound-based four-certificate ratios are
`1.896283124431474, 1.896283124431474, 4.2666369971960325, 4.2666369971960325`
(all fail, bound form). However the actual-`V_Q` direct CMB certificates pass
for several instances: the best is `Q={AA,CA,CC}` count margin with ratio
`0.003973604736898166...` (and `Q={AA,AC,CC}` count margin
`0.003973665169...`). Therefore the B98 middle gap at this point is a
bound-form/spatial-bound artifact for these CMB formulas, not an actual-`V_Q`
obstruction. This contrast is only a finite witness; it does not certify the
point by a proved generic bound.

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
- The `h=500,000,t=125,000` contrast does not promote an actual-`V_Q` pass to a
  proved certificate.
- No Lean proof.

## 6. Verifier

[verify_506_bal_pairmeter_boundary99.py](verify_506_bal_pairmeter_boundary99.py)
(stdlib, `python3 -I`). It checks: [A] finite `V2(Q)` values for the relevant
3-complements/singletons/2-sets; [B] BAL-AC family identities and deltas;
[C] the all-subset fail-closed obstruction at `h=10000,t=3000` (all 24
applicable instances fail with actual `V_Q(S)`, B98 bound-based values
reproduced, actual ratios below bound-based ratios); [D] the `h=500000,t=125000`
contrast (bound-form B98 gap but actual-`V_Q` pass); [E] exact actual-`V_Q`
matches naive window sums and complement identity `V_Q=V_{Q^c}`; [L] local links
and no-closure markers.

## 7. Ledger

- Question: pick one concrete remaining BAL pair-meter gap/boundary not yet
  certified on optimal-noisy (B98 left a different certificate form on an
  explicit middle-gap point / a fail-closed obstruction for a broader family
  open); give an exact certified subclass or fail-closed obstruction with
  explicit witness/constants (#506 M2).
- Result: at the explicit B98 middle-gap point `S_{5000,3000}` (`h=10,000,
  t=3000`, `L=1000`, `m=998`), every applicable direct Lemma-CMB count/delta
  Bernstein certificate over every non-empty proper pair-subset
  `Q ⊂ {AA,AC,CA,CC}` fails even with the exact actual spatial variance
  `V_Q(S)`. The 24 applicable instances (of 28; 4 delta instances have
  `delta_Q=0`) all have ratio `N/B > 1`; best is `Q={AA,CA,CC}`, count margin,
  ratio `7.312542346...` (`f_Q=8000`, `V2=1.0938656134488238`,
  `V_Q(S)=0.051633466933866...`). B98's four 3-complement bound-based failures
  are reproduced and sit above the corresponding actual-`V_Q` ratios. Contrast:
  at `h=500,000,t=125,000` the same bound-form gap is not an actual-`V_Q`
  obstruction (best actual ratio `0.003973604736898166...`, `Q={AA,CA,CC}` count
  margin), so that B98 gap is bound-form there.
- Epistemic class: finite numerical witness evaluation (exhaustive over the
  named family and exact over the explicit word).
- Assumptions: scope lock of #506 M2; imported Lemma-PM/CMB formula shape and
  B98 gap-point context.
- Evidence: this note, `python3 -I docs/research/verify_506_bal_pairmeter_boundary99.py`.
- Failed approaches: none (obstruction/boundary note; no closure attempted).
- Recommended next packet: if a concrete gap remains, either (a) certify the
  `h=500,000,t=125,000` middle-gap point by a proved (non-actual-`V_Q`) bound
  stronger than the B98 spatial bound for an explicit named Q/margin, or (b)
  give a fail-closed obstruction at a point where actual-`V_Q` also fails for a
  larger named statistic family (e.g. include mixed/linear-combination
  pair-statistics with explicit coefficients), keeping the actual-vs-bound
  distinction explicit.
- Branch and commit: `bal-pairmeter-boundary99-506` (this commit)
