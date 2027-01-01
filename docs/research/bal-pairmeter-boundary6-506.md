# BAL pair-meter boundary 6: corrected BAL-AC certified subclass (#506, M2, epsilon=1/20)

**Status.** Exact small checked boundary step (correction + finite
arithmetic). No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive
circular singleton own-length L-spectrum fibre truths of unknown length
`h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of
common length L, estimator receives neither h nor B, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output.
Only the M2 BAL pair-meter residual is in scope.

## 0. Question

An unmerged followup variant
(`bal-pairmeter-routeD-vs-combined-certified-subclass-506.md`) reconciled a
"route-D single-AA" certificate with a "combined AA+CC" route-A certificate on
the BAL-AC family and claimed that the route-D single-AA meter dominates
(combined threshold `T_comb = 6967` vs route-D threshold `3008` at
`(h,L)=(10^7,1000)`). An independent selection audit
(`bal-pairmeter-routeD-vs-combined-selection-audit-506.md`) found this claim
blocked: the pair `AA` in the BAL-AC family has `n_AA = 0`, hence by Lemma PM
it is **route A** (absent from the run word), not route D. The variant
therefore applied the PM(6) (route-D) margin `|z - f/h| <= p*f/(3h^2)`
(factor `p=2` too loose) to a route-A pair, shrinking the Bernstein count by
`p^2 = 4` on the leading term and producing the spurious domination.

This note gives the corrected boundary: apply the route-A PM(5) margin
`|z - f/h| <= f/(3h^2)` to the single `AA` meter, derive the corrected
threshold, and state the resulting certified subclass and obstruction band.
No M2 closure claim.

## 1. Sources

- [bal-meter-506.md](bal-meter-506.md) (Lemma PM, especially PM(5),(6);
  BAL-PM/BAL-OB; audit PASS with repair R-BALM-1).
- [bal-meter-pair-506.md](bal-meter-pair-506.md) (pair-meter mean/cost form).
- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) (Lemma CMB,
  Proposition BLB; combined route-A budget table).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock).

## 2. Setup

Fix `rho = 3307/3136`, `R = 59/56`, `c_B = 1/52500`,
`ln8192 = ln(8192)`, `p = 2`, `L = 1000`, `m = p*floor((L-1)/p) = 998`.

**BAL-AC family.** For integers `w >= 2` and `1 <= t <= w-1`, let

`S_{w,t} := A^{t+1} C^{t+1} (AC)^{w-t-1}` (circular), of even length
`h = 2w`.

Pair counts (Lemma BAL-AC): `N_A = N_C = w` (`delta_A = delta_C = 0`),
`f_AA = f_CC = t`, `f_AC = f_CA = w - t`; the pairs `AA`, `CC` are absent
from the run word `P = AC` (`n_AA = n_CC = 0`), with
`delta_AA = delta_CC = p*t = 2t`. [proved algebra; finite-checked in verifier
block B]

Because `n_AA = 0` and `f_AA = t >= 1`, the single-`AA` meter is **route A**
(Lemma PM(5)), not route D. The correct precision is
`|z_hat - f_AA/h| <= f_AA/(3h^2) = t/(3h^2)`.

The combined meter uses `Q = {AA,CC}`, `f_Q = 2t`, `n_Q = 0`, also route A,
with the same PM(5) precision `|z_hat - f_Q/h| <= f_Q/(3h^2) = 2t/(3h^2)`
and the Lemma-CMB spatial bound.

Define the spatial floor (from the `18*h^3/m` term, common to both route-A
certificates):

`H_spat := 18*ln8192*L/(m*c_B) = 8,532,377.87...`.

## 3. Corrected thresholds

**Single AA (route A, PM(5)).** Lemma PM(5)/Lemma CMB give the Bernstein
sufficient count

`B_single(h,t) = ln8192 * ( 54*rho^2*h^4/(m*t^2) + 18*h^3/m
                 + 2*(R^2+1)*h^2/t )`.

The certificate is within budget `c_B*h^4/L` iff `B_single(h,t) <= c_B*h^4/L`.

**Combined AA+CC (route A, PM(5)).** With `f_Q = 2t` and the finite channel
value `V2(Q) = 1.1130441254945858` (Lemma CMB; merged
bal-combined-pair-budget-506.md),

`B_comb(h,t) = ln8192 * ( 54*V2(Q)*h^4/(m*(2t)^2) + 18*h^3/m
                + 2*(2*R^2+1)*h^2/(2t) )`.

The certificate is within budget iff `B_comb(h,t) <= c_B*h^4/L`.

Let `t*_single(h,L)` and `T_comb(h,L)` be the least `t` satisfying the
respective inequalities (or `None` if none with `t <= w-1`).

## 4. Corrected boundary

**Proposition BAL-BOUNDARY6 (corrected BAL-AC certified subclass).**
[proved algebraic reduction + finite arithmetic; finite-checked in verifier]

(A) *Spatial obstruction (both types).* If `h < H_spat`, then the
`18*h^3/m*ln8192` term alone exceeds `c_B*h^4/L` for both certificates, so
neither the single-AA nor the combined AA+CC route-A certificate exists,
regardless of `t`. (The variant's smaller "route-D floor" `H_D` is invalid
for this family.)

(B) *Domination (combined over single).* At every checked `h >= H_spat`
(including `h = 10_000_000` and `h = 8,600,000`), the corrected single-AA
threshold exceeds the combined threshold:

`t*_single(h,L) > T_comb(h,L)`.

Hence the combined AA+CC certificate dominates: every `t` passing the
combined certificate also passes the single certificate's budget inequality
is false in the other direction; rather, the combined certificate requires the
weaker (smaller) threshold, so it certifies a strictly larger subclass.
Concretely at `(h,L) = (10^7,1000)`:

`t*_single = 13927...` (verifier block C: `13000 <= t*_single <= 15000`),
`T_comb = 6967...` (verifier block C: `6500 <= T_comb <= 7500`).

The variant's claimed `t*_D = 3008` is not a valid route-A threshold.

(C) *Union certified subclass.* For `h >= H_spat`, the certified BAL-AC
subclass reduces to the combined condition:

`{ S_{w,t} : 2w >= H_spat and t >= T_comb(2w,L) }`,

because the single-AA condition `t >= t*_single` is stricter and is
subsumed. The single-AA meter contributes no additional genomes beyond those
already certified by the combined meter.

(D) *No new closure.* This is a correction of an existing certificate
comparison. It does not close BAL, XREP-RM, or milestone 2, and gives no
general lower bound.

## 5. Verifier

[verify_506_bal_pairmeter_boundary6.py](verify_506_bal_pairmeter_boundary6.py)
(stdlib, `python3 -I`). Blocks: [A] constants and spatial obstruction;
[B] BAL-AC family identities; [C] corrected thresholds at `h=10^7`;
[D] obstruction band and domination; [L] local links. `--mutate` catches
all five blocks.

Run: `python3 -I docs/research/verify_506_bal_pairmeter_boundary6.py`.

## 6. Ledger

- **Question.** Correct the BAL-AC pair-meter certified-subclass comparison:
  single `AA` is route A (not route D); derive the corrected threshold and
  state the certified subclass and obstruction band (#506 M2, epsilon=1/20).
- **Result.** Spatial obstruction for `h < H_spat = 8,532,377.87...` for
  both certificates. At `h = 10^7`, corrected single-AA threshold
  `t*_single` is in `[13000,15000]` and combined threshold `T_comb` is in
  `[6500,7500]`, so `t*_single > T_comb`: combined dominates. Union
  certified subclass reduces to the combined condition. The variant's
  `3008` route-D threshold is invalid for this family.
- **Epistemic class.** [proved] route-A classification of `AA` (`n_AA=0`),
  PM(5) margin, spatial obstruction algebra. [finite-checked] threshold
  intervals, domination at checked `h`, BAL-AC identities, channel constants.
- **Assumptions.** Scope lock of #506 M2; imported Lemma PM/CMB/BAL-AC;
  `epsilon = 1/20` exact channel; BAL-AC family only.
- **Evidence.** This note and
  `python3 -I docs/research/verify_506_bal_pairmeter_boundary6.py`
  (`--mutate` catches all 5 blocks).
- **Failed approaches.** The unmerged variant's route-D classification of
  `AA` and its `3008` threshold (audit R-SEL-2, blocking): invalid because
  `AA` is route A.
- **Recommended next packet.** A non-pair-indicator statistic for the
  obstructed regime `h < H_spat`, or a combined route-D channel if a sharper
  variance bound for `Z_AA + Z_CC` is derived. Neither closes M2.
- **Branch and commit.** `research/506-s51-bal-pairmeter-boundary6-20261231`,
  based on `origin/optimal-noisy`.
