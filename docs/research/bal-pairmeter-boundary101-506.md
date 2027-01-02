# BAL pair-meter boundary 101: proved odd-block spatial-variance bound certifies the B98/B99 middle-gap point `h=500000,t=125000` for the CA-complement count certificate on BAL-AC (#506 M2, epsilon=1/20)

**Status (BOUNDARY-101).** Exact small checked step (proved generic
spatial-variance upper bound, stronger than the B98 spatial bound, certifying
one explicit B98/B99 middle-gap point for one explicit named CMB certificate
instance: the CA-complement symmetric counterpart of the B100 AC-complement
point). No closure claim for milestone 2.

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

Boundary 98 left a fail-closed middle-gap witness at `h=500000,t=125000` for
the four route-A/delta 3-complement bound-form certificates (all four ratios
`1.896..., 1.896..., 4.267..., 4.267... > 1` under the generic bound
`V_Q <= r^2/(h*m)`). Boundary 99 showed that this bound-form gap is not an
actual-`V_Q` obstruction at that point (best actual ratio
`0.003973604736898166...` for `Q={AA,CA,CC}`, count margin; next
`0.003973665169...` for `Q={AA,AC,CC}`, count margin), and recommended
certifying the point by a proved (non-actual-`V_Q`) bound stronger than the B98
spatial bound for an explicit named Q/margin. Boundary 100 certified the
`Q={AA,CA,CC}` (complement of `AC`) count-margin instance by a proved even-block
range bound.

This note certifies the symmetric `Q={AA,AC,CC}` (complement of `CA`) count-margin
instance at the same explicit point by a proved odd-block range bound of the
same interval-intersection shape. No closure claim.

## 1. Sources

- [bal-pairmeter-boundary100-506.md](bal-pairmeter-boundary100-506.md)
  (AC-complement proved-bound certificate at the same point; B99/B98 context).
- [bal-pairmeter-boundary99-506.md](bal-pairmeter-boundary99-506.md) (all-subset
  actual-`V_Q` CMB obstruction at `h=10000,t=3000`, and the
  `h=500000,t=125000` actual-`V_Q` contrast/witness values).
- [bal-pairmeter-boundary98-506.md](bal-pairmeter-boundary98-506.md) (combined
  route-A + delta-precision four-certificate union boundary; B98 middle-gap
  witness at `h=500000,t=125000`).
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
counts are `f_AA=f_CC=t`, `f_AC=f_CA=w-t`.

**Named certificate instance.** `Q := {AA,AC,CC}` (complement of `CA`),
`|Q|=3`, `f_Q = h - f_CA = w+t = 375000`, count margin
`eps_count(Q) := f_Q/(3*h^2) = 1/2000000`. The finite channel constant is
`V2(Q)=1.0938656134488238` [B84/B91/B99 finite evaluation, exact for this
3-complement class; equals the A<->C-symmetric AC-complement value].

The direct Lemma-CMB Bernstein sufficient count is

`N(Q,eps;S) := (2*(3*V2(Q)/m + V_Q(S))/eps^2 + 2*(|Q|*R^2+1)/(3*eps)) * ln8192`,

and the M2 budget is `B := c_B*h^4/L`.

**Actual spatial variance.** [imported definition] For window length `m`,
`V_Q(S) := (1/h) sum_{s=0}^{h-1} (cnt_Q(s,m)/m - f_Q/h)^2`,
where `cnt_Q(s,m)` counts window positions whose cyclic pair lies in `Q`.

## 3. Proved spatial-variance bound at the middle-gap point

Fix the explicit B98/B99 point
`h=500000, w=250000, t=125000, r=w-t=125000, L=1000, m=998`.

**Proposition B101 (proved odd-block range bound for `V_Q` at
`h=500000,t=125000`).** [proved combinatorial bound]
For `S=S_{250000,125000}` and `Q={AA,AC,CC}`,

`V_Q(S) <= (m/2 - 0.5)^2 / m^2 = (249.5)^2 / 998^2 = 0.0625`.

In particular `V_Q(S) <= 0.0625`, which is stronger than the B98 generic
spatial bound `V_Q <= r^2/(h*m) = 31.312625...` by a factor `> 501`.

*Proof.* Let `W(s) = {s, ..., s+m-1} mod h` be the window. In
`S_{w,t} = A^{t+1} C^{t+1} (AC)^{w-t-1}` the CA-pair positions are exactly
the contiguous odd block `Aset_CA := {2t+1 + 2*j : j=0,...,r-1} = {2t+1,2t+3,...,h-1}`
(size `r`, every odd residue from `2t+1` through `h-1`): the boundary
`(2t+1,2t+2)=(C,A)` gives `2t+1`, the `AC` tail gives
`(2t+3,2t+4),...,(h-1,0)=(C,A)`, and no other position is `CA` (the `A`-run,
`C`-run, and `AC` tail positions give `AA,AC,CC,AC` only). This identity is
checked by the verifier on the explicit word.

For `Q = {AA,AC,CC}` (complement of CA), the centered window count is
`D(s) := cnt_Q(s,m) - m*f_Q/h = m - k(s) - m*(h-r)/h = m*r/h - k(s)`,
where `k(s) := |Aset_CA ∩ W(s)|`.

Because `m=998` is even, every contiguous window contains exactly `m/2=499`
odd integers. Since `Aset_CA` is exactly the odd integers in the cyclic
interval `[2t+1,h-1]`, we have `k(s) = m/2 - e_bad(s)`, where
`e_bad(s) := |W(s) ∩ {1,3,...,2t-1}|` is the number of odd indices of `W(s)`
falling in the complementary contiguous odd block `B_o := {1,3,...,2t-1}` of
size `t=125000` (on the `w=250000` odd residues). Therefore
`D(s) = m*r/h - k(s) = e_bad(s) - m/2 * (t/w) = e_bad(s) - 249.5`.

The count `e_bad(s)` is an integer intersection size, so
`0 <= e_bad(s) <= min(m/2, t) = 499`. This gives
`-249.5 <= D(s) <= 249.5`, hence `D(s)^2 <= (249.5)^2`.

Therefore `V_Q(S) = (1/h) sum_s (D(s)/m)^2 <= (249.5)^2 / m^2 = 0.0625`. QED.

*Remark (why this is non-actual-`V_Q` and non-generic-B98).* The bound uses only
the structural odd-block decomposition of this explicit word and the trivial
range of an intersection count; it does not evaluate window sums over `s`, and
it is much stronger than the B98 generic spatial bound `V_Q <= r^2/(h*m)`
because it exploits the odd spacing of CA positions in the tail. It is slightly
tighter than B100 because the CA position set is a pure contiguous odd block
(no singleton). The actual `V_Q` is `0.06233366733466961...` (consistency check,
verifier), which lies below the proved range bound.

## 4. Certified point

**Proposition B101-Cert (B98/B99 middle-gap point certified by a proved bound,
CA-complement count margin).** [proved bound + finite arithmetic] For
`S=S_{250000,125000}`, `h=500000`, `L=1000`, `m=998`, `Q={AA,AC,CC}`, count
margin `eps=1/2000000`, the proved bound of Proposition B101 gives

`N(Q,eps;S) <= (2*(3*V2(Q)/m + (249.5)^2/m^2)/eps^2 + 2*(|Q|*R^2+1)/(3*eps)) * ln8192
 = 4.742544246356819e12`,

while the M2 budget is `B = c_B*h^4/L = 1.1904761904761905e15`, so the proved
bound ratio is `N/B <= 0.003983737166939728 <= 1`.

For comparison (imported/checked): B98's generic bound gave ratio
`1.896283124431474 > 1` for the same point (and `4.2666369971960325` for the
delta-precision form of the AC-complement analogue), while B99's actual-`V_Q`
evaluation gave ratio `0.003973665168886481...` for this same certificate
instance. The proved bound here closes that bound-form gap at this explicit
point for the CA-complement count margin without using the actual-`V_Q`
window-sum evaluation as the certificate input.

*Proof.* Substitute the constants above. The spatial-variance term dominates in
this bound (`(249.5)^2/m^2 = 0.0625`, while `3*V2(Q)/m = 0.003288173...`),
but the total is still far below the budget. The finite arithmetic is checked by
the verifier. QED.

## 5. What this does not show

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No certification of any other middle-gap point, and no general formula
  covering all `h,t` (this is one explicit point; the argument uses its
  arithmetic, e.g. `t=w/2` and `m` even).
- No claim that the estimator knows this bound or `V_Q(S)`; this is a
  mathematical certificate bound for the named point/instance.
- No claim for the delta-precision margin at this point, for other Q/margins,
  for non-BAL-AC words, for other run words `P != AC`, for larger alphabets,
  for `L!=1000`, or for other noise rates.
- No obstruction claim (this is a positive certificate for one point/instance).
- No Lean proof.

## 6. Verifier

[verify_506_bal_pairmeter_boundary101.py](verify_506_bal_pairmeter_boundary101.py)
(stdlib, `python3 -I`). It checks: [A] the structural identities for
`S_{250000,125000}` (`h,w,t,r`, pair counts, `f_Q`, `eps_count`, `V2(Q)`);
[B] the proved odd-block interval-intersection bound (`m` even, `e_bad` range,
`D(s) in [-249.5,249.5]`, `V_Q <= (249.5)^2/m^2`);
[C] the proved-bound CMB certificate ratio `<= 1` for the named point/instance;
[D] the B98 generic bound-form ratio is reproduced as `> 1` and the proved
bound is strictly stronger (and the actual-`V_Q` window-sum is `<=` proved
bound and matches B99's reported value up to tolerance);
[E] exact structural sanity (`k(s)` range, mean zero of `D(s)`);
[L] local links and no-closure markers.

## 7. Ledger

- Question: pick one concrete remaining BAL pair-meter gap/boundary not yet
  certified on optimal-noisy (B100 recommended certifying the
  `h=500000,t=125000` delta-precision margin for the same Q, or the symmetric
  `Q={AA,AC,CC}` count margin, by a proved non-actual-`V_Q` bound); give an
  exact certified subclass or fail-closed obstruction with explicit
  witness/constants (#506 M2).
- Result: certified the explicit B98/B99 middle-gap point
  `S_{250000,125000}` (`h=500000,t=125000`, `L=1000`, `m=998`) for
  `Q={AA,AC,CC}` (complement of `CA`), count margin
  `eps=f_Q/(3*h^2)=1/2000000`, by a proved odd-block range bound
  `V_Q(S) <= (249.5)^2/m^2 = 0.0625` (stronger than B98's generic
  `r^2/(h*m)=31.312625...`). The resulting direct Lemma-CMB bound-form ratio is
  `<= 0.003983737166939728 <= 1` (budget `B=c_B*h^4/L=1.1904761904761905e15`,
  proved-bound `N<=4.742544246356819e12`), while B98's generic bound gave
  `1.896283124431474 > 1` for the same point/instance. The actual `V_Q` is
  `0.06233366733466961...` (window-sum consistency check only).
- Epistemic class: proved combinatorial range bound (odd-block decomposition)
  plus finite arithmetic evaluation; actual-`V_Q` window-sum used only as a
  consistency check.
- Assumptions: scope lock of #506 M2; imported Lemma-PM/CMB formula shape and
  B98/B99/B100 middle-gap point context.
- Evidence: this note, `python3 -I docs/research/verify_506_bal_pairmeter_boundary101.py`.
- Failed approaches: none (certified point note; no closure attempted).
- Recommended next packet: certify or fail-close another explicit B98/B99
  middle-gap point/certificate-form still open (e.g. the `h=500000,t=125000`
  delta-precision margin for `Q={AA,CA,CC}` or for `Q={AA,AC,CC}`, at this
  same point) by a proved non-actual-`V_Q` bound of the same
  interval-intersection shape, or give a fail-closed obstruction where no such
  proved bound exists; keep the actual-vs-proved-bound distinction explicit.
- Branch and commit: `bal-pairmeter-boundary101-506` (this commit)
