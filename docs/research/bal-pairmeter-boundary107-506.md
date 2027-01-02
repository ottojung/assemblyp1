# BAL pair-meter boundary 107: proved contiguous-block bound certifies the B98/B99 middle-gap delta-precision margin for `Q={AA,AC,CA}` at `h=500000,t=125000` on BAL-AC (#506 M2, epsilon=1/20)

**Status (BOUNDARY-107).** Exact small checked step (proved generic
spatial-variance upper bound for a contiguous `t`-block, applied to the open
delta-precision margin for the run-singleton complement-of-`CC` instance at the
same explicit B98/B99 middle-gap point). No closure claim for milestone 2.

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

Boundary 106 certified the `Q={AC,CA,CC}` (complement of `AA`) delta-precision
margin at the B98/B99 middle-gap point by the proved B104 contiguous-`t`-block
bound. Boundary 105 certified the symmetric run-singleton
`Q={AA,AC,CA}` (complement of `CC`) count margin at the same point, and
recommended certifying or fail-closing its delta-precision margin. The two
run-singleton 3-pair complements `Q={AC,CA,CC}` (certified in B106) and
`Q={AA,AC,CA}` (still open for the delta form) share the same contiguous-block
spatial structure, with the bad set a single contiguous block of `t`
pair-positions; only the loose B98 generic bound `V_Q <= t^2/(h*m)` was
recorded for the symmetric delta form (giving ratio `4.2666369971960325 > 1`).
This note certifies the `Q={AA,AC,CA}` delta-precision margin at the same
explicit point by the same proved contiguous `t`-block range bound. No closure
claim.

## 1. Sources

- [bal-pairmeter-boundary106-506.md](bal-pairmeter-boundary106-506.md)
  (AA-complement delta-precision certificate at the same point; B106
  recommendation).
- [bal-pairmeter-boundary105-506.md](bal-pairmeter-boundary105-506.md)
  (CC-complement count-margin certificate at the same point; B105
  recommendation).
- [bal-pairmeter-boundary104-506.md](bal-pairmeter-boundary104-506.md)
  (AA-complement count-margin certificate at the same point).
- [bal-pairmeter-boundary99-506.md](bal-pairmeter-boundary99-506.md) (all-subset
  actual-`V_Q` obstruction at `h=10000,t=3000`, and the
  `h=500000,t=125000` actual-`V_Q` contrast/witness values).
- [bal-pairmeter-boundary98-506.md](bal-pairmeter-boundary98-506.md) (combined
  route-A + delta-precision four-certificate union boundary; B98 middle-gap
  witness at `h=500000,t=125000`, run-singleton delta ratio
  `4.2666369971960325`).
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
counts are `f_AA=f_CC=t`, `f_AC=f_CA=w-t`. Deltas are
`delta_AA=delta_CC=2t`, `delta_AC=delta_CA=-2t` [B99/B98].

**Named certificate instance.** `Q := {AA,AC,CA}` (complement of `CC`),
`|Q|=3`, `f_Q = h - f_CC = h - t = 375000`, signed delta
`delta_Q = delta_AA + delta_AC + delta_CA = 2t - 2t - 2t = -2t`,
so `|delta_Q| = 2t = 250000`, delta-precision margin
`eps_delta(Q) := |delta_Q|/(3*h^2) = 2t/(3*h^2) = 1/3000000`.
The finite channel constant is `V2(Q)=1.0938656134488238` [B84/B91/B99 finite
evaluation, exact for this 3-complement class].

The direct Lemma-CMB Bernstein sufficient count is

`N(Q,eps;S) := (2*(3*V2(Q)/m + V_Q(S))/eps^2 + 2*(|Q|*R^2+1)/(3*eps)) * ln8192`,

and the M2 budget is `B := c_B*h^4/L`.

**Actual spatial variance.** [imported definition] For window length `m`,
`V_Q(S) := (1/h) sum_{s=0}^{h-1} (cnt_Q(s,m)/m - f_Q/h)^2`,
where `cnt_Q(s,m)` counts window positions whose cyclic pair lies in `Q`.
Since the pair indicator is 0/1, `V_Q(S)=V_{Q^c}(S)` for the complement
`Q^c`; here `Q^c = {CC}`.

## 3. Proved spatial-variance bound at the middle-gap point

Fix the explicit B98/B99 point
`h=500000, w=250000, t=125000, r=w-t=125000, L=1000, m=998`.

**Proposition B107 (proved contiguous `t`-block range bound for `V_Q` at
`h=500000,t=125000`).** [proved combinatorial bound, imported from B105]
For `S=S_{250000,125000}` and `Q={AA,AC,CA}` (complement of `CC`), the bad set
`Q^c={CC}` is the contiguous block of `t=125000` pair-positions
`{125001,125002,...,250000}` in the `C`-run (cyclically, a single block,
since `t <= h/4` and `m << t,h-t`). For a window of even length `m`, let
`C(s)` be the number of `CC` pairs in the window starting at `s`. Then
`0 <= C(s) <= m` (the block is larger than the window and so is its
complement), while `m*f_CC/h = m*t/h = 249.5`. The centered count for `Q` is

`D_Q(s) = cnt_Q(s,m) - m*f_Q/h = (m - C(s)) - m*(h-t)/h = m*t/h - C(s) = 249.5 - C(s)`,

so `D_Q(s) in [249.5 - 998, 249.5] = [-748.5, 249.5]`. Hence

`V_Q(S) <= (748.5)^2 / m^2 = 0.5625 = 9/16`,

stronger than the B98 generic spatial bound `V_Q <= t^2/(h*m) = 31.312625250501002`
by a factor `> 55`.

*Proof reference.* The `CC` pairs occupy exactly the `t` consecutive positions
`125001,...,250000` of the circular word `A^{t+1}C^{t+1}(AC)^{r-1}`; the
intersection-count range `[0,m]` follows from `m=998 <= t=125000` and
`m <= h-t=375000`. The centered count and its range are integer/half-integer
arithmetic reproduced by this note's verifier.

## 4. Certified point (delta-precision margin)

**Proposition B107-Cert (B98/B99 middle-gap point certified by a proved bound,
run-singleton delta-precision margin).** [proved bound + finite arithmetic] For
`S=S_{250000,125000}`, `h=500000`, `L=1000`, `m=998`,
`Q={AA,AC,CA}`, delta-precision margin `eps=2t/(3*h^2)=1/3000000`, the
imported proved bound of Proposition B107 gives

`N(Q,eps;S) <= (2*(3*V2(Q)/m + (748.5)^2/m^2)/eps^2 + 2*(|Q|*R^2+1)/(3*eps)) * ln8192
 = 91768905662216.83`,

while the M2 budget is `B = c_B*h^4/L = 1190476190476190.5`, so the proved
bound ratio is `N/B <= 0.07708588075626213 <= 1`.

For comparison (imported/checked): B98's generic bound gave delta-precision
ratio `4.2666369971960325 > 1` for the same point/instance (the run-singleton
delta form), while the actual-`V_Q` evaluation gives ratio
`0.0259033538216732...` for this same certificate instance. The proved bound
here closes that bound-form gap at this explicit point for the run-singleton
delta-precision margin without using the actual-`V_Q` window-sum evaluation as
the certificate input.

*Proof.* Substitute the constants above. The spatial-variance term dominates in
this bound (`(748.5)^2/m^2 = 0.5625`, while `3*V2(Q)/m = 0.003288173...`),
but the total is still far below the budget. The finite arithmetic is checked by
the verifier. QED.

## 5. What this does not show

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No certification of any other middle-gap point, and no general formula
  covering all `h,t` (this is one explicit point; the argument uses its
  arithmetic, e.g. `t=w/2` with `t` and `h-t` both at least `m`, and imports
  the contiguous-block bound for this point).
- No claim that the estimator knows this bound or `V_Q(S)`; this is a
  mathematical certificate bound for the named point/instance.
- No claim for the count margin (certified in B105), for the symmetric
  `Q={AC,CA,CC}` delta margin at this point (certified in B106), for other
  Q/margins, for non-BAL-AC words, for other run words `P != AC`, for larger
  alphabets, for `L!=1000`, or for other noise rates.
- No obstruction claim (this is a positive certificate for one point/instance).
- No Lean proof.

## 6. Verifier

[verify_506_bal_pairmeter_boundary107.py](verify_506_bal_pairmeter_boundary107.py)
(stdlib, `python3 -I`). It checks: [A] the structural identities for
`S_{250000,125000}` (`h,w,t,r`, pair counts, `f_Q`, `delta_Q`,
`eps_delta`, `V2(Q)`); [B] the proved contiguous-block range bound
(`V_Q <= (748.5)^2/m^2`) and that it is stronger than the B98 generic bound;
[C] the proved-bound CMB delta-precision certificate ratio `<= 1` for the named
point/instance; [D] the B98 generic bound-form delta ratio is reproduced as
`> 1` and the proved bound is strictly stronger (and the actual-`V_Q`
window-sum is `<=` proved bound and gives ratio consistent with the B106
actual-`V_Q` contrast class); [E] exact structural sanity (`C(s)` range,
`D_Q(s)` range, mean zero); [L] local links and no-closure markers.

## 7. Ledger

- Question: pick one concrete remaining BAL pair-meter gap/boundary not yet
  certified on optimal-noisy (B106 recommended certifying or fail-closing
  another explicit middle-gap point/certificate-form; the run-singleton
  `Q={AA,AC,CA}` delta-precision margin at `h=500000,t=125000` was open, with
  only the loose B98 generic bound `t^2/(h*m)` recorded); give an exact
  certified subclass or fail-closed obstruction with explicit
  witness/constants (#506 M2).
- Result: certified the explicit B98/B99 middle-gap point
  `S_{250000,125000}` (`h=500000,t=125000`, `L=1000`, `m=998`) for
  `Q={AA,AC,CA}` (complement of `CC`), delta-precision margin
  `eps_delta=|delta_Q|/(3*h^2)=2t/(3*h^2)=1/3000000`
  (`|delta_Q|=250000`, `f_Q=375000`) by the proved contiguous-`t`-block range
  bound `V_Q(S) <= (748.5)^2/m^2 = 0.5625` (stronger than B98's generic
  `t^2/(h*m)=31.312625250501002`). The resulting direct Lemma-CMB bound-form
  ratio is `<= 0.07708588075626213 <= 1` (budget
  `B=c_B*h^4/L=1190476190476190.5`, proved-bound
  `N<=91768905662216.83`), while B98's generic bound gave
  `4.2666369971960325 > 1` for the same point/instance. The actual `V_Q` is
  `0.18683466733467066...` (window-sum consistency check only).
- Epistemic class: proved combinatorial range bound (contiguous `t`-block) plus
  finite arithmetic evaluation for the delta-precision margin; actual-`V_Q`
  window-sum used only as a consistency check.
- Assumptions: scope lock of #506 M2; imported Lemma-PM/CMB formula shape,
  B98/B99 middle-gap point context, and contiguous-block structure of the `CC`
  pair positions.
- Evidence: this note, `python3 -I docs/research/verify_506_bal_pairmeter_boundary107.py`.
- Failed approaches: none (certified point note; no closure attempted).
- Recommended next packet: certify or fail-close another explicit B98/B99
  middle-gap point/certificate-form still open (e.g. a non-middle-gap point, or
  a different margin/certificate form at a point where no proved non-actual-`V_Q`
  bound is yet recorded) by a proved non-actual-`V_Q` bound of the same
  interval-intersection shape, or give a fail-closed obstruction where no such
  proved bound exists; keep the actual-vs-proved-bound distinction explicit.
- Branch and commit: `506-s51-bal-pairmeter-boundary107-20270102` (this commit)
