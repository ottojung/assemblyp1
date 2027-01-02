# BAL pair-meter boundary 112: certified count margin for complement Q={AA,CC} at B98/B99 middle-gap point #506 M2, epsilon=1/20

**Status (BOUNDARY-112).** Exact small checked step (proved generic spatial-variance upper bound by the trivial 0/1 window-count range, certifying one explicit middle-gap point for the complement CMB certificate instance). No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of common length L, the estimator receives neither h nor B, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. Only the M2 BAL pair-meter budget question below is in scope.

"BAL" here means the balanced-letter dominant-run single-letter-obstructed family in the XREP-RM sense ([bal-meter-506.md](bal-meter-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)): `P=AC`, `p=2`, `delta_A=delta_C=0`.

## 0. Question

Boundary 111 certified the run-pair 2-set `Q={AC,CA}` count margin at the B98/B99 middle-gap point `h=500000,t=125000` by the proved 0/1 range bound `V_Q <= 1/4`. The complement `{AA,CC}` has the same pair density `f_Q/h = 1/2`, the same finite channel constant `V2(Q)=1.1130441254945858`, and the same spatial variance bound `V_Q(S) <= 1/4` by the identical 0/1 window-count argument. This note certifies the count margin for the complement instance by the same proved range bound. No closure claim.

## 1. Sources

- [bal-pairmeter-boundary111-506.md](bal-pairmeter-boundary111-506.md) (certified `Q={AC,CA}` count margin at `h=500000,t=125000`).
- [bal-pairmeter-boundary110-506.md](bal-pairmeter-boundary110-506.md) (certified `Q={AC,CA}` delta-precision margin at `h=500000,t=125000`).
- [bal-pairmeter-boundary99-506.md](bal-pairmeter-boundary99-506.md) (fail-closed obstruction at `h=10000,t=3000`).
- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) (Lemma CMB Bernstein formula shape).
- [bal-meter-506.md](bal-meter-506.md) (Lemma PM, `V_Q` definition, BAL witness).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock).

## 2. Setup

Use Lemma PM/CMB notation [imported]. Fix `rho = 3307/3136`, `R = 59/56`, `c_B = 1/52500`, `ln8192 := ln(8192)`, `p = 2`, `L >= 2`, `m = p*floor((L-1)/p) = 998`.

**BAL-AC family.** [imported] For integers `w >= 2` and `1 <= t <= w-1`, let `S_{w,t} := A^{t+1} C^{t+1} (AC)^{w-t-1}` (circular), `h=2w`, `r=w-t`. Pair counts are `f_AA=f_CC=t`, `f_AC=f_CA=w-t`; deltas are `delta_AA=delta_CC=2t`, `delta_AC=delta_CA=-2t`.

**Named certificate instance.** `Q := {AA, CC}` (the complementary run-pair 2-set, complement of `{AC, CA}`), `|Q|=2`, `f_Q = f_AA + f_CC = t = 250000`, count margin `eps_count(Q) := f_Q/(3*h^2) = 250000/(3*500000^2) = 1/3000000`. The finite channel constant is `V2(Q)=1.1130441254945858` [B99/B110 finite evaluation]. The original instance `{AC, CA}` has the same `f_Q`, the same density, and the same `V_Q`, so the same certificate applies.

The direct Lemma-CMB Bernstein sufficient count is

`N(Q,eps;S) := (2*(3*V2(Q)/m + V_Q(S))/eps^2 + 2*(|Q|*R^2+1)/(3*eps)) * ln8192`,

and the M2 budget is `B := c_B*h^4/L`.

**Actual spatial variance.** [imported definition] For window length `m`, `V_Q(S) := (1/h) sum_{s=0}^{h-1} (cnt_Q(s,m)/m - f_Q/h)^2`, where `cnt_Q(s,m)` counts window positions whose cyclic pair lies in `Q`.

## 3. Proved spatial-variance bound at the middle-gap point

Fix the explicit B98/B99 point `h=500000, w=250000, t=125000, r=w-t=125000, L=1000, m=998`.

**Proposition B112 (proved 0/1 range bound for `V_Q` at `h=500000,t=125000`).** [proved combinatorial bound] For `S=S_{250000,125000}` and `Q={AA,CC}`,

`V_Q(S) <= 1/4`.

*Proof.* `Q` has density `f_Q/h = 250000/500000 = 1/2`. For any window of length `m`, the count `cnt_Q(s,m)` is an integer between `0` and `m`, so the deviation from the mean window count `m/2` satisfies `|cnt_Q(s,m) - m/2| <= m/2`. Hence each squared deviation is at most `(m/2)^2`, and averaging over `s` gives `V_Q(S) <= (m/2)^2/m^2 = 1/4`. The bound uses only the 0/1 nature of the pair indicator and the density `1/2`; it does not evaluate window sums. QED.

*Remark.* The actual `V_Q` is `0.2493326693386758...` (consistency check, verifier), which lies just below the proved range bound `1/4`, so the bound is essentially tight for this instance. This is the same word/instance as Boundary 111; only the Q-set changes from `{AC,CA}` to its complement `{AA,CC}`.

## 4. Certified point

**Proposition B112-Cert (B98/B99 middle-gap point certified by a proved bound, complement run-pair count margin).** [proved bound + finite arithmetic] For `S=S_{250000,125000}`, `h=500000`, `L=1000`, `m=998`, `Q={AA,CC}` (complement of `{AC, CA}`), count margin `eps=eps_count(Q)=f_Q/(3*h^2)=250000/(3*500000^2)=1/3000000` (`f_Q=250000`), the proved bound of Proposition B112 gives

`N(Q,eps;S) <= (2*(3*V2(Q)/m + 1/4)/eps^2 + 2*(|Q|*R^2+1)/(3*eps)) * ln8192
 = 4.109184883998408e13`,

while the M2 budget is `B = c_B*h^4/L = 1.1904761904761905e15`, so the proved bound ratio is `N/B <= 0.034517153025586625 <= 1`.

*Proof.* Substitute the constants above. The finite arithmetic is checked by the verifier. QED.

## 5. What this does not show

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No certification of any other middle-gap point, and no general formula covering all `h,t` (this is one explicit point; the argument uses its density `1/2` and the trivial 0/1 range).
- No claim that the estimator knows this bound or `V_Q(S)`; this is a mathematical certificate bound for the named point/instance.
- No claim for the delta-precision margin at this point (that is Boundary 110 for `Q={AC,CA}`, and the same bound applies to `Q={AA,CC}` by symmetry).
- No claim for other Q/margins, for non-BAL-AC words, for other run words `P != AC`, for larger alphabets, for `L!=1000`, or for other noise rates.
- No obstruction claim (this is a positive certificate for one point/instance).
- No Lean proof.

## 6. Verifier

[verify_506_bal_pairmeter_boundary112.py](verify_506_bal_pairmeter_boundary112.py) (stdlib, `python3 -I`). It checks: [A] the structural identities for `S_{250000,125000}` (`h,w,t,r`, pair counts, `f_Q`, `eps_count`, `V2(Q)`); [B] the proved 0/1 range bound `V_Q <= 1/4` and that it is the squared half-range; [C] the proved-bound CMB count-margin certificate ratio `<= 1` for the named point/instance; [D] the actual-`V_Q` window-sum is `<=` the proved bound and gives ratio `0.03442623255308742` consistent with B99; [E] exact structural sanity (`D(s)` range within `[-m/2,m/2]`, mean zero); [L] local links and no-closure markers.

## 7. Ledger

- Question: pick one concrete remaining BAL pair-meter gap/boundary not yet certified on optimal-noisy (the complement run-pair 2-set `Q={AA,CC}` count margin at the B98/B99 middle-gap point `h=500000,t=125000` was open, with only actual-`V_Q` evidence recorded alongside the certified `Q={AC,CA}` instance); give an exact certified subclass with explicit witness/constants (#506 M2).
- Result: certified the explicit B98/B99 middle-gap point `S_{250000,125000}` (`h=500000,t=125000`, `L=1000`, `m=998`) for `Q={AA,CC}` (complement of `{AC, CA}`), count margin `eps_count=f_Q/(3*h^2)=250000/(3*500000^2)=1/3000000` (`f_Q=250000`) by the proved 0/1 range bound `V_Q(S) <= 1/4`. The resulting direct Lemma-CMB bound-form ratio is `<= 0.034517153025586625 <= 1` (budget `B=c_B*h^4/L=1.1904761904761905e15`, proved-bound `N<=4.109184883998408e13`), while the actual `V_Q` gives ratio `0.03442623255308742`. The bound is essentially tight (actual `V_Q=0.2493326693386758...`).
- Epistemic class: proved combinatorial range bound (0/1 window-count range) plus finite arithmetic evaluation for the count margin; actual-`V_Q` window-sum used only as a consistency check.
- Assumptions: scope lock of #506 M2; imported Lemma-PM/CMB formula shape, B98/B99 middle-gap point context.
- Evidence: this note, `python3 -I docs/research/verify_506_bal_pairmeter_boundary112.py`.
- Failed approaches: none (certified point note; no closure attempted).
- Recommended next packet: certify or fail-close another explicit middle-gap point/certificate-form still open (e.g. a singleton Q-set margin, or a different middle-gap point) by a proved non-actual-`V_Q` bound, or give a fail-closed obstruction where no such proved bound exists; keep the actual-vs-proved-bound distinction explicit.
- Branch and commit: `506-s51-bal-pairmeter-boundary112-20270102` (this commit).