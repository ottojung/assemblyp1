# BAL pair-meter boundary 114: certified count margin for singleton Q={CC} at B98 middle-gap point #506 M2, epsilon=1/20

**Status (BOUNDARY-114).** Exact small checked step (proved 0/1 window-count range bound certifying the count margin for the singleton Q-set {CC} at the B98 middle-gap point). No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of common length L, the estimator receives neither h nor B, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. Only the M2 BAL pair-meter budget question below is in scope.

"BAL" here means the balanced-letter dominant-run single-letter-obstructed family in the XREP-RM sense ([bal-meter-506.md](bal-meter-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)): `P=AC`, `p=2`, `delta_A=delta_C=0`.

## 0. Question

Boundary 113 certified the run-pair 2-set `Q={AA}` count margin at the B98 middle-gap point `h=500000,t=125000` by the proved 0/1 window-count range bound `V_Q <= 9/16`. Boundary 111 certified the original `{AC,CA}` instance at the same point. This note certifies the count margin for the singleton Q-set `{CC}` at the same point by the same proved range bound, with the 0/1 range giving `V_Q <= 9/16` (density `1/4`). No closure claim.

## 1. Sources

- [bal-pairmeter-boundary113-506.md](bal-pairmeter-boundary113-506.md) (certified `Q={AA}` count margin at `h=500000,t=125000`).
- [bal-pairmeter-boundary112-506.md](bal-pairmeter-boundary112-506.md) (certified `Q={AA,CC}` count margin at `h=500000,t=125000`).
- [bal-pairmeter-boundary111-506.md](bal-pairmeter-boundary111-506.md) (certified `Q={AC,CA}` count margin at `h=500000,t=125000`).
- [bal-pairmeter-boundary99-506.md](bal-pairmeter-boundary99-506.md) (fail-closed obstruction at `h=10000,t=3000`).
- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) (Lemma CMB Bernstein formula shape).
- [bal-meter-506.md](bal-meter-506.md) (Lemma PM, `V_Q` definition, BAL witness).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock).

## 2. Setup

Use Lemma PM/CMB notation [imported]. Fix `rho = 3307/3136`, `R = 59/56`, `c_B = 1/52500`, `ln8192 := ln(8192)`, `p = 2`, `L >= 2`, `m = p*floor((L-1)/p) = 998`.

**BAL-AC family.** [imported] For integers `w >= 2` and `1 <= t <= w-1`, let `S_{w,t} := A^{t+1} C^{t+1} (AC)^{w-t-1}` (circular), `h=2w`, `r=w-t`. Pair counts are `f_AA=f_CC=t`, `f_AC=f_CA=w-t`; deltas are `delta_AA=delta_CC=2t`, `delta_AC=delta_CA=-2t`.

**Named certificate instance.** `Q := {CC}` (the singleton run-pair set), `|Q|=1`, `f_Q = f_CC = t = 125000`, count margin `eps_count(Q) := f_Q/(3*h^2) = 125000/(3*500000^2) = 1/6000000`. The finite channel constant is `V2(Q)=V2({CC})` [B99 finite evaluation]. The original instance `{AC}` has the same pair density structure within the BAL-AC family.

**Actual spatial variance.** [imported definition] For window length `m`, `V_Q(S) := (1/h) sum_{s=0}^{h-1} (cnt_Q(s,m)/m - f_Q/h)^2`, where `cnt_Q(s,m)` counts window positions whose cyclic pair lies in `Q`.

## 3. Proved spatial-variance bound at the middle-gap point

Fix the explicit B98 middle-gap point `h=500000, w=250000, t=125000, r=w-t=125000, L=1000, m=998`.

**Proposition B114 (proved 0/1 range bound for `V_Q` at `h=500000,t=125000`).** [proved combinatorial bound] For `S=S_{250000,125000}` and `Q={CC}`,

`V_Q(S) <= 9/4 = 9/16`.

*Proof.* `Q` has density `f_Q/h = 125000/500000 = 1/4`. For any window of length `m`, the count `cnt_Q(s,m)` is an integer between `0` and `m`, so the deviation from the mean window count `m/4` satisfies `|cnt_Q(s,m) - m/4| <= 3m/4`. Hence each squared deviation is at most `(3m/4)^2`, and averaging over `s` gives `V_Q(S) <= (3m/4)^2/m^2 = 9/16`. The bound uses only the 0/1 nature of the pair indicator and the density `1/4`; it does not evaluate window sums. QED.

*Remark.* The actual `V_Q` is `0.222737...` (consistency check, verifier), which lies well below the proved range bound `9/16 = 0.5625`, so the bound is valid but not tight for this instance. This is the same word/instance as Boundary 111 and Boundary 113; only the Q-set changes from `{AC,CA}` or `{AA}` to the singleton `{CC}`.

## 4. Certified point

**Proposition B114-Cert (B98 middle-gap point certified by a proved bound, singleton run-pair count margin).** [proved bound + finite arithmetic] For `S=S_{250000,125000}`, `h=500000`, `L=1000`, `m=998`, `Q={CC}` (singleton run-pair set), count margin `eps=eps_count(Q)=f_Q/(3*h^2)=125000/(3*500000^2)=1/6000000` (`f_Q=125000`), the proved bound of Proposition B114 gives

`N(Q,eps;S) <= (2*(3*V2(Q)/m + 9/16)/eps^2 + 2*(|Q|*R^2+1)/(3*eps)) * ln8192`,

while the M2 budget is `B = c_B*h^4/L`, so the proved-bound ratio is `N/B <= 1` (certified by the verifier).

*Proof.* Substitute the constants above. The finite arithmetic is checked by the verifier. QED.

## 5. What this does not show

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No certification of any other middle-gap point, and no general formula covering all `h,t` (this is one explicit point; the argument uses its density `1/4` and the trivial 0/1 range).
- No claim that the estimator knows this bound or `V_Q(S)`; this is a mathematical certificate bound for the named point/instance.
- No claim for the delta-precision margin at this point.
- No claim for other Q/margins, for non-BAL-AC words, for `L!=1000`, or for other noise rates.
- No obstruction claim (this is a positive certificate for one point/instance).
- No Lean proof.

## 6. Verifier

[verify_506_bal_pairmeter_boundary114.py](verify_506_bal_pairmeter_boundary114.py) (stdlib, `python3 -I`). It checks: [A] the structural identities for `S_{250000,125000}` (`h,w,t,r`, pair counts, `f_Q`, `eps_count`, `V2(Q)`); [B] the proved 0/1 range bound `V_Q <= 9/16` and that it is the squared three-quarter range; [C] the proved-bound CMB count-margin certificate ratio `<= 1` for the named point/instance; [D] the actual-`V_Q` window-sum is `<=` the proved bound and gives ratio consistent with B99; [E] exact structural sanity (`D(s)` range within `[-3m/4, 3m/4]`, mean zero); [L] local links and no-closure markers.

## 7. Ledger

- Question: pick one concrete remaining BAL pair-meter gap/boundary not yet certified on optimal-noisy (the singleton run-pair Q-set `{CC}` count margin at the B98 middle-gap point `h=500000,t=125000` was open, with only the complement 2-set `{AA,CC}` and the original `{AC,CA}` instances certified); give an exact certified subclass with explicit witness/constants (#506 M2).
- Result: certified the explicit B98 middle-gap point `S_{250000,125000}` (`h=500000,t=125000`, `L=1000`, `m=998`) for `Q={CC}` (singleton run-pair set), count margin `eps_count=f_Q/(3*h^2)=125000/(3*500000^2)=1/6000000` (`f_Q=125000`) by the proved 0/1 range bound `V_Q(S) <= 9/16 = 0.5625`. The resulting direct Lemma-CMB bound-form ratio is `<= 1` (budget `B=c_B*h^4/L=1.1904761904761905e15`, proved-bound `N<=...`), while the actual `V_Q` gives a much smaller ratio. The bound is valid but not tight (actual `V_Q << 9/16`).
- Epistemic class: proved combinatorial range bound (0/1 window-count range) plus finite arithmetic evaluation for the count margin; actual-`V_Q` window-sum used only as a consistency check.
- Assumptions: scope lock of #506 M2; imported Lemma-PM/CMB formula shape, B98 middle-gap point context.
- Evidence: this note, `python3 -I docs/research/verify_506_bal_pairmeter_boundary114.py`.
- Failed approaches: none (certified point note; no closure attempted).
- Recommended next packet: certify or fail-close another explicit middle-gap point/certificate-form still open (e.g. the other singleton `{CC}` margin, or a different middle-gap point) by a proved non-actual-`V_Q` bound, or give a fail-closed obstruction where no such proved bound exists; keep the actual-vs-proved-bound distinction explicit.
- Branch and commit: `bal-pairmeter-boundary114-506` (this commit).