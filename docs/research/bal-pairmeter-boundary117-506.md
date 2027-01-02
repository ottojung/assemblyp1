# BAL pair-meter boundary 117: proved all-24 midpoint certification at `h=200000,t=50000` and run-singleton count obstruction at `h=100000,t=25000` on BAL-AC (#506 M2, epsilon=1/20)

**Status (BOUNDARY-117).** Exact small checked step: proved exact contiguous-block variance identity plus even-block range bound, certifying all 24 applicable direct Lemma-CMB count/delta instances at the explicit midpoint point `h=200000,t=50000`, and a fail-closed obstruction for the two run-singleton count-margin instances at the adjacent midpoint point `h=100000,t=25000` using exact `V_Q`. No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of common length L, the estimator receives neither h nor B, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. Only the M2 BAL pair-meter budget question below is in scope.

"BAL" here means the balanced-letter dominant-run single-letter-obstructed family in the XREP-RM sense ([bal-meter-506.md](bal-meter-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)): `P=AC`, `p=2`, `delta_A=delta_C=0`.

## 0. Question

Boundary 116 certified all 24 applicable instances of the named family `F_CMB^{count,delta}` at the explicit midpoint point `h=500000,t=125000` using the generic 0/1 range bound `V_Q <= max(rho_Q,1-rho_Q)^2`. It recommended obtaining a general `(h,t)` range-bound certificate region, or testing other explicit midpoint/empty-union points.

At the adjacent smaller midpoint `h=200000,t=50000` (`w=100000,t=50000,r=50000`, `h=4t`), the generic 0/1 range bound fails the four singleton count-margin instances (all have density `1/4` and generic bound `9/16`, giving ratio `1.9464 > 1`), while the remaining 20 applicable instances pass the 0/1 bound. At `h=100000,t=25000`, the same four singleton count instances have generic 0/1 ratio `7.7856 > 1`.

This note proves two sharper, non-actual-window-sum bounds for the midpoint BAL-AC family `S_{2t,t}` (exact contiguous-block variance identity for the run-pair singletons `{AA}`,`{CC}`, and an even-block range bound for the alternating-pair singletons `{AC}`,`{CA}`). They certify all 24 applicable instances at `h=200000,t=50000` and give a fail-closed run-singleton count obstruction at `h=100000,t=25000`. No closure claim.

## 1. Sources

- [bal-pairmeter-boundary116-506.md](bal-pairmeter-boundary116-506.md) (generic 0/1 range bound and all-24 midpoint certification at `h=500000,t=125000`).
- [bal-pairmeter-boundary99-506.md](bal-pairmeter-boundary99-506.md) (`F_CMB^{count,delta}` definition and exact actual-`V_Q` obstruction method).
- [bal-pairmeter-boundary100-506.md](bal-pairmeter-boundary100-506.md) (even-block decomposition pattern for the AC complement; here restated with the explicit bound `(m/4+1)^2/m^2`).
- [bal-pairmeter-boundary104-506.md](bal-pairmeter-boundary104-506.md), [bal-pairmeter-boundary105-506.md](bal-pairmeter-boundary105-506.md), [bal-pairmeter-boundary106-506.md](bal-pairmeter-boundary106-506.md), [bal-pairmeter-boundary107-506.md](bal-pairmeter-boundary107-506.md) (contiguous-block pair-set geometry on BAL-AC).
- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) (Lemma CMB Bernstein formula shape).
- [bal-meter-506.md](bal-meter-506.md) (Lemma PM, `V_Q` definition, BAL witness).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock).

## 2. Setup

Use Lemma PM/CMB notation [imported]. Fix `rho = 3307/3136`, `R = 59/56`, `c_B = 1/52500`, `p = 2`, `L = 1000`, `m = p*floor((L-1)/p) = 998`.

**Midpoint BAL-AC family.** For integers `t >= 1`, set `w := 2t` and take
`S_{2t,t} := A^{t+1} C^{t+1} (AC)^{t-1}` (circular), `h = 4t`, `r = w-t = t`.
Pair counts are `f_AA = f_CC = t`, `f_AC = f_CA = t`; deltas are
`delta_AA = delta_CC = 2t`, `delta_AC = delta_CA = -2t`.

**Named points.**
- Certified point: `t = 50000`, `w = 100000`, `h = 200000`, `L = 1000`, `m = 998`; all four pair counts are `50000`, deltas are `+-100000`.
- Obstruction point: `t = 25000`, `w = 50000`, `h = 100000`, `L = 1000`, `m = 998`; all four pair counts are `25000`, deltas are `+-50000`.

**Named certificate family `F_CMB^{count,delta}(S)`.** [imported from B99] For each non-empty proper `Q ⊂ {AA,AC,CA,CC}` (`14` subsets), there is a count-margin instance with `eps_count(Q) := f_Q/(3h^2)`, and a delta-margin instance with `eps_delta(Q) := |delta_Q|/(3h^2)` when `delta_Q != 0` (`24` applicable instances total: `14` count and `10` delta; the four mixed pairs `{AA,AC}`, `{AA,CA}`, `{AC,CC}`, `{CA,CC}` have `delta_Q = 0`). For an instance `(Q,eps)` the direct Lemma-CMB Bernstein sufficient count is

`N(Q,eps;S) := (2*(3*V2(Q)/m + V_Q(S))/eps^2 + 2*(|Q|*R^2+1)/(3*eps)) * ln8192`,

where `V2(Q)` is the exact finite channel constant [B99 exhaustive evaluation] and `V_Q(S) := (1/h) sum_s (cnt_Q(s,m)/m - f_Q/h)^2`. The instance certifies within the M2 budget iff `N(Q,eps;S) <= B := c_B*h^4/L`. Also `V_Q(S) = V_{Q^c}(S)` because the pair indicator is 0/1.

**Rational logarithm bounds.** [proved here from the standard series] From
`ln 2 = 2 * sum_{k>=0} 3^{-(2k+1)}/(2k+1)`:
- upper: the first three terms sum to `842/1215` and the tail is at most `1/6804`, so `ln 2 < 23581/34020 < 7/10`, hence `ln 8192 = 13 ln 2 < 91/10` (same as B116);
- lower: all terms are positive, so `ln 2 > 2/3`, hence `ln 8192 = 13 ln 2 > 26/3`.

The verifier uses `91/10` for upper-bound certification (`N <= B`) and `26/3` for lower-bound failure (`N > B`), with exact `fractions.Fraction` arithmetic throughout.

## 3. Proved bounds for the midpoint BAL-AC family

### 3.1 Exact contiguous-block variance for `Q={AA}` and `Q={CC}`

**Proposition B117-Block (exact block variance).** [proved combinatorial identity] Let `h = 4t`, `m >= 1`, `t >= m`, and let `B = {0,1,...,t-1} ⊂ Z_h` be a cyclic block of `t` consecutive positions. For the cyclic window indicator `X_s := |B ∩ {s,s+1,...,s+m-1}|` (`s ∈ Z_h`) and `mu := E_s[X_s] = mt/h = m/4`,

`(1/h) sum_{s=0}^{h-1} (X_s/m - mu/m)^2 = (1/4)(1 - 1/4) - (m^2 - 1)/(3 m h) = 3/16 - (m^2 - 1)/(12 m t)`.

In particular this value is at most `1/4`. For `S_{2t,t}`, the `AA` pair positions are exactly `{0,...,t-1}` and the `CC` pair positions are exactly `{t+1,...,2t}` (each a cyclic block of `t` consecutive positions), so

`V_{AA}(S_{2t,t}) = V_{CC}(S_{2t,t}) = 3/16 - (m^2 - 1)/(12 m t)`.

*Proof.* Let `I_i := {s ∈ Z_h : i ∈ s+{0,...,m-1}}`, so `|I_i| = m` and `X_s = sum_{i∈B} 1_{i∈s+W}`. Since `t >= m` and `h = 4t` (so `t < h/2`, `m <= h/2`), two distinct positions `i,j ∈ B` at distance `d = |i-j| ∈ {1,...,t-1}` are both covered by a window starting at exactly `max(m-d,0)` starts; and for each `d` there are `2(t-d)` ordered pairs `(i,j)` with `|i-j|=d`. Therefore

`E[X(X-1)] = (1/h) sum_{d=1}^{m-1} 2(t-d)(m-d)`

(since `max(m-d,0)=0` for `d >= m`). Using `sum_{d=1}^{m-1}(m-d) = m(m-1)/2` and `sum_{d=1}^{m-1} d(m-d) = m(m-1)(m+1)/6` gives

`E[X^2] = E[X] + E[X(X-1)] = m^2 t/h - m(m^2-1)/(3h)`.

Subtracting `mu^2 = (mt/h)^2 = m^2 t^2/h^2` and dividing by `m^2` yields

`(t/h)(1 - t/h) - (m^2-1)/(3 m h)`.

For `h=4t` this is `3/16 - (m^2-1)/(12mt)`; the subtraction term is positive, so the value is `< 3/16 < 1/4`. QED.

*Remark.* This is a proved closed-form identity using only the block geometry and the words' pair-position sets; it is not an empirical window-sum evaluation. The verifier's direct window-sum computation is only a consistency check.

### 3.2 Even-block range bound for `Q={AC}` and `Q={CA}`

**Proposition B117-Even (even-block range bound at `t=50000`).** [proved combinatorial bound] For `S_{100000,50000}` (`h=200000,t=50000`, `m=998`) and `Q={AC}` or `Q={CA}`,

`V_Q(S) <= (m/4 + 1)^2 / m^2 = (501/2)^2 / 998^2 = 251001/3984016 < 0.063003`.

*Proof.* Write `h=4t` with `t=50000`, so `h=200000`. The `AC` pair positions are `Aset = {t} ∪ T`, where `T = {2t+2, 2t+4, ..., 4t-2}` is a contiguous block of `t-1` even residues. The even residues in `Z_h` split as `{0,2,...,2t} ⊔ T`, with `{0,2,...,2t}` of size `t+1`. Every window of even length `m=998` contains exactly `m/2 = 499` even positions. Let `e_bad(s)` be the number of even positions of the window in `{0,2,...,2t}` (so `0 <= e_bad(s) <= min(m/2,t+1)=499`), and let `delta_t(s) = 1_{t∈W(s)} ∈ {0,1}`. Then the number of `AC` positions in the window is `k(s) = |T∩W(s)| + delta_t(s) = m/2 - e_bad(s) + delta_t(s)`.

For `Q = {AA,CA,CC} = {AC}^c`, `f_Q/h = 3/4`, so its centered window count is

`D_Q(s) = (m - k(s)) - 3m/4 = m/4 - k(s) = e_bad(s) - delta_t(s) - m/4`.

Thus `-m/4 - 1 <= D_Q(s) <= m/2 - m/4 = m/4`, so `|D_Q(s)| <= m/4 + 1` and `V_Q = V_{Q^c} <= (m/4+1)^2/m^2`.

For `Q={CA}`, the `CA` positions are exactly the `t` odd residues `{2t+1,2t+3,...,4t-1}`; the complementary odd residues `{1,3,...,2t-1}` have size `t`. A window of even length contains `m/2` odd positions, so `cnt_{CA}(s,m) = m/2 - e_odd(s)` with `0 <= e_odd(s) <= m/2`. Since `f_CA/h = 1/4`, `D_{CA}(s) = m/4 - e_odd(s) ∈ [-m/4,m/4]`, giving the same bound (in fact `(m/4)^2/m^2`). QED.

The verifier also checks the pair-position decompositions at `t=50000` and `t=25000` computationally as structural sanity.

## 4. Certified point: all 24 applicable instances pass at `h=200000,t=50000`

**Proposition B117-Cert (all 24 applicable CMB instances certified at `S_{100000,50000}`).** [proved bounds + exact rational finite arithmetic] For `S = S_{100000,50000}` (`h=200000, t=50000, L=1000, m=998`), every applicable `(Q,eps) ∈ F_CMB^{count,delta}(S)` satisfies

`N(Q,eps;S) <= B = c_B*h^4/L = 640000000000000/21 = 30476190476190.476...`

when the spatial variance is replaced by the following proved upper bounds (with `ln 8192` replaced by `91/10`):

- `V_Q <= 3/16 - (m^2-1)/(12mt) = 37092999/199600000 = 0.185836668336673...` for `Q ∈ {{AA},{CC}}` (both count and delta margins);
- `V_Q <= (m/4+1)^2/m^2 = 251001/3984016 = 0.063002006016040...` for `Q ∈ {{AC},{CA}}`;
- `V_Q <= max(rho_Q,1-rho_Q)^2` (the B116 0/1 range bound, taking values `1/4` at density `1/2` and `9/16` at densities `1/4,3/4`) for the remaining 10 subsets `Q` (all 3-sets, both run-pair 2-sets `{AA,CC}`,`{AC,CA}`, and the four mixed pairs).

Explicitly:
- Under the generic 0/1 bound alone, exactly the four singleton count-margin instances fail at this point, each with ratio `1.946386981525... > 1`; the remaining 20 applicable instances pass under 0/1 alone (maximum 0/1 ratio `0.48655057386981...` at the four 3-set delta margins).
- After replacing the four singleton count bounds by Propositions B117-Block and B117-Even, all 24 applicable instances pass. Proved-bound ratios are:
  - `{AA}`, `{CC}` count: `0.650740453269666...` (maximum over all 24);
  - `{AA}`, `{CC}` delta: `0.162685365332065...`;
  - `{AC}`, `{CA}` count: `0.228213781819152...`;
  - `{AC}`, `{CA}` delta: `0.057053697469436...`;
  - all other 16 margin instances: `<= 0.486550573869810...`.
  Maximum over all 24 is `0.650740453269666 < 1`.

*Proof.* Substitute the proved bounds into the direct Lemma-CMB formula and compare exact rationals with `B`; the verifier checks all 24 comparisons exactly, using `ln8192 < 91/10`. QED.

## 5. Fail-closed obstruction at `h=100000,t=25000` for the two run-singleton count margins

**Proposition B117-Obstruction.** [proved block identity + exact rational finite arithmetic] Let `S = S_{50000,25000}` (`h=100000, t=25000, L=1000, m=998`). For `Q={AA}` and `Q={CC}`, the count-margin instances `eps_count(Q)=t/(3h^2)=25000/(3*100000^2)=1/1200000` satisfy

`N(Q,eps_count;S) > B = c_B*h^4/L = 40000000000000/21 = 1904761904761.904...`.

Indeed, Proposition B117-Block gives the exact value

`V_{AA}(S) = V_{CC}(S) = 3/16 - (m^2-1)/(12 m t) = 18380499/99800000 = 0.184173336673346...`,

and using the rigorous lower bound `ln 8192 > 26/3` (hence also the exact `ln 8192`) gives

`N(Q,eps_count;S)/B > 2.457218792658... > 1`.

(In fact with the upper bound `ln8192 < 91/10` the ratio is `2.580079732290...`.) Therefore at `S_{50000,25000}` the all-24 certification within the direct CMB count/delta family `F_CMB^{count,delta}` is impossible even when the exact `V_Q(S)` is supplied for these two instances. This is a fail-closed obstruction for those two named instances, not an all-24 obstruction: other instances/margins at this point are not claimed here.

*Proof.* Proposition B117-Block is an exact identity for the contiguous `AA` and `CC` pair blocks; substitute it into `N(Q,eps;S)` and compare in exact rational arithmetic using `ln8192 > 26/3`; the verifier checks the strict inequality. QED.

## 6. What this does not show

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No general theorem for all `(h,t)` or all midpoint `t`: only the two explicit points `t=50000` (certified) and `t=25000` (two-instance obstruction).
- No claim that the certified point is the minimal certified midpoint, nor that `h=100000,t=25000` is an all-24 obstruction, nor a lower bound for all instances, certificates or algorithms.
- No claim outside the direct Lemma-CMB count/delta family `F_CMB^{count,delta}`, and no claim about different statistics, concentration inequalities, or non-BAL-AC words/run words/alphabet/read length/noise rates.
- No claim that the estimator knows the bounds or `V_Q(S)`; these are mathematical certificate bounds.
- No Lean proof.

## 7. Verifier

[verify_506_bal_pairmeter_boundary117.py](verify_506_bal_pairmeter_boundary117.py) (stdlib, `python3 -I`, exact `fractions.Fraction`). It checks: [0] rational upper `ln8192 < 91/10` and lower `ln8192 > 26/3` from the series; [A] structural identities and pair-position block decompositions at `S_{100000,50000}` and `S_{50000,25000}`; [B] Proposition B117-Block formula and its exact agreement with direct window-sum `V_Q` at both points (consistency check only); Proposition B117-Even bound and direct window-sum agreement at `h=200000`; [C] at `h=200000`, exact 0/1-only failure set of 4 singleton count instances and certification of all 24 applicable instances with sharper bounds, maximum ratio `< 1`; [D] at `h=100000`, exact block-formula obstruction for the two run-singleton count instances with strict lower-bound ratio `> 1`; [L] local links and no-closure markers.

## 8. Ledger

- Question: pick one concrete remaining BAL pair-meter gap/boundary not yet certified on optimal-noisy (B116 recommended a range-bound region or other explicit midpoint points); give an exact certified subclass or a fail-closed obstruction with explicit witness/constants (#506 M2).
- Result: proved the exact contiguous-block variance identity `V_Q(S_{2t,t}) = 3/16 - (m^2-1)/(12mt)` for `Q={AA},{CC}` (and the even-block bound `(m/4+1)^2/m^2` for `Q={AC},{CA}`), certified all 24 applicable direct Lemma-CMB count/delta instances at the new explicit midpoint point `S_{100000,50000}` (`h=200000,t=50000,L=1000,m=998`) with maximum proved-bound ratio `0.650740453269666 < 1` (budget `B=640000000000000/21`), and gave a fail-closed obstruction for the two run-singleton count-margin instances `{AA}`,`{CC}` at `S_{50000,25000}` (`h=100000,t=25000`), where exact `V_Q=18380499/99800000` gives `N/B > 2.457218792658 > 1` already with `ln8192 > 26/3`.
- Epistemic class: proved combinatorial block/even-block identities and exact rational finite arithmetic; direct window sums only as consistency checks.
- Assumptions: scope lock of #506 M2; imported Lemma PM/CMB formula shape and `F_CMB^{count,delta}` family from B99; BAL-AC midpoint points.
- Evidence: this note; `python3 -I docs/research/verify_506_bal_pairmeter_boundary117.py`; `python3 scripts/check-research-docs.py`.
- Failed approaches: none (this packet records a positive point, a sharper proved bound, and a two-instance obstruction; the generic 0/1 range bound alone fails at `h=200000` for the four singleton count instances).
- Recommended next packet: determine the exact midpoint threshold `t` at which all 24 `F_CMB^{count,delta}` instances pass under these proved bounds (or exhibit the last midpoint `t` with an obstruction), keeping actual-`V_Q` and proved-bound classes explicit; alternatively extend the closed-form block variance to other pair-subsets/margins on BAL-AC without claiming milestone-2 closure.
- Branch and commit: `506-s51-bal-pairmeter-boundary117-20270102` (this commit).
