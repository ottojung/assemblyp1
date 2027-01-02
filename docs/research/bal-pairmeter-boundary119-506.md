# BAL pair-meter boundary 119: proved upper-bound midpoint threshold `t>=40292` for the B117 bound package on BAL-AC, and fail-closed AA/CC-count obstruction at `t=40291` (#506 M2, epsilon=1/20)

**Status (BOUNDARY-119).** Exact small checked step: for the midpoint BAL-AC family `S_{2t,t}` (`h=4t`, fixed `L=1000,m=998`), the B117 proved-bound package (exact block variance for `{AA},{CC}`, even-block bound for `{AC},{CA}`, 0/1 range bound for the other 10 subsets, `ln8192 < 91/10`) certifies all 24 applicable direct Lemma-CMB count/delta instances for every integer `t >= 40292` (`h >= 161168`), by an explicit monotone-ratio argument. At `t=40291` the same sufficient condition fails for the two run-singleton count margins `{AA},{CC}` (upper-bound ratio `1.000024788148176... > 1`); this is a fail-closed obstruction for that named sufficient condition. A stronger proved lower-bound obstruction (`ln8192 > 26/3`, exact block `V_Q`) gives `N > B` for `{AA},{CC}` count at `t=39000` (ratio `1.016134393434968... > 1`). No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of common length L, the estimator receives neither h nor B, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. Only the M2 BAL pair-meter budget question below is in scope.

"BAL" here means the balanced-letter dominant-run single-letter-obstructed family in the XREP-RM sense ([bal-meter-506.md](bal-meter-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)): `P=AC`, `p=2`, `delta_A=delta_C=0`.

## 0. Question

Boundary 117 proved the exact contiguous-block variance identity for the run-singleton pair sets `{AA},{CC}` on the midpoint BAL-AC family and certified all 24 applicable direct Lemma-CMB count/delta instances at `h=200000,t=50000`, while giving a fail-closed run-singleton count obstruction at `h=100000,t=25000`. It recommended determining the exact midpoint threshold `t` at which all 24 `F_CMB^{count,delta}` instances pass under these proved bounds (or exhibiting the last midpoint `t` with an obstruction), keeping actual-`V_Q` and proved-bound classes explicit.

This note gives that threshold for the B117 proved-bound sufficient condition: for integer `t >= m = 998`, the condition certifies all 24 instances iff `t >= 40292` under `ln8192 < 91/10` (and the AA/CC count instance is the bottleneck). It also records the lower-ln genuine obstruction at `t=39000`. No closure claim.

## 1. Sources

- [bal-pairmeter-boundary117-506.md](bal-pairmeter-boundary117-506.md) (exact block variance for AA/CC, even-block bound for AC/CA, certified point `t=50000`, obstruction point `t=25000`).
- [bal-pairmeter-boundary116-506.md](bal-pairmeter-boundary116-506.md) (generic 0/1 range bound and midpoint certification context).
- [bal-pairmeter-boundary99-506.md](bal-pairmeter-boundary99-506.md) (`F_CMB^{count,delta}` definition and exact direct Lemma-CMB formula).
- [bal-pairmeter-boundary100-506.md](bal-pairmeter-boundary100-506.md) (even-block decomposition pattern).
- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) (Lemma CMB Bernstein formula shape).
- [bal-meter-506.md](bal-meter-506.md) (Lemma PM, `V_Q` definition, BAL witness).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock).

## 2. Setup

Use Lemma PM/CMB notation [imported]. Fix `rho = 3307/3136`, `R = 59/56`, `c_B = 1/52500`, `p = 2`, `L = 1000`, `m = p*floor((L-1)/p) = 998`.

**Midpoint BAL-AC family.** For integers `t >= 1`, set `w := 2t` and take
`S_{2t,t} := A^{t+1} C^{t+1} (AC)^{t-1}` (circular), `h = 4t`, `r = w-t = t`.
Pair counts are `f_AA = f_CC = f_AC = f_CA = t`; deltas are
`delta_AA = delta_CC = 2t`, `delta_AC = delta_CA = -2t`. Therefore
`rho_Q = f_Q/h = |Q|/4` is constant in `t` for every subset `Q`.

**Named certificate family `F_CMB^{count,delta}(S)`.** [imported from B99/B117] For each non-empty proper `Q ⊂ {AA,AC,CA,CC}` (`14` subsets), the count margin is `eps_count(Q) = f_Q/(3h^2) = |Q|/(48*t)` and the delta margin is `eps_delta(Q) = |delta_Q|/(3h^2) = |delta_Q/t|/(48*t)` when `delta_Q != 0` (`24` applicable instances total). The direct Lemma-CMB Bernstein sufficient count is

`N(Q,eps;S) := (2*(3*V2(Q)/m + V_Q(S))/eps^2 + 2*(|Q|*R^2+1)/(3*eps)) * ln8192`,

with budget `B(t) := c_B*h^4/L = 256*t^4/52500000`.

**Rational logarithm bounds.** [proved, as in B117] `ln8192 = 13 ln 2 < 91/10` and `ln8192 > 26/3`.

**B117 proved bound package (named).** For integer `t >= m`:
- `V_{AA}(S_{2t,t}) = V_{CC}(S_{2t,t}) = 3/16 - (m^2 - 1)/(12*m*t)` (exact B117 block identity);
- `V_{AC}(S_{2t,t}), V_{CA}(S_{2t,t}) <= (m/4 + 1)^2 / m^2 = 251001/3984016` (B117 even-block bound; the structural decomposition is the same for all `t>=1`, since `AC` positions are `{t} union {2t+2,...,4t-2}` and `CA` positions are `{2t+1,...,4t-1}`);
- `V_Q(S_{2t,t}) <= max(rho_Q,1-rho_Q)^2` for the remaining 10 subsets (0/1 range bound, B116).

## 3. Monotone-ratio form

Write `N_ub` for `N` with `ln8192` replaced by `91/10` and `V_Q` replaced by the B117 bound package. For each fixed instance `(margin,Q)` there are constants `A_Q,B_Q,k_Q` with `k_Q>0` such that

`N_ub(Q,eps;S_{2t,t}) / B(t) = (91/10) * (52500000/256) * (A_Q / t^2 + B_Q / t^3)`,

where `A_Q = 2*(3*V2(Q)/m + V_Q^bound(Q,t-form))/k_Q^2 > 0`, `k_Q = |Q|/48` for count and `k_Q = |delta_Q/t|/48` for delta, and `B_Q` is the explicit linear coefficient (positive for constant-`V_Q` bounds; equal to `-2*(m^2-1)/(12*m*k_Q^2) + 2*(|Q|*R^2+1)/(3*k_Q)` for the AA/CC block formula).

Consequently:
- for constant-`V_Q` bound instances (`AC/CA` even-bound and all 10 0/1-bound subsets), `A_Q>0, B_Q>0`, so the ratio is strictly decreasing for all `t>0`;
- for `AA/CC` block-formula instances, `d/dt (A_Q/t^2 + B_Q/t^3) = -(2*A_Q*t + 3*B_Q)/t^4 < 0` whenever `t > -3*B_Q/(2*A_Q)`. The verifier checks this threshold is `< 700 < m` for both AA/CC count and AA/CC delta.

Therefore, for every fixed instance in the B117 bound package, the upper-bound ratio is strictly decreasing on all integers `t >= m = 998`. The infinite-tail certificate reduces to checking the boundary integer.

## 4. Threshold boundary (proved)

**Proposition B119-Threshold.** [proved monotonicity + exact rational finite arithmetic] Let `t` be an integer with `t >= m = 998`, and let `S_{2t,t}` be the midpoint BAL-AC word (`h=4t, L=1000, m=998`).

1. **Certified infinite tail.** For every integer `t >= 40292`, every applicable `(Q,eps) ∈ F_CMB^{count,delta}(S_{2t,t})` satisfies the B117 proved-bound sufficient condition `N_ub(Q,eps;S_{2t,t}) <= B(t)`. The bottleneck is the `{AA},{CC}` count margin; at `t=40292` its ratio is `14622591947042015625/14622951361521176576 = 0.9999754212080534... < 1`.
2. **Fail-closed sufficient-condition obstruction.** At `t=40291`, the `{AA},{CC}` count-margin upper-bound ratio is `409422301795728609375/409412153226609438976 = 1.000024788148176... > 1`, so the named B117 proved-bound sufficient condition does not certify those two instances.
3. **Genuine lower-bound obstruction (small-t side).** At `t=39000`, the exact-block `AA/CC` count ratio using the proved lower bound `ln8192 > 26/3` is `1.016134393434968... > 1`; hence the true `N({AA}, eps_count; S_{78000,39000}) > B(39000)` for that instance.

*Proof.* (1) By the monotonicity in Section 3, it is enough to check `t=40292` for all 24 instances once the monotonicity threshold is below `m`; the verifier checks this algebraically and evaluates all 24 ratios at `t=40292` exactly. (2) Direct exact evaluation at `t=40291`. (3) Direct exact evaluation with `ln8192 > 26/3` at `t=39000`. QED.

**Remark (ln uncertainty band).** Between `t=39000` (lower-bound obstruction) and `t=40291` (upper-bound sufficient condition fails but lower-bound obstruction has not been established here), this calculation leaves an ln-uncertainty band for the true `N`; no claim is made about the exact true-ln threshold.

## 5. What this does not show

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No claim for non-midpoint BAL-AC words, non-BAL words, other run words, other alphabets, other read lengths, or other noise rates.
- No claim that `t>=40292` is necessary for the true `N` (only for the named upper-bound sufficient condition); and no claim that `t<=40291` makes the true `N>B` except through the explicit lower-bound check at `t<=39000` reported here.
- No claim outside the direct Lemma-CMB count/delta family `F_CMB^{count,delta}`, and no claim about different statistics, concentration inequalities, or certificates.
- No claim that the estimator knows `t`, `h`, `B`, or `V_Q(S)`; these are mathematical certificate bounds.
- No Lean proof.

## 6. Verifier

[verify_506_bal_pairmeter_boundary119.py](verify_506_bal_pairmeter_boundary119.py) (stdlib, `python3 -I`, exact `fractions.Fraction`). It checks: [0] rational `ln8192` bounds; [A] midpoint family structural identities and constant `rho_Q`; [B] B117 block/even bound identities and direct window-sum consistency at `t=40291,40292`; [C] algebraic monotonicity of the upper-bound ratio for every instance for `t>=m`; [D] exact threshold values at `t=40291,40292` and genuine lower-bound obstruction at `t=39000`; [E] infinite-tail sanity checks over larger `t`; [L] local links and no-closure markers.

## 7. Ledger

- Question: pick one concrete remaining BAL pair-meter gap/boundary not yet certified on optimal-noisy (B117 recommended the exact midpoint threshold under the proved bounds); give an exact certified subclass or a fail-closed obstruction with explicit witness/constants (#506 M2).
- Result: for the midpoint BAL-AC family `S_{2t,t}` (`L=1000,m=998`), the B117 proved-bound sufficient condition certifies all 24 `F_CMB^{count,delta}` instances for every integer `t>=40292` (monotone ratio, bottleneck AA/CC count ratio `0.9999754212080534...` at `t=40292`); at `t=40291` the same sufficient condition fails for AA/CC count (ratio `1.000024788148176...`), and at `t=39000` the exact-block lower-ln bound gives a genuine `N>B` obstruction for AA/CC count (ratio `1.016134393434968...`).
- Epistemic class: proved algebraic monotonicity + exact rational finite arithmetic (with direct window sums only as consistency checks).
- Assumptions: scope lock of #506 M2; imported Lemma PM/CMB formula shape and `F_CMB^{count,delta}` family from B99/B117; midpoint BAL-AC family `S_{2t,t}`, `t>=m`.
- Evidence: this note; `python3 -I docs/research/verify_506_bal_pairmeter_boundary119.py`; `python3 scripts/check-research-docs.py`.
- Failed approaches: none (this packet records a proved threshold boundary for the named bound package).
- Recommended next packet: close the ln-uncertainty band by either a tighter rational ln bracket or an exact-ln-free reformulation of the AA/CC count threshold; or extend the same monotone-ratio threshold argument to other explicit midpoint/near-midpoint BAL-AC families under the B117 bound package, without claiming milestone-2 closure.
- Branch and commit: `506-s51-bal-pairmeter-boundary119-20270102` (this commit).
