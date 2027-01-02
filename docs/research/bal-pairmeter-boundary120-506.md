# BAL pair-meter boundary 120: exact true-ln midpoint threshold `t>=40093` for the B117 bound package on BAL-AC (ln-uncertainty band closed) (#506 M2, epsilon=1/20)

**Status (BOUNDARY-120).** Exact small checked step closing the B119 ln-uncertainty band for the named midpoint BAL-AC family `S_{2t,t}` (`h=4t`, fixed `L=1000,m=998`), under the B117 proved-bound package. Using the exact-ln-free rational threshold condition `N(Q,eps;S) < B(t) iff ln8192 < B(t)/prefactor(Q,eps;S)` and a tight rational atanh bracket for `ln8192 = 13*ln2` (`n=4` terms: `LN8192_LOWER = 13*S_4`, `LN8192_UPPER = 13*(S_4 + 9/(4*9*3^9))`), the AA/CC count instance is certified for every integer `t >= 40093` (`N_upper < B`) and obstructed at `t = 40092` (`N_lower > B`), with AA/CC count the bottleneck among all 24 `F_CMB^{count,delta}` instances. By the B119 algebraic monotonicity (independent of the positive ln constant), this extends to all integers `t >= m=998`: certification for all `t >= 40093`, genuine lower-bound obstruction for all integers `m <= t <= 40092`. No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of common length L, the estimator receives neither h nor B, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. Only the M2 BAL pair-meter budget question below is in scope.

"BAL" here means the balanced-letter dominant-run single-letter-obstructed family in the XREP-RM sense ([bal-meter-506.md](bal-meter-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)): `P=AC`, `p=2`, `delta_A=delta_C=0`.

## 0. Question

Boundary 119 proved the B117 proved-bound sufficient-condition threshold for the midpoint BAL-AC family: upper-bound ratio (using `ln8192 < 91/10`) certifies all 24 `F_CMB^{count,delta}` instances for `t >= 40292` and fails at `t=40291` for AA/CC count, while a coarse lower bound (`ln8192 > 26/3`) gave a genuine obstruction at `t=39000`. It left an ln-uncertainty band `39001 <= t <= 40291` for the true `N` and recommended closing that band by a tighter rational ln bracket or an exact-ln-free reformulation of the AA/CC count threshold.

This note closes that band for the named family/bound package: it gives the exact-ln-free rational threshold function and the resulting true-N integer boundary `t=40093` (certified) / `t=40092` (genuine obstruction). No closure claim.

## 1. Sources

- [bal-pairmeter-boundary119-506.md](bal-pairmeter-boundary119-506.md) (B119 threshold, monotonicity, ln-uncertainty band).
- [bal-pairmeter-boundary117-506.md](bal-pairmeter-boundary117-506.md) (exact block variance for AA/CC, even-block bound for AC/CA, certified point `t=50000`, obstruction point `t=25000`).
- [bal-pairmeter-boundary116-506.md](bal-pairmeter-boundary116-506.md) (generic 0/1 range bound and midpoint certification context).
- [bal-pairmeter-boundary99-506.md](bal-pairmeter-boundary99-506.md) (`F_CMB^{count,delta}` definition and exact direct Lemma-CMB formula).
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

**B117 proved bound package (named).** [imported from B117, used as in B119] For integer `t >= m`:
- `V_{AA}(S_{2t,t}) = V_{CC}(S_{2t,t}) = 3/16 - (m^2 - 1)/(12*m*t)` (exact B117 block identity);
- `V_{AC}(S_{2t,t}), V_{CA}(S_{2t,t}) <= (m/4 + 1)^2 / m^2 = 251001/3984016` (B117 even-block bound);
- `V_Q(S_{2t,t}) <= max(rho_Q,1-rho_Q)^2` for the remaining 10 subsets (0/1 range bound, B116).

Write `prefactor(Q,eps;S)` for the bracket `2*(3*V2(Q)/m + V_Q^bound)/eps^2 + 2*(|Q|*R^2+1)/(3*eps)`, so `N_bound = prefactor * ln8192` and `N_lower/upper = prefactor * LN8192_LOWER/UPPER`.

## 3. Tight rational ln bracket (proved)

**Lemma B120-LN.** [proved rational arithmetic] Let
`S_4 := 2*sum_{j=0}^{3} 1/((2j+1)*3^(2j+1)) = 2/3 + 2/81 + 2/1215 + 2/15309`
and `T_4 := 9/(4*9*3^9) > 0` (the standard geometric tail bound for the atanh series `ln2 = 2*sum_{j>=0} 1/((2j+1)*3^(2j+1))`: remainder `< 2/((2n+1)*3^(2n+1)) * sum_{k>=0} 1/9^k = T_n`, here `n=4`). Then

`LN8192_LOWER := 13*S_4 < ln8192 < 13*(S_4 + T_4) =: LN8192_UPPER`.

Numerically `LN8192_LOWER = 9.010751845319746...` and `LN8192_UPPER = 9.01091696242588...` (display only; the proof uses the rational inequalities).

*Proof.* Positivity of the omitted tail gives the lower bound. The geometric tail bound gives the upper bound. The verifier checks the rational identities and the coarse-anchor inequalities `26/3 < LN8192_LOWER < LN8192_UPPER < 91/10`. QED.

## 4. Exact-ln-free threshold and true-N boundary (proved)

**Proposition B120-TrueThreshold.** [proved monotonicity + exact rational finite arithmetic] Let `t` be an integer with `t >= m = 998`, and let `S_{2t,t}` be the midpoint BAL-AC word (`h=4t, L=1000, m=998`).

For every fixed instance `(margin,Q)` in the B117 bound package, the ratio `N_bound(Q,eps;S_{2t,t})/B(t) = (ln8192/B4) * (A_Q/t^2 + B_Q/t^3)` is strictly decreasing on integers `t >= m` (B119 monotonicity, independent of the positive ln constant; the verifier rechecks the derivative sign condition `2*A_Q*t + 3*B_Q > 0` at `t=m` and by exact integer evaluation). Moreover the AA/CC count instance is the bottleneck at the boundary.

Consequently:
1. **Genuine obstruction (true N).** For every integer `t` with `m <= t <= 40092`,
   `N_lower({AA},eps_count;S_{2t,t}) := prefactor({AA},eps_count;S_{2t,t}) * LN8192_LOWER > B(t)`,
   hence the true `N({AA},eps_count;S_{2t,t}) > B(t)` for that instance. At `t=40092` the lower-bound ratio is `> 1.000017235` (and the upper-bound ratio is also `> 1.000035559`).
2. **Certified infinite tail (true N upper bound).** For every integer `t >= 40093`, every applicable `(Q,eps) ∈ F_CMB^{count,delta}(S_{2t,t})` satisfies
   `N_upper(Q,eps;S_{2t,t}) := prefactor(Q,eps;S_{2t,t}) * LN8192_UPPER < B(t)`.
   The bottleneck is the `{AA},{CC}` count margin; at `t=40093` its upper-bound ratio is `< 0.999985949`.
3. **Exact-ln-free reformulation.** For the AA/CC count instance, `N({AA},eps_count;S_{2t,t}) < B(t)` is equivalent to the rational inequality `ln8192 < B(t)/prefactor({AA},eps_count;S_{2t,t})`. The verifier certifies `B(40092)/prefactor(...) < LN8192_LOWER` and `LN8192_UPPER < B(40093)/prefactor(...)`.

*Proof.* (1),(2) By B119 monotonicity it suffices to check the boundary integers `t=40092` (lower-bound obstruction, AA/CC count) and `t=40093` (upper-bound certification, all 24 instances); the verifier evaluates these exactly as rational numbers. The AA/CC bottleneck is certified by checking that the AA/CC count ratio is maximal among the 24 instances at both boundary points under the corresponding ln bound. (3) Rearrangement of `prefactor * ln8192 < B(t)`; the two rational comparisons are checked directly. QED.

**Remark (relation to B119).** B119 used the coarse bracket `26/3 < ln8192 < 91/10`, which yields a sufficient-condition threshold at `t=40292/40291` and a lower-bound obstruction at `t=39000`, leaving the band `39001..40291` unresolved for the true `N`. The present note supplies the tight bracket needed to close that band at `t=40092/40093` for the same named bound package.

## 5. What this does not show

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No claim for non-midpoint BAL-AC words, non-BAL words, other run words, other alphabets, other read lengths, or other noise rates.
- No claim that the B117 bound package is tight: a stronger `V_Q` bound or a different statistic could move the true threshold.
- No claim outside the direct Lemma-CMB count/delta family `F_CMB^{count,delta}`, and no claim about different statistics, concentration inequalities, or certificates.
- No claim that the estimator knows `t`, `h`, `B`, or `V_Q(S)`; these are mathematical certificate bounds.
- No Lean proof.

## 6. Verifier

[verify_506_bal_pairmeter_boundary120.py](verify_506_bal_pairmeter_boundary120.py) (stdlib, `python3 -I`, exact `fractions.Fraction`). It checks: [0] sharp rational `ln8192` bracket (`n=4` atanh partial sum + geometric tail) and coarse-anchor inequalities; [A] midpoint family structural identities and constant `rho_Q`; [B] B117 block/even bound identities and direct window-sum consistency at `t=40092,40093`; [C] algebraic monotonicity of the ratio for every instance for `t>=m`; [D] true-N boundary (`N_lower>B` at `t=40092` for AA/CC count, `N_upper<B` at `t=40093` for all 24 instances), AA/CC bottleneck, and exact-ln-free rational-threshold comparisons; [E] infinite-tail sanity checks; [L] local links and no-closure markers.

## 7. Ledger

- Question: pick one concrete remaining BAL pair-meter gap/boundary not yet certified on optimal-noisy (B119 recommended closing the ln-uncertainty band or extending the monotone-ratio threshold); give an exact certified subclass or a fail-closed obstruction with explicit witness/constants (#506 M2).
- Result: for the midpoint BAL-AC family `S_{2t,t}` (`L=1000,m=998`) under the B117 proved-bound package, the exact-ln-free AA/CC count condition is `ln8192 < B(t)/prefactor(...)`; with the tight rational bracket `13*S_4 < ln8192 < 13*(S_4+T_4)` (`n=4` atanh terms) this gives a genuine true-N obstruction at `t=40092` (`N_lower/B > 1.000017235` for AA/CC count) and certification of all 24 `F_CMB^{count,delta}` instances for every integer `t>=40093` (`N_upper/B < 0.999985949` at the bottleneck, monotone decreasing in `t>=m`). This closes the B119 ln-uncertainty band for this named family/bound package.
- Epistemic class: proved algebraic monotonicity + exact rational finite arithmetic (atanh series partial-sum/tail bracket; direct window sums only as consistency checks).
- Assumptions: scope lock of #506 M2; imported Lemma PM/CMB formula shape and `F_CMB^{count,delta}` family from B99/B117/B119; midpoint BAL-AC family `S_{2t,t}`, `t>=m`; standard geometric tail bound for `ln2 = 2*artanh(1/3)`.
- Evidence: this note; `python3 -I docs/research/verify_506_bal_pairmeter_boundary120.py`; `python3 scripts/check-research-docs.py`.
- Failed approaches: none (this packet records a proved threshold boundary for the named bound package).
- Recommended next packet: extend the same monotone-ratio/true-ln-bracket threshold argument to other explicit midpoint/near-midpoint BAL-AC families under the B117 bound package (e.g. the B103/B110 small-r families or a parametrized near-midpoint family), without claiming milestone-2 closure.
- Branch and commit: `506-s51-bal-pairmeter-boundary120-20270102` (this commit).
