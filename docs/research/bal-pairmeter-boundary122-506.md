# BAL pair-meter boundary 122: exact true-ln midpoint/off-midpoint threshold for the BAL-AC family `S_{4u,u}` under the proved-bound package (B121 method, q=4) (#506 M2, epsilon=1/20)

**Status (BOUNDARY-122).** Exact small checked step extending the B121 true-ln threshold argument to the fixed-ratio off-midpoint BAL-AC family `S_{4u,u}` (`w=4u`, `h=8u`, fixed `L=1000,m=998`), under an explicit proved-bound package. For the delta-margin bottleneck instance the exact-ln-free sufficient condition is `ln8192 < B(u)/prefactor(...)`; a tight rational atanh bracket (`n=5` terms, `LN8192_LOWER_5 < ln8192 < LN8192_UPPER_5`) gives a genuine true-N obstruction at `u=40458` (`N_lower/B > 1.000019829`) and certification of all 24 `F_CMB^{count,delta}` instances for every integer `u >= 40459` (`N_upper/B < 0.999972063` at the bottleneck, monotone decreasing in `u>=m`). The n=4 bracket also resolves this threshold (unlike B121 q=3, where n=4 left a 1-point uncertainty). The bottleneck is the delta margin on the 3-set `{AC,CA,CC}` (and symmetrically `{AA,AC,CA}`). No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of common length L, the estimator receives neither h nor B, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. Only the M2 BAL pair-meter budget question below is in scope.

"BAL" here means the balanced-letter dominant-run single-letter-obstructed family in the XREP-RM sense ([bal-meter-506.md](bal-meter-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)): `P=AC`, `p=2`, `delta_A=delta_C=0`.

## 0. Question

Boundary 121 closed the B119 ln-uncertainty band for the fixed-ratio off-midpoint family `S_{3u,u}` (`h=6u`) under the B117 proved-bound package and recommended extending the same monotone-ratio/true-ln-bracket threshold argument to another explicit fixed-ratio BAL-AC family (e.g. `S_{4u,u}` or a parametrized `S_{q*u,u}` threshold table).

This note takes the next fixed-ratio family `S_{4u,u}` (`q=4`, `w=4u`, `h=8u`) and gives the exact true-ln threshold under a named proved-bound package. No closure claim.

## 1. Sources

- [bal-pairmeter-boundary121-506.md](bal-pairmeter-boundary121-506.md) (true-ln threshold for `S_{3u,u}`, q=3; method template).
- [bal-pairmeter-boundary120-506.md](bal-pairmeter-boundary120-506.md) (true-ln threshold for the midpoint `S_{2t,t}` family).
- [bal-pairmeter-boundary119-506.md](bal-pairmeter-boundary119-506.md) (monotone-ratio threshold shape).
- [bal-pairmeter-boundary117-506.md](bal-pairmeter-boundary117-506.md) (contiguous-block variance identity proof; even/odd block bound pattern).
- [bal-pairmeter-boundary116-506.md](bal-pairmeter-boundary116-506.md) (generic 0/1 range bound).
- [bal-pairmeter-boundary99-506.md](bal-pairmeter-boundary99-506.md) (`F_CMB^{count,delta}` definition and exact direct Lemma-CMB formula).
- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) (Lemma CMB Bernstein formula shape).
- [bal-meter-506.md](bal-meter-506.md) (Lemma PM, `V_Q` definition, BAL witness).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock).

## 2. Setup

Use Lemma PM/CMB notation [imported]. Fix `rho = 3307/3136`, `R = 59/56`, `c_B = 1/52500`, `p = 2`, `L = 1000`, `m = p*floor((L-1)/p) = 998`.

**Family `S_{4u,u}`.** [B120/B121 notation, q=4] For integer `u >= 1`, let `S_{4u,u} := A^{u+1} C^{u+1} (AC)^{3u-1}` (circular), so `w = 4u`, `h = 2w = 8u`, `r = w-u = 3u`. Pair counts are `f_AA = f_CC = u`, `f_AC = f_CA = 3u`; deltas (series convention, B99/B117/B120/B121) are `delta_AA = delta_CC = 2u`, `delta_AC = delta_CA = -2u`. The pair densities are constant in `u`: `rho_AA=rho_CC=1/8`, `rho_AC=rho_CA=3/8`.

**Named certificate family `F_CMB^{count,delta}(S)`.** [imported from B99/B117/B121] For each non-empty proper `Q ⊂ {AA,AC,CA,CC}` (`14` subsets), the count margin is `eps_count(Q) = f_Q/(3h^2) = rho_Q/(24*u)` and the delta margin is `eps_delta(Q) = |delta_Q|/(3h^2) = |delta_Q/u|/(192*u)` when `delta_Q != 0` (`24` applicable instances total). The direct Lemma-CMB Bernstein sufficient count is

`N(Q,eps;S) := (2*(3*V2(Q)/m + V_Q(S))/eps^2 + 2*(|Q|*R^2+1)/(3*eps)) * ln8192`,

with budget `B(u) := c_B*h^4/L = c_B*4096*u^4/L = 128*u^4/1_640_625`.

Write `prefactor(Q,eps;S)` for the bracket `2*(3*V2(Q)/m + V_Q^bound)/eps^2 + 2*(|Q|*R^2+1)/(3*eps)`, so `N_bound = prefactor * ln8192`.

## 3. Proved bound package (q=4)

**Lemma B122-Block (contiguous-block variance identity).** [proved, B117/B121] Let `h >= 2`, `m >= 1`, and let a cyclic contiguous block of size `t` satisfy `m <= t <= h-m`. For the cyclic window indicator `X_s` and `mu = E_s[X_s] = mt/h`,

`(1/h) sum_{s=0}^{h-1} (X_s/m - mu/m)^2 = (t/h)(1-t/h) - (m^2 - 1)/(3*m*h)`.

*Proof.* Identical to B117/B121: `|I_i|=m`, and for distinct block positions at cyclic distance `d` the overlap count is `max(m-d,0)` because `d <= t-1` and the gap has size `h-t >= m`. The pair count gives the displayed variance. QED.

**Proposition B122-Bounds (proved bounds for `S_{4u,u}`, `u>=m`).** [proved] For integer `u>=m`, `S=S_{4u,u}`, `h=8u`:

1. **AA/CC exact.** `V_{AA}(S)=V_{CC}(S)= (1/8)(7/8) - (m^2-1)/(24*m*u) = 7/64 - (m^2-1)/(24*m*u)`.
   *Proof.* AA positions are `{0,...,u-1}` and CC positions are `{u+1,...,2u}`, contiguous blocks of size `u`; apply Lemma B122-Block with `t=u`, `h=8u`.
2. **CA pure-odd-block bound.** `V_{CA}(S) <= 9/64`.
   *Proof.* `S_{4u,u}` has `CA` positions `{2u+1,2u+3,...,8u-1}`, a contiguous odd block of size `3u=r`, complementary odd residues `{1,3,...,2u-1}` of size `u`. A window of even length `m` contains `m/2` odd positions, so `cnt_{CA}(s,m)=m/2-e_bad(s)`, `e_bad(s) in {0,...,m/2}` (since `u>=m>=m/2`). The mean is `m*rho_CA = 3m/8`, hence `D_{CA}(s)=m/8-e_bad(s) in [-3m/8,m/8]` and `V_{CA} <= (3m/8)^2/m^2 = 9/64`.
3. **AC singleton+even-block bound.** `V_{AC}(S) <= 9/64`.
   *Proof.* `AC` positions are `{u} union {2u+2,2u+4,...,8u-2}` (one singleton plus an even block of size `3u-1`). The bad even residues outside this even block are `{0,2,...,2u}` of size `u+1`, so `cnt_{AC}(s,m)=1_{u in W(s)} + m/2-e_bad(s)`, `e_bad(s) in {0,...,m/2}`. With mean `3m/8`, `D_{AC}(s)=1_{u in W(s)} + m/8-e_bad(s) in [-3m/8, 1+m/8]`; since `3m/8 >= 1+m/8` for `m>=4` (and `m=998`), `|D_{AC}(s)| <= 3m/8` and `V_{AC} <= 9/64`.
4. **Other subsets.** `V_Q(S) <= max(rho_Q,1-rho_Q)^2` (0/1 range bound, B116).

The verifier also checks these bounds against direct window-sum computations at sampled `u` values (consistency check only).

## 4. Tight rational ln bracket (proved)

**Lemma B122-LN.** [proved rational arithmetic; n=5 atanh terms] Let
`S_5 := 2*sum_{j=0}^{4} 1/((2j+1)*3^(2j+1))` and
`T_5 := 2/((11)*3^(11)) * 9/8` (geometric tail bound for `ln2 = 2*artanh(1/3)`).
Then
`LN8192_LOWER_5 := 13*S_5 < ln8192 < 13*(S_5 + T_5) =: LN8192_UPPER_5`.
Numerically `9.010898616080754 < ln8192 < 9.010913626726765` (display only).
The n=4 bracket also resolves this q=4 threshold (documentary check in verifier), unlike B121 q=3.

*Proof.* Positive omitted tail and geometric tail bound, exactly as in B120/B121. QED.

## 5. Exact-ln-free threshold and true-N boundary (proved)

**Proposition B122-TrueThreshold.** [proved monotonicity + exact rational finite arithmetic] Let `u` be an integer with `u >= m = 998`, and let `S_{4u,u}` be the family above (`h=8u, L=1000, m=998`).

For every fixed instance `(margin,Q)` in the bound package of Section 3, the ratio `N_bound(Q,eps;S_{4u,u})/B(u)` has the B119 algebraic form `(ln8192/B4) * (A_Q/u^2 + B_Q/u^3)` with `B4 = c_B*4096/L = 128/1_640_625 > 0` and is strictly decreasing on integers `u >= m` (the verifier certifies `A_Q>0` and `2*A_Q*m + 3*B_Q > 0`, hence `2*A_Q*u+3*B_Q > 0` for all `u>=m`).

Moreover the bottleneck among all 24 instances is the delta margin on `Q = {AC,CA,CC}` (equivalently `{AA,AC,CA}` by the A<->C symmetry of the family and constants). Consequently:

1. **Genuine obstruction (true N).** For every integer `u` with `m <= u <= 40458`,
   `N_lower({AC,CA,CC},eps_delta;S_{4u,u}) := prefactor(...) * LN8192_LOWER_5 > B(u)`,
   hence the true `N({AC,CA,CC},eps_delta;S_{4u,u}) > B(u)`. At `u=40458` the lower-bound ratio is `> 1.000019829` (and the upper-bound ratio is also `> 1.000021495`).
2. **Certified infinite tail (true N upper bound).** For every integer `u >= 40459`, every applicable `(Q,eps) ∈ F_CMB^{count,delta}(S_{4u,u})` satisfies
   `N_upper(Q,eps;S_{4u,u}) := prefactor(...) * LN8192_UPPER_5 < B(u)`.
   At `u=40459` the bottleneck upper-bound ratio is `< 0.999972063`.
3. **Exact-ln-free reformulation.** For the bottleneck instance, `N({AC,CA,CC},eps_delta;S_{4u,u}) < B(u)` is equivalent to the rational inequality `ln8192 < B(u)/prefactor({AC,CA,CC},eps_delta;S_{4u,u})`. The verifier certifies `B(40458)/prefactor(...) < LN8192_LOWER_5` and `LN8192_UPPER_5 < B(40459)/prefactor(...)`.

*Proof.* (1),(2) By the B119 monotonicity shape (algebraic in `u`, independent of the positive ln constant) it suffices to check the boundary integers `u=40458` (lower-bound obstruction) and `u=40459` (upper-bound certification), together with the decreasing condition at `u=m`. The verifier evaluates these exactly as rational numbers and checks the bottleneck over all 24 instances at both boundary points. (3) Rearrangement. QED.

**Remark (q=4 vs q=3).** The q=4 family has densities `1/8,3/8,3/8,1/8` (more off-midpoint than q=3's `1/6,1/3,1/3,1/6`). The proved AC/CA bound becomes `9/64` (larger than q=3's `1/9`) and the AA/CC block variance approaches `7/64` (smaller than q=3's `5/36`). The bottleneck remains the delta margin on `{AC,CA,CC}`, and the threshold shifts to `40458/40459`.

## 6. What this does not show

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No claim for q=2 (B120), q=3 (B121), other fixed-ratio families, a parametrized `S_{q*u,u}` theorem over all q, non-fixed-ratio BAL-AC families, non-BAL words, other run words, other alphabets, other read lengths, or other noise rates.
- No claim that the proved-bound package is tight for this family.
- No claim outside the direct Lemma-CMB count/delta family `F_CMB^{count,delta}`, and no claim about different statistics, concentration inequalities, or certificates.
- No claim that the estimator knows `u`, `h`, `B`, or `V_Q(S)`.
- No Lean proof.

## 7. Verifier

[verify_506_bal_pairmeter_boundary122.py](verify_506_bal_pairmeter_boundary122.py) (stdlib, `python3 -I`, exact `fractions.Fraction`). It checks: [0] sharp rational `ln8192` bracket (`n=4,n=5` atanh partial sum + geometric tail) and coarse anchors; [A] family structural identities and constant densities; [B] B122 block/odd/even bounds and direct window-sum consistency at sampled `u`; [C] algebraic monotonicity of the ratio for every instance for `u>=m`; [D] true-N boundary (`N_lower>B` at `u=40458` for the bottleneck, `N_upper<B` at `u=40459` for all 24 instances), bottleneck identity, exact-ln-free rational-threshold comparisons, and n=4 resolution; [E] infinite-tail sanity checks; [L] local links and no-closure markers.

## 8. Ledger

- Question: pick one concrete remaining BAL pair-meter gap/boundary not yet certified on optimal-noisy (B121 recommended extending the monotone-ratio/true-ln-bracket threshold to another explicit fixed-ratio BAL-AC family, e.g. `S_{4u,u}`); give an exact certified subclass or a fail-closed obstruction with explicit witness/constants (#506 M2).
- Result: for the fixed-ratio off-midpoint BAL-AC family `S_{4u,u}` (`h=8u, L=1000, m=998`) under the B122 proved-bound package (general block identity for AA/CC, pure-odd-block bound for CA, singleton+even-block bound for AC, 0/1 range for others), the true-ln bracket `LN8192_LOWER_5 < ln8192 < LN8192_UPPER_5` (`n=5` atanh terms) gives a genuine true-N obstruction at `u=40458` for the delta margin of `Q={AC,CA,CC}` (`N_lower/B > 1.000019829`) and certification of all 24 `F_CMB^{count,delta}` instances for every integer `u>=40459` (`N_upper/B < 0.999972063` at the bottleneck, monotone decreasing in `u>=m`). The n=4 bracket also resolves this threshold.
- Epistemic class: proved algebraic monotonicity + exact rational finite arithmetic (atanh series partial-sum/tail bracket; direct window sums only as consistency checks).
- Assumptions: scope lock of #506 M2; imported Lemma PM/CMB formula shape and `F_CMB^{count,delta}` family from B99/B117/B121; family `S_{4u,u}`, `u>=m`; standard geometric tail bound for `ln2 = 2*artanh(1/3)`.
- Evidence: this note; `python3 -I docs/research/verify_506_bal_pairmeter_boundary122.py`; `python3 scripts/check-research-docs.py`.
- Failed approaches: none needed; the n=4 bracket already resolves this q=4 threshold (recorded as a documentary check).
- Recommended next packet: extend the same monotone-ratio/true-ln-bracket threshold argument to another explicit fixed-ratio BAL-AC family (e.g. `S_{5u,u}` or a parametrized `S_{q*u,u}` threshold table under the same bound package), without claiming milestone-2 closure.
- Branch and commit: `506-s51-bal-pairmeter-boundary122-20270102` (this commit).
