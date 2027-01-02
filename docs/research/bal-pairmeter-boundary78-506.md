# BAL pair-meter boundary 78: full fixed-(h,r) scan of the exact uniform singleton-AC/CA route-D criterion at the h=2,133,096 comparison point, with explicit fail-closed witness at r=1,063,636 and V_union combined comparison (#506 M2, epsilon=1/20)

**Status (BOUNDARY-78).** Exact small checked step: at the boundary31/32 comparison instance `L=1000`, `m=998`, `h=2,133,096=2w` (`w=1,066,548`, just above `H_D`), the exact placement-uniform singleton-`AC`/`CA` route-D criterion (boundary73, Proposition `UNIFORM-PLACEMENT-CERT(1)`) certifies the whole fixed-`(h,r)` BAL P=AC placement class exactly for `1<=r<=1,063,635` (`t=w-r >= 2,913`) and fails from `r=1,063,636` (`t=2,912`) with explicit fail-closed witnesses `T_{w,r}` (singleton-`AC`) and `S_{w,r}` (singleton-`CA`); the V_union sufficient combined `AC+CA` route-D criterion (boundary74, Proposition `COMBINED-TRANS-CERT(1)`) certifies `1<=r<=1,064,972` (`t>=1,576`) and its sufficient bound fails at `r=1,064,973` (`t=1,575`). This closes the parametric-vs-exact gap left open at this comparison point by boundary30/31/32 (whose t_star bounds were empty here) and by boundary73/74 (which checked only `r=33` here). No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of common length L, the estimator receives neither h nor B, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. Only the M2 BAL pair-meter budget question below is in scope.

"BAL" here means the balanced-letter dominant-run single-letter-obstructed family in the XREP-RM sense ([bal-meter-506.md](bal-meter-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)): `P=AC`, `p=2`, `delta_A=delta_C=0`.

## 0. Question

[bal-pairmeter-boundary31-506.md](bal-pairmeter-boundary31-506.md) and [bal-pairmeter-boundary32-506.md](bal-pairmeter-boundary32-506.md) gave the singleton AC/CA parametric route-D boundaries and found the class-level certificate empty at the comparison point `h=2,133,096` (`t_star_AC = 64,492,651 > w-1 = 1,066,547`). [bal-pairmeter-boundary30-506.md](bal-pairmeter-boundary30-506.md) similarly found the combined AC+CA parametric route-D class empty there (`t_star_combD = 1,574,312 > w-1`). [bal-pairmeter-boundary73-506.md](bal-pairmeter-boundary73-506.md) then proved the exact placement-uniform singleton criterion (Lemma PLACEMENT-MAX, Proposition UNIFORM-PLACEMENT-CERT(1)) and showed `r=33` is certified at `h=2,133,096` by that exact criterion, exposing a large parametric-vs-exact gap. [bal-pairmeter-boundary74-506.md](bal-pairmeter-boundary74-506.md) gave the V_union combined sufficient criterion and certified `r=33` at the same point. Boundary73/74 left the full `r`-scan at `h=2,133,096` open.

This note closes that concrete gap: it gives the full fixed-`(h,r)` scan at `L=1000,m=998,h=2,133,096` for the exact singleton placement-uniform criterion and for the V_union combined sufficient criterion, with explicit fail-closed witness at the first singleton failure. No closure claim.

## 1. Sources

- [bal-pairmeter-boundary73-506.md](bal-pairmeter-boundary73-506.md) (Lemma PLACEMENT-MAX, Proposition UNIFORM-PLACEMENT-CERT: exact singleton placement-uniform criterion and witnesses `T_{w,r}`, `S_{w,r}`).
- [bal-pairmeter-boundary74-506.md](bal-pairmeter-boundary74-506.md) (Lemma UNION-TRANS-BOUND, Proposition COMBINED-TRANS-CERT: V_union combined sufficient criterion).
- [bal-pairmeter-boundary71-506.md](bal-pairmeter-boundary71-506.md) and [bal-pairmeter-boundary72-506.md](bal-pairmeter-boundary72-506.md) (clumped/one-gap exact structures).
- [bal-pairmeter-boundary30-506.md](bal-pairmeter-boundary30-506.md), [bal-pairmeter-boundary31-506.md](bal-pairmeter-boundary31-506.md), [bal-pairmeter-boundary32-506.md](bal-pairmeter-boundary32-506.md) (parametric boundaries; comparison point).
- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) (Lemma CMB / combined budget).
- [bal-meter-506.md](bal-meter-506.md) (Lemma PM, BAL witness).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock).

## 2. Setup

Use Lemma PM/CMB notation [imported]. Fix `P=AC`, `p=2`, `rho = 3307/3136`, `R = 59/56`, `c_B = 1/52500`, `ln8192 := ln(8192)`, `L = 1000`, `m = p*floor((L-1)/p) = 998`, `h = 2,133,096 = 2*w`, `w = 1,066,548`. The budget is `B(h,L) := c_B*h^4/L`.

By Lemma BAL-PAC-EXH [imported, boundary32], every BAL P=AC word `S` of length `h` is A/C-only with `f_AA=f_CC=t`, `f_AC=f_CA=r=w-t` for some `0 <= t <= w-1`; for `1<=r<=w-1` the singleton AC/CA route-D and combined AC+CA route-D apply.

For integer `delta`, `f(h,m,delta) := max(0,m-delta0) + max(0,m-(h-delta0))`, `delta0 := min(delta mod h, (-delta) mod h)`. Since `h/2 = 1,066,548 >> m = 998`, we have `f(h,m,d)=max(0,m-d0)` for all relevant `d` in this note.

Singleton (boundary73): `S_max(h,m,r) := sum_{k=1}^{r-1}(r-k) f(h,m,2k)`, `V_max(h,m,r) := r/(h*m) + 2*S_max/(h*m^2) - r^2/h^2`, `eps_AC := 2*t/(3*h^2)`, and
`N_uniform(h,L,r) := ln8192 * (2*(3*rho^2/m + V_max(h,m,r))/eps_AC^2 + 2*(R^2+1)/(3*eps_AC))`.

Combined V_union (boundary74): `S_union(h,m,r) := sum_{k=1}^{2r-1}(2r-k) f(h,m,k)`, `V_union(h,m,r) := 2r/(h*m) + 2*S_union/(h*m^2) - (2r)^2/h^2`, `eps_comb := 4*t/(3*h^2)`, and
`N_comb_uniform(h,L,r) := ln8192 * (2*(3*V2_comb/m + V_union(h,m,r))/eps_comb^2 + 2*(2*R^2+1)/(3*eps_comb))`, with `V2_comb := V2({AC,CA}) = V2({AA,CC}) = 1.1130441254945858...` [imported, boundary30].

Because `m=998`, the overlap sums collapse: `S_max(h,m,r)=r*A(K)-Bsum(K)`, `K=min(r-1,498)`, `A(K)=sum_{k=1}^{K}(m-2k)`, `Bsum(K)=sum_{k=1}^{K}k*(m-2k)`; and `S_union(h,m,r)=2r*Au(J)-Bu(J)`, `J=min(2r-1,997)`, `Au(J)=sum_{k=1}^{J}(m-k)`, `Bu(J)=sum_{k=1}^{J}k*(m-k)`. This makes the full scan O(w) with O(1) work per `r`.

## 3. Full fixed-(h,r) scan at h=2,133,096

**Proposition B78 (full singleton exact scan and combined V_union scan at h=2,133,096).** [finite arithmetic + imported boundary73/boundary74 criteria]

At `L=1000,m=998,h=2,133,096,w=1,066,548`:

1. *Singleton AC/CA exact placement-uniform criterion (exact over placements).* By boundary73 Proposition UNIFORM-PLACEMENT-CERT(1), the whole fixed-`(h,r)` BAL P=AC class is certified by the singleton-AC (equivalently singleton-CA) exact route-D Bernstein certificate iff `N_uniform(h,L,r) <= B(h,L)`. The full scan over `r=1..w-1` gives:
   - pass exactly for `1 <= r <= 1,063,635` (equivalently `2,913 <= t <= 1,066,547`);
   - maximum pass ratio `0.9996746294715355` at `r=1,063,635`, `t=2,913`, `V_max = 0.0006419568619075167`;
   - first fail at `r=1,063,636`, `t=2,912`, `V_max = 0.0006417237410224763`, ratio `1.0003028123700946 > 1`.

2. *Explicit singleton fail-closed witnesses at the first failing r.* By boundary73 Lemma PLACEMENT-MAX(4), `V_AC(T_{w,r}) = V_max(h,m,r)` and `V_CA(S_{w,r}) = V_max(h,m,r)` for `2<=r<=w-1`, where `T_{w,r}=A C^{t+1} A^{t+1} C (AC)^{r-2}` and `S_{w,r}=A^{t+1} C^{t+1} (AC)^{r-1}`. Therefore at `r=1,063,636`, `t=2,912`:
   - `T_{1,066,548,1,063,636}` fails the singleton-`AC` exact route-D Bernstein certificate (ratio `1.0003028123700946 > 1`);
   - `S_{1,066,548,1,063,636}` fails the singleton-`CA` exact route-D Bernstein certificate (same ratio `1.0003028123700946 > 1`).
   Hence the singleton exact route-D certificate is fail-closed for the whole fixed-`(h,r)` class at `r=1,063,636`.

3. *Combined V_union sufficient criterion (sound upper bound, not exact over balanced placements).* By boundary74 Proposition COMBINED-TRANS-CERT(1), `N_comb_uniform(h,L,r) <= B(h,L)` is sufficient to certify every BAL P=AC word in the fixed-`(h,r)` class by the combined `AC+CA` route-D Bernstein certificate using the placement-independent bound `V_trans <= V_union`. The full scan gives:
   - sufficient-pass for `1 <= r <= 1,064,972` (`t >= 1,576`);
   - maximum sufficient-pass ratio `0.9996604516087018` at `r=1,064,972`, `t=1,576`, `V_union = 0.0013195262047168699`;
   - first V_union-bound failure at `r=1,064,973`, `t=1,575`, `V_union = 0.0013185913704583108`, ratio `1.0007297000901698 > 1`.

   The V_union failure is a bound failure only (boundary74 Remark: V_union is exact over all 2r-point transition sets but may be strict over balanced placements); it is not an explicit balanced-word fail-closed witness for the exact combined certificate.

4. *Parametric-vs-exact gap (context).* The boundary31 parametric singleton class-level threshold gave `t_star_AC = 64,492,651 > w-1` (empty) and boundary30 gave `t_star_combD = 1,574,312 > w-1` (empty) at this point. The exact/sufficient scans above certify `r<=1,063,635` (singleton exact) and `r<=1,064,972` (combined V_union sufficient), showing that those parametric spatial-control bounds are far from the exact placement-uniform criteria at this `h`.

*Proof.* (1),(3) are finite scans of the explicit formulas over `r=1..w-1` (verifier block B/C), using the O(1) overlap-sum identities from §2. (2) is boundary73 Lemma PLACEMENT-MAX(4) plus the ratio in (1). (4) is comparison with the cited boundary30/31 constants. QED.

## 4. What this does not show

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No lower bound or impossibility for any statistic or algorithm; "fail-closed" is only for the exact singleton route-D Bernstein certificate form at the displayed witnesses.
- The combined V_union result is only a sufficient bound; this note does not identify the exact balanced-placement maximum of `V_trans` at `h=2,133,096`, and does not give a fail-closed balanced-word witness for the exact combined certificate at `r>=1,064,973`.
- No claim about other channels, non-pair statistics, below-floor small-`t` impossibility, other noise rates, `L=2`, larger alphabets, different run words `P != AC`, or other `h` except the general per-instance criteria.
- No uniform-in-`h` theorem beyond the cited finite scans/points.
- No Lean proof.

## 5. Verifier

[verify_506_bal_pairmeter_boundary78.py](verify_506_bal_pairmeter_boundary78.py) (stdlib, `python3 -I`). It checks: [A] constants and finite channel `V2` (`V2({AC})=rho^2`, `V2({AC,CA})=V2({AA,CC})=1.1130441254945858...`); [B] small-model exhaustive checks of the S_max/V_max and S_union/V_union formulas and of boundary73/74 witness attainments on small balanced A/C words; [C] the full singleton scan at `h=2,133,096` (pass `1<=r<=1,063,635`, max pass ratio `0.9996746294715355` at `r=1,063,635`, first fail `r=1,063,636` ratio `1.0003028123700946`) and the full V_union combined scan (sufficient pass `1<=r<=1,064,972`, max ratio `0.9996604516087018` at `r=1,064,972`, first bound fail `r=1,064,973` ratio `1.0007297000901698`), plus sampled context points including the boundary73/74 `r=33` ratios; [D] exact AC decomposition identity on sampled A/C-only words; [L] local links and the no-closure marker.

## 6. Ledger

- Question: pick one concrete remaining BAL pair-meter gap/boundary not yet certified on optimal-noisy (boundary73/74 left the full `r`-scan open at the boundary31/32 comparison point `h=2,133,096`, where parametric t_star bounds were empty but exact/sufficient criteria were known to certify `r=33`); give an exact certified subclass or fail-closed obstruction with explicit witness/constants (#506 M2).
- Result: at `L=1000,m=998,h=2,133,096` the exact singleton placement-uniform route-D criterion certifies the whole fixed-`(h,r)` BAL P=AC class exactly for `1<=r<=1,063,635` (`t>=2,913`) and is fail-closed at `r=1,063,636` (`t=2,912`, ratio `1.0003028123700946`) with explicit witnesses `T_{1,066,548,1,063,636}` (AC) and `S_{1,066,548,1,063,636}` (CA); the V_union combined sufficient criterion certifies `1<=r<=1,064,972` (`t>=1,576`) and its bound fails at `r=1,064,973` (`t=1,575`, ratio `1.0007297000901698`). This makes the parametric-vs-exact gap at this comparison point explicit.
- Epistemic class: exact algebraic criterion (boundary73) plus a sound sufficient bound (boundary74), instantiated by finite arithmetic/full scan and cited witness identities.
- Assumptions: scope lock of #506 M2; imported Lemma PLACEMENT-MAX/Proposition UNIFORM-PLACEMENT-CERT (boundary73), Lemma UNION-TRANS-BOUND/Proposition COMBINED-TRANS-CERT (boundary74), Lemma PM/CMB route-D machinery, and BAL P=AC exhaustion.
- Evidence: this note, `python3 -I docs/research/verify_506_bal_pairmeter_boundary78.py`.
- Failed approaches: none new; the parametric spatial-control t_star bounds (boundary30/31/32) were too loose at this point and are superseded here only by the exact/sufficient fixed-`(h,r)` scan.
- Recommended next packet: derive the exact balanced-placement maximum for `V_trans` at `h=2,133,096` (analogous to boundary75/76 but at this larger h) to turn the V_union bound failure into an exact combined-channel boundary, or move to a non-pair-indicator statistic / different channel on a below-floor BAL instance.
- Branch and commit: branch `506-s51-bal-pairmeter-boundary78-20270101`, commit `research: BAL pair-meter boundary78 (#506 M2)`.
