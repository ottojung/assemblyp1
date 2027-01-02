# BAL pair-meter boundary 116: completion of all 24 applicable CMB count/delta certificates at the B98/B99 middle-gap point `h=500000,t=125000` on BAL-AC (#506 M2, epsilon=1/20)

**Status (BOUNDARY-116).** Exact small checked step: proved general 0/1 window-count range bound plus exact rational finite arithmetic. It certifies the remaining 10 of the 24 applicable direct Lemma-CMB count/delta instances at one explicit middle-gap point, so all 24 applicable instances are now certified there. No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of common length L, the estimator receives neither h nor B, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. Only the M2 BAL pair-meter budget question below is in scope.

"BAL" here means the balanced-letter dominant-run single-letter-obstructed family in the XREP-RM sense ([bal-meter-506.md](bal-meter-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)): `P=AC`, `p=2`, `delta_A=delta_C=0`.

## 0. Question

At the B98/B99 middle-gap point `S=S_{250000,125000}` (`h=500000,t=125000`, `L=1000`, `m=998`), the family `F_CMB^{count,delta}` of [bal-pairmeter-boundary99-506.md](bal-pairmeter-boundary99-506.md) has `14` non-empty proper pair-subsets `Q ⊂ {AA,AC,CA,CC}`: each has a count-margin instance, and `10` of them have a nonzero-delta delta-margin instance, for `24` applicable instances in total.

Boundaries 100-115 certified `14` distinct cooperative instances at this point: all `8` count/delta instances of the `4` triples, both margins of the two 2-sets `{AA,CC}` and `{AC,CA}`, and the count margin of the singletons `{AA}` and `{CC}` (boundaries 114 and 115 both treated `{CC}` count, so the distinct prior coverage is `14`, not `15`). Ten applicable instances remained uncertified: the count margin of the four mixed pairs (`{AA,AC}`, `{AA,CA}`, `{AC,CC}`, `{CA,CC}`), the count margin of the two remaining singletons `{AC}`, `{CA}`, and the delta margin of all four singletons `{AA}`, `{AC}`, `{CA}`, `{CC}`.

This note certifies those 10 remaining instances by the same proved 0/1 range bound and thereby records that all 24 applicable instances pass at this explicit point. No closure claim.

## 1. Sources

- [bal-pairmeter-boundary99-506.md](bal-pairmeter-boundary99-506.md) (`F_CMB^{count,delta}` definition and actual-`V_Q` contrast at the point).
- [bal-pairmeter-boundary100-506.md](bal-pairmeter-boundary100-506.md), [bal-pairmeter-boundary101-506.md](bal-pairmeter-boundary101-506.md), [bal-pairmeter-boundary102-506.md](bal-pairmeter-boundary102-506.md), [bal-pairmeter-boundary103-506.md](bal-pairmeter-boundary103-506.md), [bal-pairmeter-boundary104-506.md](bal-pairmeter-boundary104-506.md), [bal-pairmeter-boundary105-506.md](bal-pairmeter-boundary105-506.md), [bal-pairmeter-boundary106-506.md](bal-pairmeter-boundary106-506.md), [bal-pairmeter-boundary107-506.md](bal-pairmeter-boundary107-506.md) (triple instances).
- [bal-pairmeter-boundary110-506.md](bal-pairmeter-boundary110-506.md), [bal-pairmeter-boundary111-506.md](bal-pairmeter-boundary111-506.md), [bal-pairmeter-boundary112-506.md](bal-pairmeter-boundary112-506.md) (`{AC,CA}` and `{AA,CC}` instances).
- [bal-pairmeter-boundary113-506.md](bal-pairmeter-boundary113-506.md), [bal-pairmeter-boundary114-506.md](bal-pairmeter-boundary114-506.md), [bal-pairmeter-boundary115-506.md](bal-pairmeter-boundary115-506.md) (singleton `{AA}` and `{CC}` count).
- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) (Lemma CMB Bernstein formula shape).
- [bal-meter-506.md](bal-meter-506.md) (Lemma PM, `V_Q` definition, BAL witness).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock).

## 2. Setup

Use Lemma PM/CMB notation [imported]. Fix `rho = 3307/3136`, `R = 59/56`, `c_B = 1/52500`, `p = 2`, `L >= 2`, `m = p*floor((L-1)/p) = 998`.

**BAL-AC family.** [imported] For integers `w >= 2` and `1 <= t <= w-1`, let `S_{w,t} := A^{t+1} C^{t+1} (AC)^{w-t-1}` (circular), `h=2w`, `r=w-t`. Pair counts are `f_AA=f_CC=t`, `f_AC=f_CA=w-t`; deltas are `delta_AA=delta_CC=2t`, `delta_AC=delta_CA=-2t`.

**Named point.** `w=250000, t=125000, r=125000, h=500000, L=1000, m=998`; all four pair counts equal `125000`, and `delta_AA=delta_CC=250000`, `delta_AC=delta_CA=-250000`.

**Named certificate family.** [imported from boundary 99] For a non-empty proper pair-set `Q ⊂ {AA,AC,CA,CC}`:
- `f_Q := sum_{q in Q} f_q`, `delta_Q := sum_{q in Q} delta_q`;
- count margin `eps_count(Q) := f_Q/(3*h^2)` (always applicable);
- delta margin `eps_delta(Q) := |delta_Q|/(3*h^2)` (applicable iff `delta_Q != 0`);
- exterior finite channel constant `V2(Q) := max_{r in {A,C,G,T}^2} E[G_Q(Y,c)^2 | S[s+c,s+c+2)=r]`, where `G_Q(Y,c) := sum_{q in Q} M(q[0],Y[c]) M(q[1],Y[c+1])`;
- direct Lemma-CMB Bernstein sufficient count
  `N(Q,eps;S) := (2*(3*V2(Q)/m + V_Q(S))/eps^2 + 2*(|Q|*R^2+1)/(3*eps)) * ln8192`,
  with M2 budget `B := c_B*h^4/L = 25000000000000000/21 = 1.1904761904761905e15`.

**Rational logarithm bound used in the certificate.** [proved here] From
`ln 2 = 2 * sum_{k>=0} 3^{-(2k+1)}/(2k+1)`,
the first three terms sum to `842/1215`, and the remaining tail is at most
`(2/(3^7*7))/(1-1/9) = 1/6804`; hence
`ln 2 < 842/1215 + 1/6804 = 23581/34020 < 7/10`, so
`ln 8192 = 13 ln 2 < 13*(7/10) = 91/10`.
The verifier uses the rational upper bound `91/10` instead of a floating-point logarithm, so every ratio below is checked by exact rational arithmetic.

## 3. General proved 0/1 range bound

**Proposition B116 (0/1 window-count range bound for a pair-set `Q`).** [proved combinatorial bound] Let `Q` be any non-empty pair-set with density `rho_Q := f_Q/h in (0,1)`, and let `cnt_Q(s,m)` be the number of window positions `c in {0,...,m-1}` with cyclic pair `S[s+c,s+c+2) in Q`. Then

`V_Q(S) <= max(rho_Q, 1-rho_Q)^2`.

*Proof.* For each window, `0 <= cnt_Q(s,m) <= m` and the mean is `rho_Q*m`. Thus
`|cnt_Q(s,m) - rho_Q*m| <= max(rho_Q*m, (1-rho_Q)*m) = max(rho_Q, 1-rho_Q)*m`.
Squaring, dividing by `m^2`, and averaging over the `h` uniform starts gives the claim. QED.

*Special cases.* `rho_Q=1/2` gives `V_Q <= 1/4` (the bound used in boundaries 110-112); `rho_Q=1/4` or `3/4` gives `V_Q <= 9/16` (the bound used in boundaries 113-115). The bound uses only the 0/1 nature of the pair indicator and its density; it does not evaluate window sums.

## 4. Certified completion at the B98/B99 middle-gap point

**Proposition B116-Cert (all 24 applicable instances pass at `S_{250000,125000}`).** [proved bound + exact rational finite arithmetic] For `S=S_{250000,125000}`, `h=500000`, `L=1000`, `m=998`, and every applicable `(Q,margin) in F_CMB^{count,delta}(S)`,

`N(Q,eps;S) / B <= 1`.

In particular, the 10 previously uncertified instances all pass:

| margin | Q | `|Q|` | `f_Q` | `delta_Q` | `eps` | density | proved `V_Q` bound | `V2(Q)` (exact eval) | proved ratio `N/B <=` |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| count | `{AA,AC}`, `{AA,CA}`, `{AC,CC}`, `{CA,CC}` (each) | 2 | 250000 | 0 | `1/3000000` | `1/2` | `1/4` | `1.093534838999375` | `0.034850338743484` |
| count | `{AC}`, `{CA}` (each) | 1 | 125000 | -250000 | `1/6000000` | `1/4` | `9/16` | `1.112029431909881` | `0.311421820270403` |
| delta | `{AA}`, `{CC}` (each) | 1 | 125000 | 250000 | `1/3000000` | `1/4` | `9/16` | `1.112029431909881` | `0.077855471196538` |
| delta | `{AC}`, `{CA}` (each) | 1 | 125000 | -250000 | `1/3000000` | `1/4` | `9/16` | `1.112029431909881` | `0.077855471196538` |

The four mixed pairs have `delta_Q = delta_AA + delta_AC = 250000 - 250000 = 0` (and similarly for the other three mixed pairs), so their delta-margin instances are inapplicable; their count-margin instances are the four rows of the first line.

Across all 24 applicable instances, the maximum proved-bound ratio is `0.311421820270403` (attained by the singleton count-margin instances `{AA}`, `{AC}`, `{CA}`, `{CC}`), hence `<= 1`. The actual-`V_Q` ratios are strictly below their proved-bound counterparts; for the 10 new instances the exact-rational actual ratios are `0.017582749269352` for the four mixed-pair count instances, `0.036145726828993`/`0.036146276094051` for `{AC}`/`{CA}` count, `0.026166926744450` for `{AA}`/`{CC}` delta, and `0.009036447836186`/`0.009036585152450` for `{AC}`/`{CA}` delta. The verifier computes every ratio in exact rational arithmetic with `ln 8192 <= 91/10`.

*Proof.* For each of the 24 applicable instances, compute `V2(Q)` by exhaustive channel evaluation, take the proved bound of Proposition B116 for `V_Q(S)`, substitute the displayed constants into the direct Lemma-CMB formula, and compare the resulting rational upper bound with `B`; the verifier checks every comparison exactly. In particular, the 10 new rows above all satisfy `N/B <= 1`. QED.

## 5. What this does not show

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No certification of any other middle-gap point, and no general `(h,t)` formula. This note only completes one explicit point for the named 24-instance family; it does not prove that the 0/1 range bound certifies all `w,t` or even all points of the BAL-AC family.
- No new algorithm or estimator; this is a mathematical certificate bound for the named point/instance, and the estimator does not know `S`, `V_Q(S)`, or these bounds.
- No obstruction claim (the point is certified positively for all 24 named instances).
- No claim for pair-sets larger than the pair alphabet, longer contiguous patterns, other run words `P != AC`, other words, `L != 1000`, or other noise rates.
- No Lean proof.
- This note does not modify or replace boundaries 100-115; boundaries 114 and 115 are both existing `{CC}` count-margin notes, and the present note counts that instance once and does not repeat any previously certified instance as new.

## 6. Verifier

[verify_506_bal_pairmeter_boundary116.py](verify_506_bal_pairmeter_boundary116.py) (stdlib, `python3 -I`, exact `fractions.Fraction` arithmetic). It checks: [0] the rational `ln 8192 < 91/10` bound via the three-term series and geometric tail; [A] structural identities for `S_{250000,125000}`, the 24 applicable instances, the 14-instance prior coverage set from boundaries 100-115, and the 10 new-instance set; [B] the proved 0/1 range bound for every `Q` (including its special values `1/4` and `9/16`) and exact-rational `V2(Q)`, actual `V_Q(S)`, and `N/B <= 1` for all 24 applicable instances; [C] the printed table of the 10 new instances and the all-24 maximum ratio; [L] local links and no-closure markers.

## 7. Ledger

- Question: pick one concrete remaining BAL pair-meter gap/boundary not yet certified on optimal-noisy: complete the B98/B99 middle-gap point `h=500000,t=125000` by certifying the 10 applicable direct Lemma-CMB count/delta instances left open after boundaries 100-115 (4 mixed-pair count, 2 alternating-singleton count, 4 singleton delta), with explicit constants and exact verifier (#506 M2).
- Result: proved the general 0/1 range bound `V_Q(S) <= max(rho_Q,1-rho_Q)^2` and certified all 10 remaining instances at `S_{250000,125000}`, so all 24 applicable CMB count/delta instances over the 14 non-empty proper pair-subsets pass at this point. Exact proved-bound ratios are `<= 0.034850338743484` (4 mixed-pair count), `<= 0.311421820270403` (`{AC}`,`{CA}` count), and `<= 0.077855471196538` (4 singleton delta); the maximum over all 24 is `0.311421820270403 < 1`, with the budget `B = c_B h^4/L = 25000000000000000/21`. A rational bound `ln 8192 < 91/10` makes all comparisons exact.
- Epistemic class: proved combinatorial 0/1 window-count range bound plus exact rational finite arithmetic (`fractions.Fraction`), with exhaustive channel evaluation for `V2(Q)`; actual-`V_Q` window-sum values used only as consistency checks. No Lean check.
- Assumptions: scope lock of #506 M2; imported Lemma PM/CMB formula shape and `F_CMB^{count,delta}` family from boundary 99; BAL-AC family at the explicit B98/B99 middle-gap point.
- Evidence: this note, `python3 -I docs/research/verify_506_bal_pairmeter_boundary116.py` (OK); `python3 scripts/check-research-docs.py` (passes).
- Failed approaches: none (positive point-completion note); boundaries 114 and 115 both certified the same `{CC}` count instance, so this note explicitly de-duplicates the prior coverage before certifying the remaining 10.
- Recommended next packet: prove a general `(h,t)` range-bound certificate region for BAL-AC (identifying for which `w,t` the 0/1 bound certifies all 24 applicable instances without evaluating `V_Q(S)`), or apply the same range-bound method to the explicit B98 empty-union points `h=10000,t=3000` / `h=1000,t=250` / `h=100,t=25` to record which instances the proved bound can and cannot certify; keep actual-vs-proved-bound distinctions explicit and make no milestone-2 closure claim.
- Branch and commit: `bal-pairmeter-boundary116-506` (this commit).
