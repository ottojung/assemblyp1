# Independent audit of the O2 support note (`x10-o2-support-506.md`) (#506 milestone 2, `O2`/`E13`, exactly `epsilon = 1/20`)

Status: **independent audit**, session 50, 2026-12-21, branch
`research/506-s50-o2supportaudit-20261221`, based on
`origin/research/506-s50-o2support-20261221` at `f048d16f` with
`origin/optimal-noisy` (`012ebd1f`) merged in (it was already an ancestor).
The auditor wrote neither the audited note nor its verifier. The audited
objects are `docs/research/x10-o2-support-506.md` and
`docs/research/verify_506_x10_o2_support.py`; the audited verifier is
unchanged. The repairs below are applied to the note and to the `O2` entry of
the gap map on this audit branch only. Exactly `epsilon = 1/20` symmetric
substitution throughout; no other noise rate is considered. No Lean, no
manuscript change, no milestone completion. **`(SUP')` on all of `R2_open`,
`(P-complete)` and `(P-sound)` on `R2_open`, `(PSOUND)`, `X8'`, `O2` and
milestone 2 remain open; no leaf is upgraded.**

Read first in the accepted/repaired state on `origin/optimal-noisy`:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope
lock); the `O2` and `E13` entries of [m2-gap-map-506.md](m2-gap-map-506.md)
with all their `AUDIT-STATUS` paragraphs;
[x10-o2-sup-506.md](x10-o2-sup-506.md) with
[x10-o2-sup-506-review.md](x10-o2-sup-506-review.md) (`R-O2S-1..4`);
[x10-o2-agg-506.md](x10-o2-agg-506.md) with
[x10-o2-agg-506-review.md](x10-o2-agg-506-review.md) (`R-O2A-1..8`);
[x10-o2-mid-506.md](x10-o2-mid-506.md) with its review (`R-O2M-1..7`);
[x10-o2-qs-506.md](x10-o2-qs-506.md) with its review (`R-O2Q-1..10`);
[x10-o2-threshold-506.md](x10-o2-threshold-506.md) with its review
(`R-O2T-1..9`); [x10-o2-polylog-506.md](x10-o2-polylog-506.md) with its
review (`R-O2PL-1..5`); [x10-o2-constant-506.md](x10-o2-constant-506.md) with
its review (`R-O2C-1..8`); [x10-o2-win-506.md](x10-o2-win-506.md) with its
review (`R-O2W-1..8`); [r2-pos-506.md](r2-pos-506.md) with
[r2-pos-506-review.md](r2-pos-506-review.md) (`R-O2P-1..9`);
[r2-open-506.md](r2-open-506.md) with [r2-open-audit-506.md](r2-open-audit-506.md)
(`R1-R4`); [r2-sup2-506.md](r2-sup2-506.md) with
[r2-sup2-audit-506.md](r2-sup2-audit-506.md); [r2-sup3-506.md](r2-sup3-506.md);
[r2-sup5-506.md](r2-sup5-506.md); [r2-mass-506.md](r2-mass-506.md).

Companion verifier written for this audit (no code shared with the audited
verifier): [verify_506_x10_o2_support_audit.py](verify_506_x10_o2_support_audit.py)
(standard library only; exact `int`/`Fraction`; logarithms from an alternating
`ln(1+z)` series with a geometric remainder, not the audited `atanh` series;
no floating point in any decision; no randomness; every block fatal; the main
check count pinned to `5460`; a mutation block of `16` real mutations).
It runs in about `20` s at `43` MB peak.

## 0. Verdicts

| # | Packet item | Verdict | Repairs |
|---|---|---|---|
| 1 | `(DET)`: exact statement, proof line by line, or the exact obstruction | **PASS with repair.** The threshold comparisons, means and Chernoff exponents are exact and independently reproduced; the probability statements are conditional on the clustering event of r2-sup3 Lemma 4.1 (`13/1000`) but were stated unconditionally. | R-O2SU-1 |
| 2 | `(MAR)`: same | **PASS with repair.** The inequality and the union-bound exponents are exact; the displayed "exact values" are rounded decimals. | R-O2SU-3 |
| 3 | The guard: same | **PASS with repair.** The derivation is correct; the floor step `n_b >= n/(2u)` was implicit. | R-O2SU-5 |
| 4 | `(I)`: same | **PASS.** The cap reduction is in the correct direction and the three exact ratios are reproduced; the obstruction is route-scoped and correctly labelled. | -- |
| 5 | Each item's scope: per-read or per-block, exact constants, and whether VOTE's block data is at the audited scope | **PASS with repairs.** `(DET)`/`(MAR)` are per component and `(I)` per block/component; `eps = eps_C = eps_A = 1/1000` is the audited boundary value; the `(SUP')` rounding step must use the superset-scope Lemma R; the support-to-profile step at `V_3` needed one argument; the VOTE-class uniformity claim is narrowed to the ladder. | R-O2SU-2, R-O2SU-6, R-O2SU-7 |
| 6 | Every exact computation: rerun the verifier; recompute a meaningful part with own code | **PASS.** The packet verifier reruns `30440` checks in about `11` s; my own code reproduces the ladder structure, profiles, Eulerian counts, `U`, `m`, log thresholds, Chernoff exponents, `(MAR)` margins and `(I)` ratios. | -- |
| 7 | Imports: every imported statement at its audited scope, in repaired form; no claim removed by an earlier audit reintroduced | **PASS with repair.** `R-O2S-2`, `R-O2A-6/8`, `R-O2Q-8` are respected and no withdrawn claim is reused; the rounding lemma was cited at equality scope instead of superset scope. | R-O2SU-2 |
| 8 | The failed approaches are recorded, not used | **PASS.** Sec. 1.5 and the ledger list them; none is retried, and the `Q_s` form used is the repaired Theorem 3.2. | -- |
| 9 | Scope: `O2` OPEN, `E13` OPEN, no leaf upgraded, milestone 2 not claimed, exactly `epsilon = 1/20`, no new axiom/sorry/admit | **PASS.** The branch touches only the note, its verifier and the gap map; there is no Lean file and no `axiom`/`sorry`/`admit`. | -- |
| 10 | The verifier: counts pinned, every block failure fatal, exact parsing, non-vacuous, at least ten further mutations | **PASS with observations.** Every block is fatal, decisions are exact, and `12` of my `16` further mutations are caught; the check count is printed but not asserted, and a pin-list reduction survives. | -- |
| 11 | The gap-map update: accurate, labelled unaudited, no label upgraded | **PASS with repair.** The delivered Progress paragraph is labelled UNAUDITED and accurate except for the `(DET)` probability inherited from R-O2SU-1; the `AUDIT-STATUS` is added and records the correction. `O2` and `E13` stay `OPEN`. | R-O2SU-1 |

## 1. `(DET)`

**Statement.** I checked [r2-sup3-506.md](r2-sup3-506.md) Lemma 5.1: the
condition is `J / h^2 >= 2 ln(8 L Bcap/eps)`, per component, with
`J` the component's cluster read count, `eps` the split-set confidence. The
note quotes it verbatim and treats it as a sufficient inequality, not as an
equivalence. Correct.

**Proof.** On the clustering event, `J ~ Bin(m, M_G/h)`: each processed read
has its source window in `G` with probability `M_G/h` (r2-sup3 Lemma 4.1(3),
`J_G = sum_{w in G} J_w`). At `L = 400`, `B = h`, `n = 225 h^4`, `M_G = c`,
`h = 400c`, so `E J = m/400`.

* `V_2`: `m = 8753799392`, `E J = 21884498.48 < 27728989.562... =
  h^2 2 ln(8 L h/eps)`. The multiplicative Chernoff bound
  `P(J >= (1+d) mu) <= e^{-d^2 mu/(2+d)}`, `d = T/mu - 1`, gives
  `e^{-688483.66...}`, so `e^{-688483}` is a valid weaker bound.
* `V_3`: `E J = 73860182.37 > 63557966.026...`; the lower tail
  `P(J <= (1-a) mu) <= e^{-a^2 mu/2}` gives `e^{-718490.38...}`.
* `V_4`: `E J = 175075987.84 > 114464871.813...`; the exponent is
  `10491751.13...`.
* `eps` dependence: at `eps = 15/1000` the mean is still below the threshold;
  at `eps = 1/10` it is above. Reproduced exactly.

I recomputed every threshold and exponent with my own alternating-series
logarithms and exact rationals; they agree.

**R-O2SU-1 (the defect).** Theorem 4.1, the §0 verdict row and the ledger
stated `P[(DET) holds] <= e^{-688483}` and "fails with probability at least
`1 - e^{-688483}`" unconditionally. The clustering event of Lemma 4.1 only
has failure `13/1000` (r2-sup3 Theorem 7.1), so unconditionally
`P[(DET) holds] <= e^{-688483} + 13/1000`, and the failure probability is at
least `1 - 13/1000 - e^{-688483}`. The same applies to the `V_3`/`V_4`
successes (`13/1000 + 400 e^{-...}`). The theorem is narrowed to the
conditional statement and the unconditional forms are displayed; the
exponents are unchanged.

## 2. `(MAR)`

**Statement.** r2-sup3 Lemma 5.2: `J (1/h)^2 26 >= L + ln(64^3)`, per
component. Quoted verbatim.

**Proof.** `J >= J_min = m M_G/(2h)` on the clustering event with failure at
most `e^{-m M_G/(8h)}` per component (Chernoff, `d = 1/2`). At the ladder
`M_G = c`, `h = 400c`, so `J_min = m/800` and
`26 J_min/h^2 = 26m/(800 h^2) = 444.528875375, 666.7933130625, 889.05775075`
for `h = 800, 1200, 1600`, all above `L + ln(64^3) = 412.476649...`. The
clustering exponents `m M_G/(8h)` are `2735562.31`, `9232522.79625` and
`21884498.48`; the union over `400` components is below `e^{-2700000}`.
Reproduced exactly.

**R-O2SU-3.** The note called `444.53`, `666.79`, `889.06` "the exact
values"; they are two-decimal roundings. The exact rationals are now
displayed. The statement and the verdict are unchanged.

## 3. The guard

**Statement.** r2-sup3 Sec. 4.4 / Lemma 4.5: `U >= Bcap_eff` and
`m >= 60 L Bcap_eff`, `Bcap_eff = min(Bcap, Kguard)`. Quoted correctly, and
the note states the promise scale `n >= 30000 B^4 u/L` explicitly; at
`n >= C_0 N*` this follows from `X5(2)` with `C_0 c_B = 30000` and
`B > L` on `R2`.

**Proof.** `B <= Bcap` gives `Bcap^4 <= nL/(30000u)`; then
`(n_b L/192)/Bcap^4 >= 30000/384 = 78.125 > 2^4`, so `U >= 2 Bcap >=
2 Bcap_eff`. For `m`: if the cap binds, `m = 60 L Kguard >= 60 L Bcap_eff`;
otherwise `m >= 2500 B^3/L` and `B^3 >= 0.024 L^2 Bcap_eff` follows from
`B^2 >= (6/5)^2 L^2 >= 0.024 L^2`. Exact and correct; the three rungs satisfy
`U >= h`, `U >= 2h`, `m >= 60 L h`.

**R-O2SU-5.** The step `n_b = floor(n/(u+1)) >= n/(2u)` was used silently.
It follows from `n(u-1) >= 2u(u+1)`, which holds under
`n >= 30000 B^4 u/L`, `B >= 1`, `u >= 3`, `L >= 400`. The one-line bound is
added.

## 4. `(I)`

**Statement.** r2-sup3 Lemma 6.4/Theorem 7.2: the two `(I)` inequalities,
per block/component, with `J_min = m M_G/(2h)`, `Delta = 1/(2hBcap_eff)`,
`eps_C = eps_A = 1/1000`. Quoted verbatim and correctly attributed.

**The cap reduction.** The left side decreases in `m` and in `M_G`; the right
side `1/(2hBcap_eff)` is largest at `Bcap_eff = h`. Since `m <= 60 L Kguard`,
`M_G <= h` and `Bcap_eff >= h`, the hardest case is `(m, M_G, Bcap_eff) =
(60 L Kguard, h, h)`. I checked the monotonicity on a grid `M_G in
{1, c, h}`, `m in {m_promise, cap}`, `Bcap_eff in {h, 2h, Kguard}`: the
minimum is at `(cap, h, h)`. `t_C^2 / Delta^2` there is
`19.503167...`, `101.407489...`, `326.491029...` for `h = 800, 1200, 1600`,
all strictly above the displayed `19.5`, `101.4`, `326.4`. The mass term
alone therefore already exceeds the threshold, for both the pair and the
triple model, and at the actual promise `m` as well. This is a correct route
obstruction, uniform in `n`, `B`, `u`; it is not a lower bound on estimators,
as the note says.

## 5. Scope, constants and VOTE's block data

* `(DET)` and `(MAR)` are per component, `(I)` per block/component; the note
  states this and evaluates the worst case over components and `M_G`.
* `L = 400`, `h = 400c`, `tau = 127`, `u = 3`, `B = h`,
  `n = 225 h^4`, `eps = 1/1000`: all exact and pinned. `Kguard(400) =
  26214800`, `60 L Kguard = 629155200000`, `K(400) = 16356417` (I recomputed
  `K` as `ceil(400 (3307/3136)^200)` in integers), `U = 2632, 3948, 5264`,
  `m = 8753799392, 29544072948, 70030395136`.
* VOTE's block data: `VOTE` takes `(v, X_v, Y_v)` of the exact profile
  ([x10-o2-agg-506.md](x10-o2-agg-506.md) Sec. 4.1, `R-O2A-1..8`), and
  `(H_v)` is checked at the ladder. The note's reading of what `(SUP')` must
  supply is at the repaired scope after R-O2SU-2.
* The note's ladder is the x10-o2-sup ladder: `V_2 in R2_pair^m`,
  `V_3 = S in R2_tri^m = R2_small`, `V_4` outside `R2_tri^m` (size `4`). My
  own code confirms `400` aligned components of size `c`, intra distance
  `2`, `dmin = 2`, `(L-1)`-mers once, one repeated `(L-2)`-mer `v` of
  multiplicity `c`, `c!` matchings, `(c-1)!` single-cycle words and `c!`
  distinct spectra.

**R-O2SU-6.** The step at `V_3` from `Ahat = A_S` to `(v, X_v, Y_v)` was
asserted without the support-to-profile argument. At `V_c` the `c`
occurrences of `v` have distinct left and right extensions and every other
middle occurs once, so counting windows per middle recovers the
multiplicities. The argument is added. "The pair" is also disambiguated: it
is the pair of words `S`, `T`, not a pair component.

**R-O2SU-7.** "VOTE's class, whose spectra are uniform and whose components
have `M_G = c_G <= 4`" was too broad: uniform `L`-spectra are a property of
the ladder instances, not of the one-repeated-block class as defined. The
sentence is narrowed to the instances.

## 6. Exact computations

The audited verifier reruns `OK: 30440 exact checks passed` in about `11` s
at `41` MB. I recomputed, with independent code, every number the note
displays: the ladder profiles and components, the Eulerian counts, the three
`(U, m)` rows, the `(DET)` thresholds and Chernoff exponents, the `(MAR)`
margins and exponents, and the three `(I)` ratios. Every displayed value is
within `0.01` of my exact value except the `(DET)` exponents, which are
weaker integer truncations (`688483 <= 688483.66...`, `718490 <=
718490.38...`, `10491751 <= 10491751.13...`), hence valid. The `(I)` margins
are small but exact (`19.503167 > 19.5`, `101.407489 > 101.4`,
`326.491029 > 326.4`).

## 7. Imports

Every imported statement is used at its recorded repaired scope:
`R-O2S-2` (the range table is quoted as word spectra `1,1,2,6`, and the
`c = 2` rung is placed in `R2_pair`), `R-O2A-6`/`R-O2A-8` (support recovery is
conditional; simple-profile `c_z <= 3`), `R-O2Q-8` (`Q_s` is quoted through
the repaired Theorem 3.2, not the withdrawn fixed-truth lower bound),
`R-O2P-1..9` (the pair's Eulerian facts), `K(400)`, `X5(2)`, `C_0`, the
sup2 `(SUP')` on `R2_pair`, and the sup3/sup5 conditional support theorems
with Lemma 5.2's recorded sketch gap. No claim removed by an earlier audit
is reintroduced; the fixed-point contraction, the constant-cap mass
interface, the two non-search interfaces, the sub-read branches, the score
self-check, the marginal-Eulerian exact-oracle route, the Eulerian support
step, the exact-window kind, the exact-lookup/distance-query middle
interfaces and the capped trie are only listed.

**R-O2SU-2.** The delivered Sec. 1.1 invoked r2-sup3 Lemma 6.5, which assumes
`Ahat = A_S`, while `(SUP')` guarantees only `Ahat supseteq A_S`. The
superset form is r2-sup2 Sec. 6.1 Lemma R, audited in
[r2-sup2-audit-506.md](r2-sup2-audit-506.md) item 5 (and brute-forced there).
The sentence now cites it and records the equality-scope case.

## 8. Failed approaches

Sec. 1.5 and the ledger list the recorded approaches; none is retried. The
`Q_s` form used is the repaired Theorem 3.2. The newly obstructed directions
are correctly labelled as obstructions: all-block `(DET)` at `V_2` and the
weight step `(I)` at `V_2`, `V_3`, `V_4`. No failed construction is called an
impossibility.

## 9. Scope

`O2` stays **OPEN**, `E13` stays **OPEN**, no leaf is upgraded, and
milestone 2 is not claimed. The note uses exactly `epsilon = 1/20`
(`K(a,a) = 19/20`, `K(a,b) = 1/60`) and introduces no axiom, `sorry` or
`admit`; the branch touches only documentation. The `eps = 1/1000` values
are confidence parameters of the inequalities, not a second noise rate.

## 10. The verifier

Rerun: `OK: 30440 exact checks passed`, about `11` s, `41` MB. Standard
library only, exact `int`/`Fraction`, no floating point in a decision, no
randomness, every block fatal (`main` catches `CheckFailed` and returns 1),
and the note pins are exact substrings with the condition statements
whitespace-normalized and compared verbatim against r2-sup3.

I tried `16` further mutations of the audited verifier (data, statement and
range level): one letter of `V_BLOCK`, connector `TG -> TA`, `tau = 127 ->
128`, `K(400) - 1`, `Kguard - 1`, cap `+1`, `U` pin `+1`, `m` pin `+1`,
`eps 1/1000 -> 1/100` in the `(DET)` threshold, log bracket shifted by `+1`,
Chernoff exponent `-1000`, `(I)` ratio at `eps = 1/100`, note pin removed,
`(DET)` statement `Bcap -> B`, `(MAR)` threshold `-10`, `U` pin at `V_4` `+1`.
`12` are caught and `4` survive:

* `tau = 128`: the instance has no pairs at distance `127` or `128`, so the
  component structure is unchanged (also recorded in the O2S audit);
* log bracket `+1` and `(MAR)` threshold `-10`: the `(MAR)` margin is about
  `32`, so these perturbations stay inside it; a larger shift is caught;
* removing a pin from the pin list: the check count is printed but never
  asserted, so a range reduction is silent. The same applies to loop ranges.
  This is the one real verifier weakness I record; the delivered `30440` is
  exact but unpinned.

The mutation block's `U`/`K` "off by one" entries assert a false equality
inside the lambda and are weaker than a mutation of the computation; I
record that but it does not affect the verdict.

## 11. The gap-map update

The delivered `O2` Progress paragraph is headed `UNAUDITED`, says "this is a
progress note, not an audit, and it upgrades no label", and changes no label.
Its mathematical summary matches the note except the `(DET)` probability,
which is the unconditional wording of R-O2SU-1; the `AUDIT-STATUS` added by
this audit records the correction. `ENTRY E13` keeps `LABEL: OPEN`,
`STATUS` open and its `AUDIT-STATUS` (`R-O2P-1..9`, `O2` stays `OPEN`).
`verify_506_m2_gap_map.py` prints `OK: 1481 gap-map checks passed` after
this update and `scripts/check-research-docs.py` passes.

## 12. The note's Result and ledger, row by row

* **Result.** Guard proved (audited, R-O2SU-5); `(MAR)` at the three
  instances (audited, R-O2SU-3); `(DET)` refuted at `V_2` and on an event at
  `V_3`/`V_4` (audited, conditional, R-O2SU-1); `(I)` refuted at all three
  (audited); consequences (audited); `O2` stays open (correct).
* **Epistemic class.** Correct with R-O2SU-1: the `(DET)` verdicts are proved
  conditional on the clustering event. No general lower bound is claimed.
* **Assumptions.** Exactly `epsilon = 1/20`; the scope lock; `L >= 400`; the
  promise scale for the guard; `Bcap_eff >= h`; `eps = eps_C = eps_A =
  1/1000`; the clustering event. The list already contains the clustering
  event for the concentration statements, which is what R-O2SU-1 makes
  explicit in Theorem 4.1.
* **Evidence.** The packet verifier plus the proofs; audited.
* **Failed approaches.** Recorded, none used; audited.
* **Recommended next packet.** (a) the Lemma 5.2 fluctuation bound is the
  nearest decisive target; (b) uniform `(DET)`/`(MAR)`; (c) a weight
  estimator without `(I)`. All three are named milestone obligations, not new
  problems. `(I)`'s obstruction at the ladder, if anything, raises the value
  of (c).
* **Branch and commit.** `research/506-s50-o2support-20261221`; the note
  says based at `2a2e8172`, which is an ancestor; the branch has since
  merged `origin/optimal-noisy` (`012ebd1f`) and its tip at audit time is
  `f048d16f`. No claim depends on the base.

## 13. Repairs (R-O2SU-1..7)

| Repair | Location | Change |
|---|---|---|
| R-O2SU-1 | Theorem 4.1, §0 row 3, ledger Result | The `(DET)` probability bounds are conditional on r2-sup3 Lemma 4.1's clustering event (`13/1000`); the unconditional forms are displayed. |
| R-O2SU-2 | Sec. 1.1 | r2-sup3 Lemma 6.5 (equality scope) replaced by r2-sup2 Sec. 6.1 Lemma R (superset scope, audited); the equality case is recorded. |
| R-O2SU-3 | Theorem 5.1 | "Exact values" `444.53/666.79/889.06` narrowed to rounded values with the exact rationals. |
| R-O2SU-4 | Sec. 1.3 | "Smallest scale at which the audited analysis is set up" narrowed to the scale where the tier cap is `B`. |
| R-O2SU-5 | Sec. 3 guard proof | The implicit floor step `n_b >= n/(2u)` is justified. |
| R-O2SU-6 | Sec. 7, `V_3` | The support-to-profile argument is added and "the pair" is disambiguated from a pair component. |
| R-O2SU-7 | Sec. 5 after Theorem 5.1 | The uniform-spectrum/`M_G = c_G` statement is narrowed from VOTE's class to the ladder instances. |

## 14. What this audit does not do

It does not re-audit the imported machinery (r2-sup2/sup3/sup5, the wspec/wlist
minimal-multiple rounding, r2-mass, the pair's Eulerian facts, VOTE), it
constructs no branch, proves no lower bound for general `O(nL)` algorithms,
and does not touch `(PSOUND)`, `X8'`, `O2`, `E13` or milestone 2. The `(DET)`
failure at `V_2` is a route statement, and `V_2` is covered by sup2's
`(SUP')`; the `(I)` failure is a route obstruction for the weight clause, not
an estimator lower bound.

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O2SU-1..7 (applied on this audit branch); `O2` stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.
