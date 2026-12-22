# Independent audit of the O2 selection-rule note (`x10-o2-selrule-506.md`) (#506 milestone 2, `O2`/`E13`, exactly `epsilon = 1/20`)

Status: **independent audit**, session 50, 2026-12-22, branch
`research/506-s50-o2selruleaudit-20261222`, based on
`origin/research/506-s50-o2selrule-20261222` at `c05defb8`, with
`origin/optimal-noisy` (`a873b406`) merged in (it was already an ancestor).
The auditor wrote neither the audited note nor its verifier. The audited
objects are `docs/research/x10-o2-selrule-506.md` and
`docs/research/verify_506_x10_o2_selrule.py`; the audited packet verifier
is unchanged. The repairs below are applied to the note and to the `O2`
entry of the gap map on this audit branch only. Exactly `epsilon = 1/20`
symmetric substitution throughout; no other noise rate is considered. No
Lean, no manuscript change, no milestone completion. **`(SUP')` on all of
`R2_open`, `(P-complete)` and `(P-sound)` on `R2_open`, `(PSOUND)`,
`X8'`, `O2`, `E13` and milestone 2 remain open; no leaf is upgraded.**

Read first in the accepted/repaired state on `origin/optimal-noisy`:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope
lock); the `O2` and `E13` entries of [m2-gap-map-506.md](m2-gap-map-506.md)
with all their `AUDIT-STATUS` paragraphs; [x10-o2-supclose-506.md](x10-o2-supclose-506.md)
with [x10-o2-supclose-506-review.md](x10-o2-supclose-506-review.md)
(`R-O2SC-1..10`); [x10-o2-uniform-506.md](x10-o2-uniform-506.md) with
[x10-o2-uniform-506-review.md](x10-o2-uniform-506-review.md) (`R-O2U-1..7`);
[x10-o2-fluct-506.md](x10-o2-fluct-506.md) with
[x10-o2-fluct-506-review.md](x10-o2-fluct-506-review.md) (`R-O2FL-1..6`);
[x10-o2-support-506.md](x10-o2-support-506.md) with
[x10-o2-support-506-review.md](x10-o2-support-506-review.md)
(`R-O2SU-1..7`); [x10-o2-constant-506.md](x10-o2-constant-506.md) with
[x10-o2-constant-506-review.md](x10-o2-constant-506-review.md)
(`R-O2C-1..8`); [x10-o2-mid-506.md](x10-o2-mid-506.md) with
[x10-o2-mid-506-review.md](x10-o2-mid-506-review.md) (`R-O2M-1..7`); and
the earlier `O2` notes and reviews. Where a note and an audit disagree, the
audited (repaired) statement is used.

Companion verifier written for this audit (no code shared with the packet
verifier): [verify_506_x10_o2_selrule_audit.py](verify_506_x10_o2_selrule_audit.py)
(standard library only; exact `int`/`Fraction`; logarithms from my own
`atanh` series after a binary *and* `4/3` range reduction, with a geometric
remainder, not the packet's code; square roots as exact rational brackets at
scale `10^40`; no floating point in any decision; no randomness; every block
fatal; `349` checks before the count pin (`321` with `--quick`), including
`14` black-box mutations of the packet verifier, about `80` s and under
`30` MB peak).

## 0. Verdicts

AUDIT-STATUS quote for the `O2` entry:

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O2SR-1..10 (applied on this audit branch); `O2` stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.

| # | Packet item | Verdict | Repairs |
|---|---|---|---|
| 1 | A different selection rule (margin `O(1)`, or profile-calibrated likelihood ratio) on `R2_small` below `H_0`: exact statement, constants, proof, or the exact obstruction | **PASS with repairs.** The identification of the two rules is correct (Definition 2.1: the `M`-rule is the likelihood-ratio threshold rule at `2M`), the calibration `M = G(x)` is correct and is the smallest value the profile e-value bound gives (Lemma 2.2), and `G(50) = 146.7724... < L`. The exact thresholds recompute (`H_1 = 32767`, `H_2 = 2286`, `H_1* = 117540`), the mean obstruction is correct at one differing coordinate (`Hs = 144493`), and the rule-independent two-point bound (Theorem 5.1) is correct. But the threshold proofs use `kappa >= 20 s_W^2` outside its proved range, `chi2_max(W) <= K_2 s_W^2` for two-word `W` is false, `H_2` is one-word only, `H_1*` is one-word at `|U| = 1` only, and Theorem 3.1's selection conclusion is narrowed (same-size models, model count). | R-O2SR-4, R-O2SR-5 |
| 2 | The weight clause `(I)` if reached | **PASS.** Not reopened: the note imports the audited refutation at `V_2`, `V_3`, `V_4` for the audited route (support Theorem 6.1 with `R-O2SU-1..7`) and explicitly leaves a different weight estimator open. No claim is removed or promoted. | -- |
| 3 | Every exact computation: rerun the verifier; recompute a meaningful part independently | **PASS with repairs.** The packet verifier reruns `OK: 330 checks passed` (about `24` s; the note says about `15` s). My independent code reproduces `K_1`, `K_2`, `Kguard(400)`, `Jmax`, `G(50)`, `B`, `t`, `A`, `H_0` (both sides), `H_1`, `H_2`, `H_1*`, `H_crit`, `Hs` (both sides), the KL series coefficients `c_2, c_3, c_4`, the `z` pins, the `V_2`/`V_3` bracket and the `J = 30L` threshold `6915`. The `J = Jmax` two-point threshold is `60215014`, not `60191641`. | R-O2SR-6 |
| 4 | Imports at their audited scope, in repaired form; no removed claim reintroduced | **FAIL as written; repaired.** The note reintroduces the identity `kappa(W) = KL_1(s)` removed by `R-O2SC-4` (Lemma 4.2) and uses `chi2 = K_1 s^2` beyond the one-coordinate instance, removed as a general statement by `R-O2U-1` (`H_1*`). The additive Bernstein term (`R-O2SC-6`) and the model union bookkeeping (`R-O2SC-2`, `ln 7`) are now present, and `s = 1/h` is used only as a lower bound (`R-O2U-7`). | R-O2SR-2, R-O2SR-4 |
| 5 | The failed approaches are recorded, not used | **PASS.** Sec. 8 records four and none is used as a positive result after `R-O2SR-2` (before it, the `kappa = KL_1` line was a recorded failed claim that reappeared in Lemma 4.2). | R-O2SR-2 |
| 6 | Scope: `O2`/`E13` `OPEN`, no leaf upgraded, milestone 2 not claimed, exactly `epsilon = 1/20`, no new axiom, `sorry` or `admit` | **PASS.** Both entries stay `OPEN`; the note states exactly `epsilon = 1/20`; it contains no `axiom`, `sorry` or `admit`; the branch touches documentation only. | -- |
| 7 | The verifier: counts pinned, every block failure fatal, exact parsing (not substring), non-vacuous; at least 10 further mutations including statement-level ones | **PASS with repairs.** `PINNED = 330` is asserted (and `8329` with `--slow`), every `check` raises, all decisions are exact `Fraction`/`int`, there is no randomness and no document parsing (so "exact parsing" is not applicable). Its thirteen "semantic mutations" are self-contained false assertions, not mutations of its own inputs (the `R-O2SC-8` weakness). Two bracket directions are unsound: the `z <= 1/4` conclusions use `rho_hi`, and the `Hs` lower side uses the upper log bracket. There is a stale comment (`h >= 84905721` next to the `60191641` pin). My `14` black-box mutations, including statement-level ones, are all killed. | R-O2SR-7 |
| 8 | The gap-map update: accurate, labelled unaudited, no label upgraded | **PASS with repairs.** The delivered Progress paragraph is labelled `UNAUDITED` and upgrades no label, but it repeated the wrong `60191641` threshold and the "every submodel" range. Corrected; the `AUDIT-STATUS` quote is added; `O2` and `E13` stay `OPEN`. | R-O2SR-8 |

The central numeric claims are not bare PASSes. The repairs are
listed in §9 and are applied in [x10-o2-selrule-506.md](x10-o2-selrule-506.md)
and in the `O2` entry of [m2-gap-map-506.md](m2-gap-map-506.md) with dated
notes. The note's own `O2`, `E13`, `X8'`, `(P-complete)`, `(P-sound)` and
`(SUP')` labels stay `OPEN`.

## 1. The selection rule (item 1)

**The two rules coincide, and the calibration is correct.** For a margin
`M`, `loglik(W) >= max - M` is equivalent to
`2 (max - loglik(W)) <= 2M`, so the `M`-rule is the likelihood-ratio
threshold rule with threshold `2M` on `2 (max - loglik(W))` (Definition
2.1). On the e-value event `E_x` of the profile bound,
`max_{W,beta} sum_r log(p_beta/q) <= G(x)`, and `loglik(G) >= sum_r log q`
because `beta*` is feasible for `G`; hence
`max_W loglik(W) - loglik(G) <= G(x)` (Lemma 2.2(1)). A smaller margin does
not follow from `E_x` alone, so `M = G(x)` is the smallest margin this bound
certifies. At `L = 400`, `J = Jmax`, `G(50) = 146.7724...` is inside
`(146.77, 146.78)`, below `L` by more than `253`.

**Theorem 3.1** is Theorem 4.1(1) of the repaired supclose note
(`R-O2SC-2`, `R-O2SC-6`) with `M = G(x)` and Lemma 2.2(1). The criterion
(3.1) is the correct one and the `ln 7` is present. What is missing is in
the selection conclusion, not in the criterion (R-O2SR-5): the union bound
is over the at most `7` *subsets of* `G`, while the candidate family has up
to `4^{|U|}` words; and a same-size model `W' != G` within the margin would
win the lexicographic tie-break. The theorem's conclusion is narrowed: under
(3.1) the rule selects a model of size at least `c_G` (`G` if `G` is the
first size-`c_G` candidate).

**The thresholds.** I recompute the criterion
`J kappa - M > sqrt(2 J chi2 t) + (2/3) B t + 3 + (k-1) ln(3J) + ln 7`
at `M = G(50)`, `J = Jmax`, `t = 50 ln 2` with two-sided certified
brackets:

| row | value | both sides |
|---|---|---|
| `H_1` (`c = 20`, `v = K_2`) | `32767` | holds at `32767`, fails at `32768` |
| `H_2` (`c = 98/75`, `v = K_2`) | `2286` | holds at `2286`, fails at `2287` |
| `H_1*` (`c = K_1/2`, `v = K_1`) | `117540` | holds at `117540`, fails at `117541` |
| `H_crit` (limit coefficient, mean only) | `144503` | `J (K_1/2)/H^2 <= G + A` first at `144503` |
| `Hs` (`KL_1` bracket) | `144493` | `J KL_1(1/Hs) <= G + A < J KL_1(1/(Hs-1))` |

The values agree with the note. The *ranges* in which they are proved do
not (R-O2SR-4): `kappa >= 20 s_W^2` is Lemma 2.3 only for `s_W <= 1/400`,
and the exact value at `s = 1/48` is already below `20 s^2`
(`0.008676... < 0.008680...`). For `s_W >= 1/400` the Pinsker floor pays at
`h = H_1` already (the criterion at `s = 1/400` is satisfied), so `H_1` is
recoverable by a case split. `H_2` is not: for a two-word `W` the bound
`chi2_max(W) <= K_2 s_W^2` is false - at `G = {(0,0),(0,1),(1,1)}`,
`beta* = (4/10,5/10,1/10)` (masses `(160,200,40)` at `h = 400`),
`W = {(0,0),(0,1)}`, `s_W = 1/10`, the exact maximum is
`876552376/18275625 = 47.96...` against `K_2 s_W^2 = 29.34...` - so the
`H_2` row is narrowed to one-word submodels.

**Below `H_0`.** Theorem 4.1 is correct for one differing coordinate
(`d = 1`, `Hs = 144493`), but not as stated for `d >= 2` (R-O2SR-3): at
`h = Hs`, `d = 2`, `Jmax * 2 * KL_1(1/Hs) > G + A`, so the claimed
`Jmax kappa(W) <= G + A` fails. The two-point theorem (Theorem 5.1) is
correct and is the honest obstruction: it is rule-independent and
reduces the question to the mass deficit `s`, whose minimum on `R2_small`
is open.

## 2. The weight clause `(I)` (item 2)

`(I)` is not reopened. The note imports the refutation at `V_2`, `V_3`,
`V_4` for every admissible parameter of the audited route
([x10-o2-support-506.md](x10-o2-support-506.md) Theorem 6.1 with
`R-O2SU-1..7`, **imported audited**) and says that a different weight
estimator is open and not decided here. That is the repaired scope; the
refutation is not a refutation of VOTE's own block data (support §0), which
the note does not claim. No claim removed by `R-O2SU` is reintroduced.

## 3. Exact computations (item 3)

Rerun: `python3 docs/research/verify_506_x10_o2_selrule.py` gives
`OK: 330 checks passed` in about `24` s (the note says about `15` s; the
count is right, the time is a machine-dependent remark).

Independently recomputed with my own code
([verify_506_x10_o2_selrule_audit.py](verify_506_x10_o2_selrule_audit.py)):

| quantity | note | my value |
|---|---|---|
| `K_1` | `45472/855` | same, from `46327/855 - 1` |
| `K_2` | `2145459904/731025` | same, `2934.865...` |
| `Kguard(400)` | `26214800` | same |
| `Jmax(400)` | `629155200000` | same |
| `G(50)` | `(146.77, 146.78)` | `146.77245...` |
| `B` | `(25.66, 25.67)` | `25.66468...` |
| `t` | `(34.65, 34.66)` | `34.65736...` |
| `A` | `(654, 655)` | `654.45843...` |
| `H_0` | `3014267` | same, both boundary sides |
| `H_1`, `H_2`, `H_1*` | `32767, 2286, 117540` | same, both sides |
| `H_crit`, `Hs` | `144503, 144493` | same, both sides |
| `c_2, c_3, c_4` | `263322668/731025`, ... | same, own polynomial code |
| `KL(V_2||V_3)` | `(0.34, 0.35)` | same, `(0.34, 0.35)` |
| `J = 30L` two-point threshold | `6915` | same, both sides |
| `J = Jmax` two-point threshold | `60191641` | **`60215014`**, both sides |

The last row is a real error, not a convention (R-O2SR-6, §7).

## 4. Imports (item 4)

Checked against the repair tables of the accepted audits:

* at their repaired scope: the benchmark, `C_506`, `R2`, `K`, `Kguard`
  (`r2-sup2`, `r2-open-wspec`), `R2_small`, `tau`, `G_tau`, `c_G <= 3`,
  diameter `<= 2`, `|U| <= 3`, the cluster lemma, the selection rule and
  `(DET)` (`r2-sup3` §1-§5.2 with `R1-R14` and `R-O2FL-4`),
  `Var(ell) <= chi2` (`R-O2FL` Theorem 4.1), the `h`-uniform floor and the
  profile e-value bound (`R-O2U` Theorems 2.1 and 3.2), the localized
  Bernstein bound and the criterion (`R-O2SC` Theorems 3.3 and 4.1),
  `KL_1 >= 20 s^2` for `s <= 1/400` and the one-coordinate closed form
  (`R-O2SC` Lemma 2.3, Theorem 2.2), the Pinsker floor (`R-O2SC` Lemma 5.1
  with `R-O2SC-7`), and the `(I)` refutation (`R-O2SU`);
* reintroduced and repaired: `kappa(W) = KL_1(s)` (`R-O2SC-4`) in Lemma
  4.2, and `chi2 = K_1 s^2` as a general one-word variance (`R-O2U-1`) in
  the `H_1*` sentence;
* respected: `s = 1/h` is not attained (`R-O2U-7`) - the note uses only
  `s >= 1/h`; the additive Bernstein term (`R-O2SC-6`) is included; the
  model union bookkeeping (`R-O2SC-2`) is included as `ln 7` for the subset family (the model-count issue is `R-O2SR-5`).

## 5. Failed approaches (item 5)

Sec. 8 records: closing the sup by a smaller margin alone; a rule that
prefers the larger model; a rule calibrated by the observed profile
curvature; treating `s = 1/h` as attained or `kappa(W) = KL_1(s)`. I checked
that none is used as a positive result in the repaired note. The fourth was
used in Lemma 4.2 as delivered; `R-O2SR-2` removes it.

## 6. Scope (item 6)

`O2` and `E13` stay **OPEN** in the note and in the gap map. No leaf is
upgraded and milestone 2 is not claimed. The only channel constants are
`19/20` and `1/60` (exactly `epsilon = 1/20`). The branch touches
documentation only (no Lean file), and neither the note nor the verifier
contains `axiom`, `sorry` or `admit`. The goal is not changed.

## 7. The verifier (item 7)

As delivered: `PINNED = 330` is asserted at the end (the slow block is
`PINNED + 7999`), every `check` raises `AssertionError`, all comparisons are
on exact `Fraction`/`int`, there is no randomness and no floating point in a
decision. It never reads a document, so "exact parsing" is not applicable
rather than violated.

Weaknesses: the thirteen "semantic mutations" are self-contained false
assertions (for example `Fraction(45471, 855) == K1`) rather than
mutations of the verifier's own inputs (the `R-O2SC-8` pattern); the
`z <= 1/4` conclusions compute `z = reads * (1 - r_hi)` with `r_hi` an
*upper* bracket of the affinity, which is a *lower* bound of the true
`z = reads * (1 - rho)`, so `z <= 1/4` is not established (it needs
`rho_lo`); the `Hs` lower side uses `kl1_hi`, which is also the wrong
direction; and the comment `h >= 84905721` beside the `60191641` pin is
stale.

My black-box matrix applies `14` mutations to unique sites of the packet
verifier and requires a nonzero exit: the count pin `330 -> 329`; `K_1`;
the `K_2` statement; `H_0`; the margin direction `g_hi < L0`; `H_1`; the
maximality statement at `H_1`; `H_2`; the threshold-chain statement; `Hs`;
the `J = 30L` threshold; the `z` cap direction; the `s^2` series pin; and
the channel row sum. All `14` are killed.

## 8. The gap-map update (item 8)

The delivered Progress paragraph is labelled `UNAUDITED`, upgrades no
label, and keeps `O2`/`E13` `OPEN`. It repeated `60191641` (correct:
`60215014`), described `H_2` as covering "every submodel" (one-word only),
and attributed `32129, 2282, 105178` to the audit while the audited
supclose table gives `32203, 2283, 106435` under a different additive
convention. These are corrected (`R-O2SR-8`, `R-O2SR-9`), the
`AUDIT-STATUS` paragraph is added, and the `E13` entry is unchanged
(`LABEL: OPEN`, `R-O2P-1..9`). `verify_506_m2_gap_map.py` prints `OK` and
`check-research-docs.py` passes after the update.

## 9. Repairs (R-O2SR-1..10)

| # | Location | Repair |
|---|---|---|
| R-O2SR-1 | Lemma 4.1, proof | The delivered identity `d/ds KL_1 = KL(r||p) + KL(p||q_s)` is false; the exact identity is `d/ds KL_1 = KL(r||p) + KL(p||q_s) - KL(r||q_s)` (exact log-linear check at `s = 1/3`). Monotonicity is kept, from convexity and derivative `0` at `s = 0`. |
| R-O2SR-2 | Lemma 4.2, (4.1), proof | `kappa(W) = KL_1(s)` holds only at one differing coordinate (`R-O2SC-4`); the general bound is `kappa(W) <= d KL_1(s)`, and `KL_1(s) <= KL_1(1/h)` is backwards since `s >= 1/h`. Narrowed to (4.1). |
| R-O2SR-3 | Theorem 4.1, proof, §0 row 1, ledger | Narrowed to `d = 1`: at `d = 2`, `h = Hs`, `Jmax 2 KL_1(1/Hs) > G + A`, so the claimed obstruction fails. `Hs = 144493` stays for `d = 1`. |
| R-O2SR-4 | Theorem 3.2, Remark 3.3, §0 row 1, ledger | `kappa >= 20 s_W^2` only for `s_W <= 1/400` (case split added; the floor pays beyond); `H_2` narrowed to one-word `W` (`chi2_max <= K_2 s_W^2` is false at a two-word instance); `H_1*` narrowed to `|U| = 1` and kept computed exact only. |
| R-O2SR-5 | Theorem 3.1, proof, §0 row 4 | The delivered selection conclusion is narrowed: the union bound covers only the `7` subsets of `G` (the candidate family has up to `4^{|U|}` words, at most `ln(43744)` at `|U| = 3`), and a same-size model `W' != G` within the margin would win the tie-break. The theorem now concludes that the rule selects a model of size at least `c_G` (`G` if `G` is the first size-`c_G` candidate). |
| R-O2SR-6 | Theorem 5.4 table, Remark 5.5, Sec. 6, ledger; §5.1 heading | The `J = Jmax`, `m = 4` threshold is `60215014`, not `60191641` (the true `z` at `60191641` is `0.250194... > 1/4`); the upper side is at `60215013`. The heading "tightest" is renamed: tightness is not proved. |
| R-O2SR-7 | Companion-verifier paragraph | Recorded: the `z` pins need `rho_lo`, the `Hs` lower side needs `kl1_lo`, the mutations are self-contained, and the `84905721` comment is stale. The audit verifier supplies the two-sided pins and the black-box matrix. |
| R-O2SR-8 | `O2` entry of [m2-gap-map-506.md](m2-gap-map-506.md) | The Progress paragraph's `60191641` is corrected to `60215014`, "every submodel" to one-word, the `M = L` attribution reworded, and the `AUDIT-STATUS` quote is added; no label changes. |
| R-O2SR-9 | §0 row 1 | The values `32129, 2282, 105178` are this note's recomputation with the worst-case `k = 3` additive term; the audited supclose values are `32203, 2283, 106435` under a different additive convention. Reworded. |
| R-O2SR-10 | Header, ledger "Branch and commit" | The branch merged `origin/optimal-noisy` at `a873b406`; `dc4e9b46` was the reading tip of the prompt. Corrected. |

## 10. The note's Result and ledger, row by row

* **Question.** Correctly posed: a different selection rule on `R2_small`
  below `H_0`, or its exact obstruction.
* **Result.** Correct after R-O2SR-3..6: the two rules coincide and
  `M = G(x) = 146.77...`; the criterion certifies `h <= 32767` (one word,
  with the case split) and `h <= 2286` (floor, one word), and `117540` only
  at `|U| = 1` with the unproved limit coefficient; the mean obstruction
  holds at `d = 1` for `s <= 1/144493`; the two-point bound is
  rule-independent with exact constants, giving a sum of errors at least
  `1/2` for `h >= 6915` at `J = 30L` and `h >= 60215014` at `J = Jmax`;
  the exact minimum of `s` is open.
* **Epistemic class.** Correct after R-O2SR-1..5: the monotonicity, not the
  delivered identity, is proved for Lemma 4.1; Lemma 4.2 and Theorem 4.1
  are narrowed; `H_2` and `H_1*` are narrowed; Theorem 3.1's selection
  conclusion is narrowed. Theorem 5.1 and the coefficient identity of Theorem 5.4
  are proved; the numerical brackets are computed exact evidence.
* **Assumptions.** Correct: exactly `epsilon = 1/20`; the scope lock;
  `L >= 400`; `S in C_506 cap R2`; `R2_small`; the exact cluster;
  `Uhat = U`; `J <= m <= 60 L Kguard`; and the local mass vectors of
  Definition 5.3 are not shown realizable.
* **Evidence.** The proofs and the packet verifier (`330` default, `8329`
  with `--slow`), plus my audit verifier (`350` default including `14`
  mutations, `322` with `--quick`).
* **Failed approaches.** Recorded in Sec. 8; none is used after the repairs.
* **Recommended next packet.** The exact minimum of `s` on `R2_small`
  (equivalently, which mass vectors are realizable), and the exact interior
  infimum of `kappa(W)/s_W^2`; the multi-word `chi2_max` and the same-size
  selection are additional named sub-obligations.
* **Branch and commit.** `research/506-s50-o2selrule-20261222`, merged
  `origin/optimal-noisy` at `a873b406`; audited on
  `research/506-s50-o2selruleaudit-20261222`.

## 11. What this audit does not do

It does not re-audit the imported machinery (`r2-sup2`, `r2-sup3`,
`r2-sup5`, `r2-open`, `x10-o2-fluct`, `x10-o2-support`, `x10-o2-uniform`,
`x10-o2-supclose`), it constructs no branch, proves no lower bound for
general `O(nL)` algorithms, and does not touch `(PSOUND)`, `X8'`, `O2`,
`E13` or milestone 2. It does not determine the smallest attained mass
deficit on `R2_small`, does not close the sup over weights, and does not
decide the multi-word `chi2_max` or the same-size selection.

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O2SR-1..10 (applied on this audit branch); `O2` stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.
