# Independent audit of the O2 uniform-in-`h` note (`x10-o2-uniform-506.md`) (#506 milestone 2, `O2`/`E13`, exactly `epsilon = 1/20`)

Status: **independent audit**, session 50, 2026-12-22, branch
`research/506-s50-o2uniformaudit-20261222`, based on
`origin/research/506-s50-o2uniform-20261222` at `85967558`, with
`origin/optimal-noisy` (`aaa2d3ed`) merged in (it was already an ancestor).
The auditor wrote neither the audited note nor its verifier. The audited
objects are `docs/research/x10-o2-uniform-506.md` and
`docs/research/verify_506_x10_o2_uniform.py`; the audited verifier is
unchanged. The repairs below are applied to the note and to the `O2` entry of
the gap map on this audit branch only. Exactly `epsilon = 1/20` symmetric
substitution throughout; no other noise rate is considered. No Lean, no
manuscript change, no milestone completion. **`(SUP')` on all of `R2_open`,
`(P-complete)` and `(P-sound)` on `R2_open`, `(PSOUND)`, `X8'`, `O2` and
milestone 2 remain open; no leaf is upgraded.**

Read first in the accepted/repaired state on `origin/optimal-noisy`:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope
lock); the `O2` and `E13` entries of
[m2-gap-map-506.md](m2-gap-map-506.md) with all their `AUDIT-STATUS`
paragraphs; [x10-o2-fluct-506.md](x10-o2-fluct-506.md) with
[x10-o2-fluct-506-review.md](x10-o2-fluct-506-review.md) (`R-O2FL-1..6`);
[x10-o2-support-506.md](x10-o2-support-506.md) with
[x10-o2-support-506-review.md](x10-o2-support-506-review.md)
(`R-O2SU-1..7`); [x10-o2-constant-506.md](x10-o2-constant-506.md) with
[x10-o2-constant-506-review.md](x10-o2-constant-506-review.md)
(`R-O2C-1..8`); [x10-o2-polylog-506.md](x10-o2-polylog-506.md) with
[x10-o2-polylog-506-review.md](x10-o2-polylog-506-review.md)
(`R-O2PL-1..5`); [x10-o2-threshold-506.md](x10-o2-threshold-506.md) with
[x10-o2-threshold-506-review.md](x10-o2-threshold-506-review.md)
(`R-O2T-1..9`); [x10-o2-mid-506.md](x10-o2-mid-506.md) with
[x10-o2-mid-506-review.md](x10-o2-mid-506-review.md) (`R-O2M-1..7`);
[x10-o2-qs-506.md](x10-o2-qs-506.md) with
[x10-o2-qs-506-review.md](x10-o2-qs-506-review.md) (`R-O2Q-1..10`); and the
earlier `O2` notes and reviews. Where a note and an audit disagree, the
audited (repaired) statement is used.

Companion verifier written for this audit (no code shared with the packet
verifier): [verify_506_x10_o2_uniform_audit.py](verify_506_x10_o2_uniform_audit.py)
(standard library only; exact `int`/`Fraction`; logarithms from my own
`ln(1+z)` Taylor series with binary range reduction, not the packet's
`atanh` series; no floating point in any decision; no randomness; every
block fatal; `201` exact checks including a `16`-mutation black-box matrix on
the packet verifier; about `2` s and `16` MB peak).

## 0. Verdicts

AUDIT-STATUS quote for the `O2` entry:

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O2U-1..7 (applied on this audit branch); `O2` stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.

| # | Packet item | Verdict | Repairs |
|---|---|---|---|
| 1 | The exact expansion: `s^2 K_1` with `K_1 = 45472/855`, KL `(s^2/2)K_1 + O(s^3)`, checked independently | **PASS with repair.** `K_1` is exact (my Block A: `46327/855 - 1`), the KL pins are exact (Block B), and Theorem 2.3's expansion is correct. The general-mass wording of §0 row 1 and the scale paragraph is not: `s^2 K_1` bounds the chi-square on neither side for a general mixture. | R-O2U-1 |
| 2 | The scaling conclusion: `s = 1/h` is `Theta(h^{-2})`, the recorded scale is `Theta(h)` too large, the correct scale `h^{-1} sqrt(J t)` | **PASS with repairs.** The upper scale is proved uniformly (`chi2 <= K_2 s^2`), the exact two-point instance is `Theta(h^{-2})`, and the recorded `sqrt(J t)` is larger by `Theta(h)`. The `Theta(h^{-2})` lower bound is proved only at the exact two-point instance, not for every mixture, and `s = 1/h` is not attained by any mass vector (`s = 1/h` forces `M_G = h`, `m = (h-1,1)`, i.e. two distinct windows in a primitive word, which is impossible). Whether `s` can be small enough on `R2_small` for the obstruction to bite is OPEN. | R-O2U-1, R-O2U-7 |
| 3 | The profile maximum `O(ln J + x)` as a separate term; is the constant exact and where does it come from | **PASS with repair.** Theorem 3.2 is correct: `x` is the e-value tail parameter (Markov on the likelihood ratio), `2 ln(1944000 J)` is the net size, `18 ln 2` the model union bound, `1` the net resolution; it is an explicit bound, not a sharp constant. The proof's displayed `x'` is wrong. | R-O2U-3 |
| 4 | Whether a uniform bound is proved or only the scaling correction | **PASS with repairs.** An `h`-uniform Bernstein bound and an `h`-uniform profile-maximum e-value bound are proved; the uniform separation (`min_beta`) is not proved, as the note says. The obstruction is conditional on `Uhat = U`, which the note did not state, and on `s = 1/h`, which is not attained. | R-O2U-4, R-O2U-5, R-O2U-7 |
| 5 | Every exact computation: rerun the verifier; recompute a meaningful part independently | **PASS.** Packet verifier reruns `OK: 108 checks passed` (and `2107` with `--slow`); my independent code reproduces `K_1`, `K_2`, the three `h^2 KL` pins, `K(400)`, `T`, `H_0`, the exponent at `10^7`, the `(MAR)` threshold, `H_0(200)`, and the ladder chi-squares. | -- |
| 6 | Imports at their audited scope, in repaired form; no removed claim reintroduced | **PASS with repair.** All imports are at their repaired scope (`R-O2FL`, `R-O2SU`, `R1-R14`, `R-O2FL-4`); no withdrawn claim is reused. The selection step is imported from `r2-sup3` §5.2, which is stated on `Uhat = U`; the note did not carry that hypothesis. | R-O2U-4 |
| 7 | The failed approaches are recorded, not used | **PASS.** Sec. 7 lists four (sup-norm union bound, separation from `(DET)`, profile as `sqrt(J t)`, the `26/h^2` constant as an input); none is used in a proof. | -- |
| 8 | Scope: `O2`/`E13` `OPEN`, no leaf upgraded, milestone 2 not claimed, exactly `epsilon = 1/20`, no new axiom/sorry/admit | **PASS.** Both entries stay `OPEN` in the note and the gap map; the branch touches documentation only; the channel constants are `19/20` and `1/60`; no `axiom`, `sorry` or `admit` appears. | -- |
| 9 | The verifier: counts pinned, fatal blocks, exact parsing (not substring), non-vacuous, at least 10 further mutations | **PASS with observations.** `PINNED = 108` is asserted; every `check` raises; all decisions are exact `Fraction`/`int`; there is no parsing (it never reads the note). My `16` black-box mutations, including statement-level ones, are all killed. | -- |
| 10 | The gap-map update: accurate, labelled unaudited, no label upgraded | **PASS with repair.** The delivered paragraph is labelled `UNAUDITED` and upgrades no label, but it had a stale verifier count (`104`), a wrong ladder figure (`10^10`), and an imprecise `h` range. Corrected; the `AUDIT-STATUS` quote is added. | R-O2U-6 |

No item FAILs. The repairs are listed in §11 and are applied in
[x10-o2-uniform-506.md](x10-o2-uniform-506.md) and in the `O2` entry of
[m2-gap-map-506.md](m2-gap-map-506.md) with dated notes. The note's own
`O2`, `E13`, `X8'`, `(P-complete)`, `(P-sound)` and `(SUP')` labels stay
`OPEN`.

## 1. The exact expansion (item 1)

**`K_1` is exact, independently.** At one coordinate, with
`K(a,a) = 19/20` and `K(a,b) = 1/60`,
`sum_y K(a,y)^2/K(b,y) = 21660/400 + 20/68400 + 2/60 = 46327/855`, so
`K_1 = 46327/855 - 1 = 45472/855 = 53.1836...` and
`K_2 = (46327/855)^2 - 1 = 2145459904/731025 = 2934.98...`. My Block A
recomputes this from the four exact terms; it is not a copy of the packet's
values.

**Theorem 2.3 is correct.** For `q = (1-s) q_a + s q_b` and `p = q_a`,
`chi2(q||p) = s^2 sum_y (q_b(y)-q_a(y))^2/q_a(y) = s^2 K_1` exactly (the
`q_a` term cancels against `-2 sum q_b + sum q_a`), and the Taylor expansion
`(1+su) log(1+su) = su + s^2 u^2/2 - s^3 u^3/(6(1+xi u)^2)` gives
`KL = (s^2/2) K_1 + R`. The proof's `|R|` bound is valid: `|u| <= 56`, and
`sum q_a |u|^3 <= max|u| K_1`, so the displayed `K_2` in the remainder is
weaker than the proof's `K_1` but true.

**The pins.** With my own log brackets: `h^2 KL` at `h = 400, 10^5, 10^7`
is `25.4514397...`, `26.5869375...`, `26.5917641...`, inside the note's
`(25.4514, 25.4515)`, `(26.5869, 26.5870)`, `(26.5917, 26.5918)`; the limit
is `K_1/2 = 22736/855 = 26.5918128...`. Block B checks all three pins and
`h^2 chi2 = K_1` exactly at five values of `h`.

**The defect (R-O2U-1).** The expansion is stated for the two-point
one-coordinate mixture only. For a general mixture with weights `beta_w`,
`chi2(q||q_{w1}) = s^2 ||sum_w gamma_w v_w||^2`, `v_w = (q_w-q_{w1})/sqrt(q_{w1})`,
`gamma_w = beta_w/s`; the leading coefficient is not `K_1`. Exact
counterexamples (Block G): two windows at one coordinate with weights
`1/2, 1/2` give `23128/855 = 27.05 > s^2 K_1 = 11368/855`; three windows
with weights `1/3` each give `92512/7695 = 12.02 < s^2 K_1 = 181888/7695`.
So `s^2 K_1` is neither an upper nor a lower bound. Theorem 2.2's
`K_2 s^2` is the proved upper bound. The note now says so.

## 2. The scaling conclusion (item 2)

Every step checked:

* `s = 1 - max_w beta*_w = (M_G - max m_w)/M_G >= 1/h`, because
  `M_G <= h` and `M_G - max m_w >= 1` (at least two windows of positive
  multiplicity). Correct.
* Upper bound: `chi2 <= K_2 s^2 <= K_2/h^2` (Theorem 2.2) and `KL <= chi2`.
  Hence the standard deviation over `J` reads is at most
  `sqrt(J K_2 t)/h`.
* Lower bound at the exact instance: `chi2 = K_1/h^2` and
  `KL = K_1/(2h^2) + O(h^{-3})`, both `Theta(h^{-2})` (Theorem 2.3).
* Signal: `J KL <= J K_2/h^2`; comparable to the fluctuation when
  `J = Theta(h^2)`.
* Recorded scale: at `s = Theta(1)`, `chi2 = O(1)`; at `s = 1/h` the recorded
  `sqrt(J t)` is `Theta(h)` times `sqrt(J t)/h`.

The conclusion (the recorded scale is `Theta(h)` too large, the correct
upper scale is `h^{-1}sqrt(J t)`) is correct. What is not proved is the
`Theta` lower bound for an arbitrary mixture; the note now attributes the
exact `K_1` values to the exact instance and keeps `K_2` for the general
upper bound.

**`s = 1/h` is not attained (R-O2U-7).** `s = (M_G - m_max)/M_G = 1/h`
gives `M_G(h-1) = h m_max`; since `gcd(h,h-1) = 1` and `M_G <= h`, this
forces `M_G = h` and `m_max = h-1`, so the other windows have total
multiplicity `1` and `c_G = 2`. Both transitions between the two windows
occur, so `w_2 = shift(w_1)+c` and `w_1 = shift(w_2)+c'`; hence
`w_1 = shift^2(w_1)+cc'` and both windows are period-2, so every window is
period-2 and `S` has period 2 (or period 1 for odd `h`), contradicting
primitivity. Therefore the exact instance of Theorem 2.3 at `s = 1/h` is an
abstract mixture, not a possible mass vector, and the example `M_G = h`,
`m = (h-1,1)` of Corollary 4.3 does not exist. The lower bound `s >= 1/h`
stays true, but whether `s` is small enough on `R2_small` for the
obstruction to bite is **OPEN**. I also withdrew my first draft's claim that
`A^{h-1}C` realizes the case: it is in `R2_open`, but its component has
`L+1` windows and its mass deficit is `L/h`, not `1/h`.

## 3. The profile maximum (item 3)

**The statement is correct.** I re-derived (3.2): for fixed `W`, `beta`,
`Lambda(beta) = prod_r p_beta(Y_r)/q(Y_r)` is an e-value (`E_q Lambda = 1`
exactly). An `l_1` `delta`-net has at most `(3/delta)^{k-1} <= (3/delta)^2`
points; `|p_beta - p_{beta'}| <= delta` and `min p >= 1/648000`, so
`|log p_beta - log p_{beta'}| <= 648000 delta` per read. At
`delta = 1/(648000 J)`, Markov and the net union bound give
`P(max_beta sum log(p_beta/q) >= x'+1) <= (1944000 J)^2 e^{-x'}`.
At most `C(66,3) = 45760 < 2^18` models, so
`P(max_{W,beta} ... >= x'+1) <= 2^18 (1944000 J)^2 e^{-x'}`.

**The constant.** `x` is not a sharp constant; it is the free tail exponent
of the e-value inequality. `G(x) = 1 + x + 2 ln(1944000 J) + 18 ln 2`
collects: `1` for the net resolution, `x` for the Markov exponent,
`2 ln(1944000 J) = 2 ln(3 * 648000 J)` for the net size
`(3/delta)^2`, and `18 ln 2` for the `2^18`-model union bound. Every term is
`h`-free. The bound is loose by construction (`2^18` against `45760`, `k=3`
against `|U| <= 3`), which is harmless.

**The defect (R-O2U-3).** The proof says "another union bound with
`x' = x + 18 ln 2`", which leaves the net factor uncanceled: it gives
`(1944000 J)^2 e^{-x}`, not `e^{-x}`. The correct choice is
`x' = x + 18 ln 2 + 2 ln(1944000 J)`. The theorem statement is unchanged.

## 4. What is actually proved (item 4)

* **Proved.** Theorem 2.1 (the `h`-uniform floor), Theorem 3.1 (Bernstein for
  a fixed model with `h`-free constants), Theorem 3.2 (the profile-maximum
  e-value bound), Theorem 4.1 (the one-submodel Chernoff bound).
* **Not proved.** The separation `S_beta > M` for every `beta` and every
  smaller model. Theorem 3.1 controls the lower tail of `S_beta` at a fixed
  `beta` when `J KL_beta - M` exceeds the threshold; the sup over `beta`
  remains open, and Theorem 4.2 shows the obstruction. The note says this in
  Remark 3.3 and Theorem 5.1 item 3.
* **The obstruction is conditional (R-O2U-4).** `r2-sup3` §5.2 defines the
  selection rule on `Uhat = U` (Lemma 5.1). Theorem 4.2 named only the
  plurality event. `(DET)` implies `Uhat = U`, but at the instance of
  Corollary 4.3 `J/h^2 <= Jmax/H_0^2 < 0.07` while
  `2 ln(8 L Bcap/eps) > 59` (`Bcap >= h`, `eps = 1/1000`), so `(DET)` fails
  and `Uhat = U` is not discharged. The obstruction is a statement about the
  selection step given the split set, not an unconditional failure of the
  algorithm. The note now states the hypothesis.

## 5. Exact computations (item 5)

Rerun of the packet verifier:
`python3 docs/research/verify_506_x10_o2_uniform.py` gives
`OK: 108 checks passed` in about `0.2` s; `--slow` gives
`OK: 2107 checks passed`.

Independently recomputed with my own code (Blocks A-F of
[verify_506_x10_o2_uniform_audit.py](verify_506_x10_o2_uniform_audit.py)):

| Quantity | Note | My value |
|---|---|---|
| `K_1` | `45472/855` | same, from `46327/855 - 1` |
| `K_2` | `2145459904/731025` | same |
| `h^2 KL`, `h = 400` | `(25.4514, 25.4515)` | `25.4514397...` |
| `h^2 KL`, `h = 10^5` | `(26.5869, 26.5870)` | `26.5869375...` |
| `h^2 KL`, `h = 10^7` | `(26.5917, 26.5918)` | `26.5917641...` |
| `K_1/2` | `22736/855` | `26.5918128...` |
| `Kguard(400)` | `26214800` | same |
| `Jmax(400)` | `629155200000` | same |
| `K(400)` | `16356417` | same, by exact integer ceiling |
| `G_max(50)` | `146.77` | `146.77245...` |
| `T` | `(203.22, 203.23)` | `203.22754...` |
| `H_0` | `3014267` | same, both boundary sides |
| exponent at `h = 10^7` | `> 234` | `234.7626...` |
| `(MAR)` threshold | `199143^2 < ... < 199144^2` | `39658087869.31...` |
| `H_0(200)` | `23918654` | same, both boundary sides |
| `V_2` chi-square | `K_2/4` | `536364976/731025` |
| `V_3` chi-square | `171793216/263169` | same |
| `V_2` `J chi2`, `J = 12000` | `> 8.8 x 10^6` | `85818396160/9747 = 8804595.6...` |
| `V_3` `J chi2`, `J = 12000` | `> 7.8 x 10^6` | `687172864000/87723 = 7833431.3...` |

The `(MAR)` boundary uses `199143^2 = 39657934449` and
`199144^2 = 39658332736`.

## 6. Imports (item 6)

Checked against the repair tables of the accepted audits:

* at their repaired scope: the benchmark, `C_506`, `R2`, `K`, `Kguard`
  (`r2-sup2`), `R2_small`, `tau`, `G_tau` (`r2-sup5`, `r2-sup3` §1.1),
  `|U| <= 3`, the cluster lemma, the selection rule and `M = L`
  (`r2-sup3` §5.2 with `R1-R14` and `R-O2FL-4`), `Var(ell) <= chi2`
  (`R-O2FL` Theorem 4.1), the present-class implication from `(DET)`
  (`R-O2FL` Theorem 2.1), the ladder parameters (`R-O2SU`);
* no removed claim is reintroduced: not the fixed-truth `Q_s` theorem
  (`R-O2Q-6`), not `Q_s = O(1)` or `Q_s >= h/4^s` (`R-O2M-1`, `R-O2Q-8`), not
  the `(14/15)^2/30` constant, not the pre-repair `J_w <= 2m/h`.
* the one scope omission is `Uhat = U`, repaired by `R-O2U-4`.

## 7. Failed approaches (item 7)

Sec. 7 records: the sup-norm union bound over the simplex; deriving the
selection from `(DET)`; treating the profile maximum as a `sqrt(J t)`
fluctuation; using the unproved `26/h^2` constant as an input. I checked
that none is used as a positive result in the proofs; the obstruction of
Corollary 4.3 indeed uses only `K_2 s^2`, not `26/h^2`.

## 8. Scope (item 8)

`O2` and `E13` stay **OPEN** in the note and in the gap map. No leaf is
upgraded, no branch is constructed, milestone 2 is not claimed. The only
channel constants are `19/20` and `1/60` (exactly `epsilon = 1/20`). The
branch touches documentation only (no Lean file), and the note and verifier
contain no `axiom`, `sorry` or `admit`. The goal is not changed.

## 9. The verifier (item 9)

As delivered: `PINNED = 108` is asserted at the end; every `check` raises
`AssertionError`; all comparisons are on exact `Fraction`/`int`; there is no
randomness and no floating point in a decision. It has no parsing at all (it
never reads the note), so "exact parsing (not substring)" is vacuous rather
than violated; statement-level mutations of the *note* survive by
construction, which is a coverage limit, not a false claim. The slow block is
count-pinned too (`PINNED + 1999`).

My black-box matrix (Block H) applies `16` mutations to unique sites of the
packet verifier and requires a nonzero exit: the count pin `108 -> 107`;
`K_1`, the differing factor and the `K_2` formula; the `h = 400` upper pin;
`H_0`, `K(400)`, `Jmax`; the direction `H_0 < K(400)`; the `(MAR)` boundary
direction; the profile-margin threshold; the `V_2` `J chi2` threshold and the
`V_2` factor `4 -> 2`; the `b` constant; `H_0(200)`; a deleted check (caught
by the count pin). All `16` are killed.

## 10. The gap-map update (item 10)

The delivered `O2` Progress paragraph is labelled `UNAUDITED`, upgrades no
label, and keeps `O2`/`E13` `OPEN`. Three statements were wrong or stale
(R-O2U-6): the verifier count `104` (it is `108`); "exact `J chi2` above
`10^10`" (the exact values at `J = 12000` are `8.80 x 10^6` for `V_2` and
`7.83 x 10^6` for `V_3`, far *below* `10^10`); and "for `h >= H_0` ... inside
`R2`" (the range is `H_0 <= h < K(400)`). The `Theta(h^{-2})` phrasing and
the obstruction's conditionality are aligned with R-O2U-1 and R-O2U-4. The
`E13` entry is unchanged and keeps its `AUDIT-STATUS` (`R-O2P-1..9`, `O2`
stays `OPEN`). `verify_506_m2_gap_map.py` prints `OK` and
`scripts/check-research-docs.py` passes after the update.

## 11. Repairs (R-O2U-1..7)

| Repair | Location | Change |
|---|---|---|
| R-O2U-1 | [x10-o2-uniform-506.md](x10-o2-uniform-506.md) §0 row 1, §2.3 scale paragraph | The exact `s^2 K_1` expansion is narrowed to the two-point one-coordinate instance (Theorem 2.3); for a general mixture only `chi2 <= K_2 s^2` and `KL <= chi2` are kept. Exact counterexamples: `23128/855 > s^2 K_1` (two windows, `s = 1/2`) and `92512/7695 < s^2 K_1` (three windows, `s = 2/3`). The upper scale `h^{-1} sqrt(J K_2 t)` and the `Theta(h)`-too-large conclusion are retained. |
| R-O2U-2 | Theorem 3.1, (3.1), and Remark 3.3 | The displayed tail is corrected from `S_beta - J KL_beta >= ...` to `J KL_beta - S_beta >= ...`: Bernstein bounds the upper tail of `ell_beta - E ell_beta`, which is the lower tail of `S_beta`; the reversed summands' one-sided bound can exceed `b_beta`. The `Consequently` line and Theorem 5.1 item 2 were already in the correct direction. Remark 3.3 now says "lower fluctuation of `S_beta`". |
| R-O2U-3 | Theorem 3.2 proof | `x' = x + 18 ln 2` is replaced by `x' = x + 18 ln 2 + 2 ln(1944000 J)`; the former leaves the net factor `(1944000 J)^2` uncanceled. The statement (3.2) is unchanged. |
| R-O2U-4 | Theorem 4.2, Corollary 4.3, §0 row 3, ledger Assumptions | Added the hypothesis `Uhat = U` (the split-set event of `r2-sup3` Lemma 5.1), on which the selection rule is defined. `(DET)` implies it but fails at the instance, so the obstruction is conditional and does not establish an unconditional algorithm failure. |
| R-O2U-5 | Corollary 4.3, §0 row 3 | `for every h >= H_0` is narrowed to `H_0 <= h < K(400)` (`h in R2`); the range is nonempty since `H_0 < K(400)`. |
| R-O2U-6 | `O2` entry of [m2-gap-map-506.md](m2-gap-map-506.md) | The Progress paragraph's verifier count `104 -> 108`, the ladder figure `10^10 -> 8.8 x 10^6` and `7.8 x 10^6`, the `h` range, the exact-instance `Theta` phrasing and the obstruction's conditionality are corrected; the `AUDIT-STATUS` quote is added; no label changes. |
| R-O2U-7 | [x10-o2-uniform-506.md](x10-o2-uniform-506.md) §2.3, Corollary 4.3, §0 row 3, ledger | `s = 1/h` is a lower bound, not an attained value: it forces `M_G = h` and `m_max = h-1`, hence `c_G = 2`, which is impossible for a primitive word (period 2). The corollary's example `M_G = h`, `m = (h-1,1)` is marked nonexistent and the statement vacuous; the exact instance of Theorem 2.3 is abstract. |

## 12. The note's Result and ledger, row by row

* **Question.** Is there a uniform-in-`h` fluctuation bound for the
  separation step of Lemma 5.2 with the correct scaling, and what is its
  exact status? -- Correctly posed.
* **Result.** Correct after R-O2U-1, R-O2U-4, R-O2U-5: the upper scale is
  `h^{-1}sqrt(J t)` (exact two-point instance `Theta(h^{-2})`, general
  `chi2 <= K_2/h^2`); the recorded scale is `Theta(h)` too large; the
  profile maximum is a separate `O(ln J + x)` term; an `h`-uniform Bernstein
  bound (after R-O2U-2) and profile e-value bound are proved; the obstruction
  is conditional on `Uhat = U`, on `s = 1/h` (not attained, R-O2U-7) and on
  `H_0 <= h < K`; Lemma 5.2, `O2`, `E13` stay `OPEN`.
* **Epistemic class.** Correct: Theorems 2.1, 2.2, 2.3, 3.1, 3.2, 4.1, 4.2,
  Corollary 4.3 and Theorem 5.1 are proved (with the audited imports and
  conditional hypotheses); the numerical brackets are computed exact
  evidence; the sup over weights and Lemma 5.2 are open. No general lower
  bound for `O(nL)` algorithms is claimed.
* **Assumptions.** Correct after R-O2U-4 (adds `Uhat = U`), R-O2U-5 (`h`
  in `R2`) and R-O2U-7 (`s = 1/h` is a lower bound, not an attained value):
  exactly `epsilon = 1/20`; the scope lock; `L >= 400`;
  `S in C_506 cap R2`; `R2_small`; the exact cluster; `Uhat = U`; the
  plurality event; `J <= m <= 60 L Kguard`; `M = L`.
* **Evidence.** The proofs and the packet verifier (`108` default, `2107`
  with `--slow`); my verifier reproduces the exact arithmetic (`201` checks).
* **Failed approaches.** Recorded in Sec. 7, none used.
* **Recommended next packet.** (a) Close the sup over weights for `h < H_0`
  (localized Bernstein near the KL minimizer, exact profile expansion);
  (b) a different selection rule (margin `O(1)`, or a profile-calibrated
  likelihood-ratio threshold) on `R2_small` below `H_0`; (c) the weight
  clause `(I)`. These stay within `O2`/milestone 2.
* **Branch and commit.** `research/506-s50-o2uniform-20261222` at
  `85967558`, based on `origin/optimal-noisy` at `aaa2d3ed`; audited on
  `research/506-s50-o2uniformaudit-20261222`.

## 13. What this audit does not do

It does not re-audit the imported machinery (`r2-sup2`, `r2-sup3`,
`r2-sup5`, `r2-open`, `x10-o2-fluct`, `x10-o2-support`), it constructs no
branch, proves no lower bound for general `O(nL)` algorithms, and does not
touch `(PSOUND)`, `X8'`, `O2`, `E13` or milestone 2. It does not decide
whether `Uhat = U` holds at the obstruction instance (it is not implied by
`(DET)` there), it does not determine the smallest attainable `s` on
`R2_small`, and it does not close the sup over weights.

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O2U-1..7 (applied on this audit branch); `O2` stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.
