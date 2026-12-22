# Independent audit of the O2 fluctuation note (`x10-o2-fluct-506.md`) (#506 milestone 2, `O2`/`E13`, exactly `epsilon = 1/20`)

Status: **independent audit**, session 50, 2026-12-22, branch
`research/506-s50-o2fluctaudit-20261222`, based on
`origin/research/506-s50-o2fluct-20261222` at `d96a2ef4` (packet commit
`cb2e5a63` plus the merge of `origin/optimal-noisy` at `1954559a`), with
`origin/optimal-noisy` merged in (it was already an ancestor). The auditor
wrote neither the audited note nor its verifier. The audited objects are
`docs/research/x10-o2-fluct-506.md` and
`docs/research/verify_506_x10_o2_fluct.py`; the audited verifier is
unchanged. The repairs below are applied to the note and to the `O2` entry
of the gap map on this audit branch only. Exactly `epsilon = 1/20`
symmetric substitution throughout; no other noise rate is considered. No
Lean, no manuscript change, no milestone completion. **`(SUP')` on all of
`R2_open`, `(P-complete)` and `(P-sound)` on `R2_open`, `(PSOUND)`, `X8'`,
`O2` and milestone 2 remain open; no leaf is upgraded.**

Read first in the accepted/repaired state on `origin/optimal-noisy`:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope
lock); the `O2` and `E13` entries of [m2-gap-map-506.md](m2-gap-map-506.md)
with all their `AUDIT-STATUS` paragraphs;
[r2-sup3-506.md](r2-sup3-506.md) §5 with
[r2-sup3-audit-506.md](r2-sup3-audit-506.md) and
[r2-sup3-reaudit-506.md](r2-sup3-reaudit-506.md) (repairs `R1-R14`);
[x10-o2-support-506.md](x10-o2-support-506.md) with
[x10-o2-support-506-review.md](x10-o2-support-506-review.md)
(`R-O2SU-1..7`); [x10-o2-constant-506.md](x10-o2-constant-506.md) with
[x10-o2-constant-506-review.md](x10-o2-constant-506-review.md)
(`R-O2C-1..8`); [x10-o2-polylog-506.md](x10-o2-polylog-506.md) with its
review (`R-O2PL-1..5`); [x10-o2-threshold-506.md](x10-o2-threshold-506.md)
with its review (`R-O2T-1..9`); [x10-o2-qs-506.md](x10-o2-qs-506.md) with
[x10-o2-qs-506-review.md](x10-o2-qs-506-review.md) (`R-O2Q-1..10`);
[x10-o2-mid-506.md](x10-o2-mid-506.md) with
[x10-o2-mid-506-review.md](x10-o2-mid-506-review.md) (`R-O2M-1..7`);
[x10-o2-sup-506.md](x10-o2-sup-506.md) with its review (`R-O2S-1..4`);
[x10-o2-agg-506.md](x10-o2-agg-506.md) with its review (`R-O2A-1..8`);
[x10-o2-win-506.md](x10-o2-win-506.md) with its review (`R-O2W-1..8`);
[r2-sup2-506.md](r2-sup2-506.md) (`K = ceil(L sqrt(V^L))`, `R2`, the
`Kguard` bound); [r2-pos-506.md](r2-pos-506.md) with its review
(`R-O2P-1..9`). Where a note and an audit disagree, the audited (repaired)
statement is used.

Companion verifier written for this audit (no code shared with the packet
verifier): [verify_506_x10_o2_fluct_audit.py](verify_506_x10_o2_fluct_audit.py)
(standard library only; exact `int`/`Fraction`; logarithms from my own
alternating `ln(1+z)` series with a binary-mantissa reduction, not the
packet's `atanh` series; no floating point in any decision; no randomness;
every block fatal; `261` independent exact checks in about `0.6` s at
`16` MB peak; the packet verifier is executed only as a black box in a
`17`-mutation matrix).

## 0. Verdicts

AUDIT-STATUS quote for the `O2` entry:

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O2FL-1..6 (applied on this audit branch); `O2` stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.

| # | Packet item | Verdict | Repairs |
|---|---|---|---|
| 1 | The present-class half from `(DET)`: exact statement and proof | **PASS.** Theorem 2.1 is exact: `kappa(400) = 2689600000/1241 = 2167284.45...`, `kappa` is increasing (exact derivative numerator `3h^2(2h+41) > 0`), and `(DET)` gives the present-class inequality with `4.334... x 10^6 ln`, so `> 4.3 x 10^6 ln`. This sharpens the recorded `13 J/h^2` of `r2-sup3` consistently. | -- |
| 2 | `(MAR)` insufficient: the mean shortfall and the non-tail condition at `26/h^2`; `(MAR)` is the audited form; only insufficiency | **PASS with repairs.** `(MAR)` is verbatim the audited form (`J*(1/h)^2*26 >= L + ln(64^3)`). The mean computation is right (`E S >= (3L+54 ln 2)/52 < L`), but the shortfall was written with the inequality reversed and the `49/3` as a lower bound; the correct statement is `L - E S <= (49L-54 ln 2)/52 = 376.203...` at `L = 400` and `(L-ES)/ES <= 49/3` with limit `49/3` (`15.81` at `L = 400`). The non-tail condition is exact (noncentrality `lambda = 2L+36 ln 2`, `(36 ln 2)^2 < 2 lambda < 2+4 lambda`), with `V = 2KL` an added hypothesis and the exact 1-df tail about `0.33`, not `0.27`. The conclusion is insufficiency only, not a refutation of `O2` or of Lemma 5.2. | R-O2FL-1, R-O2FL-2, R-O2FL-5 |
| 3 | The fluctuation bound: `OPEN`, mis-scaled, not uniform, no counterexample | **PASS.** `O2`, `E13` and Lemma 5.2 are stated `OPEN`; no counterexample is claimed (Theorem 6.1(4)). The mis-scaling is correct: `Var(ell) <= chi2(q||p)` (Theorem 4.1), and at mass `1/h` the chi-square is `Theta(1/h^2)` (`1.83` to `53.18` per unit at the exact instance), so the true scale is `sqrt(J t)/h`, not `sqrt(J t)`. The non-uniformity is correct (Theorem 5.1: `R > 1` for `h >= 321000`, `R = 31.24` at `h = 10^7`). | R-O2FL-3 |
| 4 | Every exact computation: rerun the verifier; recompute with own code | **PASS.** The packet verifier reruns `OK: 63 checks passed` (`4663` with `--slow`). My verifier reproduces `kappa(400)`, the shortfall `376.203`, the instance `h^2 KL = 25.45144` at `h = 400` and `26.59176` at `h = 10^7`, `h^2 chi2 = 53.1836`, the limit `22736/855`, `Kguard = 26214800`, `Jmax`, `K(400) = 16356417`, `R^2 = 975.9`, the boundary constants `122.84` (`Kguard`) and `76.65` (`R2`), `lambda = 824.95`, and the `b`-threshold `6.113`. | -- |
| 5 | Imports at their audited scope, in repaired form; no withdrawn claim reintroduced | **PASS with observation.** `(MAR)`, the present-class inequality and `(DET)` are exactly the repaired `r2-sup3` forms; `R4`'s non-uniformity is respected; `R-O2SU-1` (the `(DET)` verdicts are conditional on the clustering event) is respected: the ledger lists the clustering event. `R-O2C-1..8` are cited as context only, no statement of the constant note is imported. No withdrawn claim is reused (not `(14/15)^2/30`, not the unconditional Theorem 7.1, not the `J_w <= 2m/h` count, not the fixed-truth `Q_s` Theorem 4.1, not `Q_s = O(1)`). The only stale statement is the base commit, an ancestor. | R-O2FL-6 |
| 6 | Failed approaches recorded, not used | **PASS.** Sec. 7 records four (sup-norm union bound, the printed chi-square arithmetic, separation from `(DET)`, `(MAR)` as a tail), and none is used in a proof. | -- |
| 7 | Scope: `O2` `OPEN`, `E13` `OPEN`, no leaf upgraded, milestone 2 not claimed, exactly `epsilon = 1/20`, no new axiom/sorry/admit | **PASS.** The note and verifier contain no `sorry`, `admit` or `axiom`; the branch touches only documentation; exactly `1/20` and `1/60` appear as the channel constants; no label is upgraded. | -- |
| 8 | The verifier: counts pinned, every block fatal, exact parsing, non-vacuous, at least ten further mutations | **PASS with observations.** The count is pinned (`PINNED = 63`, asserted at the end; `4663` with `--slow`), every `check` raises, decisions are exact `Fraction` comparisons, and the six built-in mutations are real. My black-box matrix of `17` further mutations (including the `PINNED` value, a deleted check, and statement-level constant and direction changes) is caught in every case by an `AssertionError`. The verifier pins the `Kguard`-based constant `122.8`, which is the value corrected by `R-O2FL-3`, and it has no pins on the note's text, so statement-level mutations of the note alone survive by construction. | -- |
| 9 | The gap-map update: accurate, labelled unaudited, no label upgraded | **PASS with repair.** The delivered Progress paragraph is labelled `UNAUDITED`, upgrades no label, and keeps `O2`/`E13` `OPEN`. Its `49/3` factor is corrected by `R-O2FL-1`; its `26.59 at h = 10^7` is correct to two decimals (`26.59176`); its "no fixed-constant linear condition" is correct because the required constant grows with `L` (`76.65` at `L = 400`, `272.5` at `L = 500`, `12243` at `L = 800`). The `AUDIT-STATUS` quote is added. | R-O2FL-1 |

No item FAILs. The repairs are listed in §10 and are applied in
[x10-o2-fluct-506.md](x10-o2-fluct-506.md) and in the `O2` entry of
[m2-gap-map-506.md](m2-gap-map-506.md) with dated notes.

## 1. The present-class half from `(DET)` (item 1)

**Statement.** Lemma 5.2 needs
`J (41/60)^2/(1/30 + 41/(90h)) >= ln(8 L Bcap/eps)`; `(DET)` is
`J/h^2 >= 2 ln(8 L Bcap/eps)`.

**Proof checked.** `1/30 + 41/(90h) = (3h+41)/(90h)`, so
`kappa(h) = h^2(41/60)^2/(...) = (1681/40) h^3/(3h+41)`. Its derivative is
`(1681/40) * 3h^2(2h+41)/(3h+41)^2 > 0` for `h > 0`; the numerator identity
`3h^2(3h+41) - 3h^3 = 3h^2(2h+41)` is exact. At `h = 400`,
`(1681/40)*64000000/1241 = 1681*1600000/1241 = 2689600000/1241 =
2167284.45...`. Hence `(DET)` gives the present-class inequality with
`2 kappa(h) >= 2 kappa(400) = 4334568.9... > 4.3 x 10^6`.

The hypothesis `h >= 400` holds on the slice (`h >= 6L/5` and `L >= 400`
in `r2-sup3`). This is a proved implication, and it sharpens the
`13 J/h^2` recorded in `r2-sup3` §5.2 without contradicting it
(`kappa(400)/400^2 = 13.5455...`). No repair.

## 2. `(MAR)` insufficiency (item 2)

**The audited form.** `(MAR)` in the note is character for character (up to
spacing) `r2-sup3`'s: `J * (1/h)^2 * 26 >= L + ln(64^3)`; the
present-class inequality and `(DET)` also match exactly. The verifier
parses the three formula lines out of both files and compares them.

**The mean.** Granting `KL >= (3/2)/h^2`, `(MAR)` gives
`J/h^2 >= (L + 18 ln 2)/26` and hence
`E S >= (3/2)(L+18 ln 2)/26 = (3L+54 ln 2)/52`. At `L = 400` this is
`23.797`, and `23.797 < 400`; `(3L+54ln2)/52 < L` for every `L >= 1`.

**The repair (`R-O2FL-1`).** The note wrote `L - E S >= (49L-54ln2)/52 >=
376.2`. Since `E S` is only lower-bounded, `L - E S` is only
*upper*-bounded: `L - E S <= (49L - 54 ln 2)/52 = 376.2033...` at
`L = 400`. The same slip appears as `M - E S >= 376.2` in Theorem 4.2.
The ratio `(L-ES)/ES` is at most
`(49L-54ln2)/(3L+54ln2) = 49/3 - 936 ln 2/(3L+54ln2) < 49/3`
(`15.809` at `L = 400`), tending to `49/3`; the note's "by a factor
`>= 49/3`" is therefore the wrong direction (and `L/ES >= 16.809` is the
true lower-bound reading at `L = 400`). The conclusion -- the mean alone
does not reach the margin -- is unchanged.

**The non-tail condition.** At the `(MAR)` boundary,
`2 J KL = 52 J/h^2 = 2(L + 18 ln 2) = 2L + 36 ln 2 = 824.95...` exactly;
`(36 ln 2)^2 = 622.67 < 1649.9 = 2 lambda < 2 + 4 lambda`. A 1-df
noncentral chi-square with noncentrality `lambda` has mean `1 + lambda` and
standard deviation `sqrt(2 + 4 lambda) = 57.5`; the threshold `2M = 800`
lies below the mean, and the exact tail is
`P((Z+sqrt(lambda))^2 <= 800) = Phi(sqrt(800)-sqrt(lambda)) -
Phi(-sqrt(800)-sqrt(lambda)) = 0.3308`
(`0.27` is the cruder normal approximation with mean `lambda` and standard
deviation `sqrt(2 lambda) = 40.62`). The statement that `(MAR)` is a mean
condition and not a tail condition is correct. The `V = 52/h^2` is an
extra hypothesis: `KL = 26/h^2` does not imply `chi2 = 52/h^2` (the exact
instance has `chi2/KL = 2.089` at `h = 400`); `R-O2FL-2` states it.

**Insufficiency only.** The note explicitly keeps Lemma 5.2 open and
claims no counterexample; Theorem 6.1(4) says "the lemma may well be
true". This is an insufficiency result for the two displayed sufficient
inequalities, not a refutation.

## 3. The fluctuation bound (item 3)

* **`OPEN`.** The note's status block and ledger say Lemma 5.2 stays
  `OPEN`, and the gap map's `O2`/`E13` remain `OPEN`.
* **Mis-scaled.** Theorem 4.1 is correct: `E_q X = 1`,
  `E_q(1/X) = 1 + chi2(q||p)`, `(log x)^2 <= x + 1/x - 2`,
  `Var(ell) <= chi2`, and the stated Bernstein form. At mass difference
  `1/h` the chi-square is `Theta(1/h^2)` (exact instance `53.18/h^2`,
  lower bound `1.83/h^2` at one coordinate), so the fluctuation over `J`
  reads is `O(sqrt(Jt)/h)`. The sketch's `O(sqrt(Jt))` is larger by `h`.
* **Not uniform.** Theorem 5.1's ratio `R = sqrt(8th^2/(9J))` is exact;
  `R > 1` for `h >= 321000` (`R < 1` at `h = 320000`), and `R = 31.24` at
  `h = 10^7`, `J = 60LKguard`. The repair `R-O2FL-3` concerns the fixed-C
  boundary only: since `h < K = 16356417` at `L = 400`, the boundary is
  `C = 76.65`, not `122.8` (the value at `h = Kguard`, which is not in
  `R2`); the requirement grows with `L`. `(MAR)`'s `C = 26` fails either
  way. The packet verifier pins the `Kguard` value, so its pin records the
  superseded statement.
* **No counterexample.** Theorem 6.1(4) and the ledger say so; the note
  gives an obstruction to a *proof route*, not a counterexample to the
  lemma.

## 4. Exact computations (item 4)

Rerun: `python3 docs/research/verify_506_x10_o2_fluct.py` gives
`OK: 63 checks passed`; `--slow` gives `OK: 4663 checks passed`.

Recomputed independently with my own log oracle and exact integer
arithmetic:

| Quantity | Note | Audit |
|---|---|---|
| `kappa(400)` | `2689600000/1241 = 2167284.4` | same, exact |
| `2 kappa(400)` | `> 4.3 x 10^6` | `4334568.9...` |
| shortfall at `L = 400` | `>= 376.2` | `<= 376.2033` (repaired) |
| shortfall/mean at `L = 400` | `>= 49/3` | `15.809`, limit `49/3` (repaired) |
| `h^2 KL`, instance, `h = 400` | `25.45` | `25.45144` |
| `h^2 chi2`, instance, `h = 400` | `53.18` | `53.18363` |
| `h^2 KL`, instance, `h = 10^7` | limit `26.59` | `26.59176` |
| limit of `h^2 KL` | `22736/855` | `22736/855 = 26.59181` |
| printed chi-square | `1568/855 = 1.83` | same, `< 3` |
| `Kguard(400)` | `26214800` | same |
| `60 L Kguard` | `629155200000` | same |
| `K(400)` | (used `Kguard`) | `16356417` |
| `R^2` at `h = 10^7` | `975.9` | `975.90` |
| boundary `C` | `122.8` | `122.84` at `Kguard`, `76.65` at `R2` |
| `lambda` | `824.95` | `824.9533` |
| `b` threshold for `t = 72` | `38.9` (from the bound) | true `6.113`, bound `38.97` |

`K(400) = 16356417` agrees with the value `K(400) = 16356417` recorded in
[x10-o2-qs-506-review.md](x10-o2-qs-506-review.md). The `26.59 at
h = 10^7` of the gap map is the limit rounded; the exact value at
`h = 10^7` is `26.59176`.

## 5. Imports (item 5)

* `r2-sup3` §5.2 in its repaired form: `(DET)`, `(MAR)`, the `41/60`
  present-class gap, `M = L`, `64^3` models, the sketch's `KL >= (3/2)/h^2`
  and the missing fluctuation are all quoted at their repaired scope
  (`R4`, `R13`, `R14` in force). The `(DET)`/`(MAR)` non-uniformity `R4` is
  not contradicted: the note calls them sufficient inequalities that fail
  on parts of the class.
* `R-O2SU-1`: `(DET)`'s probability bounds are conditional on the
  clustering event of `r2-sup3` Lemma 4.1. The note's ledger lists that
  event; no unconditional form is used.
* `R-O2SU-3`: no rounded `(MAR)` value is quoted.
* `R-O2C-1..8`: no statement of [x10-o2-constant-506.md](x10-o2-constant-506.md)
  is imported; the note cites it as context only. In particular it does
  not quote `phi*`, `mu0`, the window, or the family-optimality claim.
* No withdrawn claim is reintroduced: not the `(14/15)^2/30` constant, not
  the pre-repair `J_w <= 2m/h`, not the unconditional Theorem 7.1, not the
  fixed-truth Theorem 4.1 of `x10-o2-qs-506.md` (`R-O2Q-6`), not
  `Q_s = O(1)` or `Q_s >= h/4^s` (`R-O2M-1`, `R-O2Q-8`).

## 6. Failed approaches (item 6)

Sec. 7 lists: the sup-norm union bound over the simplex (not dominated), the
sketch's printed chi-square arithmetic (arithmetically wrong), deriving the
separation from `(DET)` (`(DET)` says nothing about model selection), and
`(MAR)` as a tail condition (no large-deviation room). Each is recorded in
the note as a failure and none is used in a proof. My audit reproduces the
reasons: `72 c > D` at `b = 38.9` (so the linear term alone already exceeds
the margin), `1568/855 < 3`, and `(DET)` gives `J/h^2 >= 43.3` at
`L = 400, Bcap = 800, eps = 10^-3` against a margin of order `L`.

## 7. Scope (item 7)

The note states exactly `epsilon = 1/20`, keeps `O2`, `E13`, `X8'`,
`(P-complete)`, `(P-sound)` and `(SUP')` open, upgrades no leaf and claims
no milestone completion. It contains no `sorry`, `admit` or `axiom` (word
search, exact). The branch touches documentation only: no Lean file, no
manuscript, no new axiom.

## 8. The verifier (item 8)

As delivered: `PINNED = 63` is asserted at the end; every `check` raises
`AssertionError`; all comparisons are on exact `Fraction`s (no substring
test, no floating point in any decision); the checks are non-vacuous
(exact equalities with fixed rationals and strict inequalities with
margins); six mutations are required to fail. Observations: the count pin
is the only protection against a deleted check, and there are no pins on
the note's text.

My matrix adds `17` mutations, each applied to exactly one unique location
of the packet verifier and run: `kappa` pin, monotone step, `kappa` factor,
mean-below-margin, shortfall fraction, `chi2` pin, `KL` lower pin, printed
term, corrected `chi2`, `Kguard` pin, `R^2` pin, `R` threshold,
`(MAR)` constant, one-sd comparison, sketch noncentrality, `PINNED = 64`,
and a removed check. All `17` are caught by an `AssertionError`.

## 9. The gap-map update (item 9)

The delivered paragraph is labelled `UNAUDITED`, upgrades no label and
keeps `O2`/`E13` `OPEN`. It is accurate except for the `49/3` factor
(corrected by `R-O2FL-1`: at most `49/3`, asymptotically `49/3`) and the
`26.59 at h = 10^7`, which is the limit rounded (`26.59176` at `h = 10^7`).
Its "no fixed-constant linear condition controls the fluctuation" is
correct: the boundary constant is `76.65` at `L = 400` and grows with `L`,
so no fixed `C` works uniformly (the paragraph's own `122.8` is the
`Kguard` value, corrected by `R-O2FL-3`). The `AUDIT-STATUS` quote of §0 is
added; the Progress paragraph stays `UNAUDITED`.

## 10. Repairs (R-O2FL-1..6)

| Repair | Location | Content |
|---|---|---|
| R-O2FL-1 | Theorem 3.1, §0 row 2, and the `O2` gap-map Progress | The shortfall is only upper-bounded: `L - E S <= (49L-54ln2)/52 = 376.203...` at `L = 400` (not `>=`); the ratio `(L-ES)/ES` is at most `49/3`, with limit `49/3` (`15.81` at `L = 400`), not at least `49/3`. |
| R-O2FL-2 | Theorem 4.2 | Same shortfall direction (`M - E S <= 376.203...`); `V = chi2 = 2KL` is stated as an added hypothesis, not a consequence of `KL`; `t >= 72` is qualified to `J = Theta(Jmax)`; the true `b` threshold for `t = 72` is `6.113` (`38.97` for the displayed upper bound); a two-sided form gives exponent `< 1`. |
| R-O2FL-3 | Theorem 5.1, last paragraph, and the ledger's Assumptions row | `h < K = 16356417` at `L = 400`, so the fixed-`C` boundary is `76.65`, not `122.8` (the `h = Kguard` value, not attained). The requirement grows with `L`, so no fixed `C` works. Ledger: `h in R2` (`h < K <= Kguard`), not `h <= Kguard`. |
| R-O2FL-4 | Sec. 1, selection reduction | The condition that `G` be within `M` of the maximum over all models is added: a larger model beating `G` by more than `M` would make `G` ineligible. The sketch's `O(1)` gain for a spurious window is not proved. |
| R-O2FL-5 | Theorem 5.2 and the `(MAR)`-as-tail bullet | The 1-df noncentral chi-square standard deviation is `sqrt(2+4lambda) = 57.5`, not `sqrt(2 lambda) = 40.6`; the exact tail at `2M` is about `0.33`, not `0.27`. |
| R-O2FL-6 | Ledger, Branch and commit | `62e0d12a` is an ancestor of the merged tip `1954559a` (packet tip `d96a2ef4`); the audit branch is `research/506-s50-o2fluctaudit-20261222`. |

## 11. The note's Result and ledger, row by row

* **Question.** The exact status of the Lemma 5.2 fluctuation bound: correct,
  and answered only in part (present class proved, separation insufficient,
  fluctuation open).
* **Result.** Correct after `R-O2FL-1`, `R-O2FL-3`, `R-O2FL-5`: the
  present-class factor `> 4.3 x 10^6` is exact; `(MAR)` does not cover the
  margin under `KL >= (3/2)/h^2`; at `26/h^2` the mean is `36 ln 2` above the
  margin and below one standard deviation; the fluctuation is open,
  mis-scaled, and not uniform; Lemma 5.2 stays `OPEN` with no
  counterexample.
* **Epistemic class.** Correct: Theorems 2.1, 3.1, 4.1, 5.1, 5.2, 6.1 are
  proved (with the conditional hypotheses above), Remark 3.2 is computed
  exact evidence, and the status of Lemma 5.2 is open. No general lower
  bound for `O(nL)` algorithms is claimed.
* **Assumptions.** Correct after `R-O2FL-3` (`h in R2`) and `R-O2FL-2`
  (`V = 2KL`); the clustering event and the granted `KL` are explicit.
* **Evidence.** The proofs and the packet verifier; my verifier reproduces
  the exact arithmetic.
* **Failed approaches.** Recorded in Sec. 7, none used.
* **Recommended next packet.** (a) a rigorous second-order `KL` lower bound
  near `26/h^2`; (b) the sharp local expansion of the concave maximum; (c) a
  tail re-calibration of `(MAR)`. All three are `O2` obligations of
  milestone 2, not new problems.
* **Branch and commit.** Corrected by `R-O2FL-6`.

## 12. What stays open

Lemma 5.2 itself, the separation half (no proof, no counterexample), the
fluctuation term, the exact constant `26/h^2` (evidence only), `V = 2KL`,
`(SUP')`, `(P-complete)`/`(P-sound)` on `R2_open`, `X8'`, `O2`, `E13`, and
milestone 2. Nothing here upgrades a label.

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O2FL-1..6 (applied on this audit branch); `O2` stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.
