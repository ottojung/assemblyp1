# Independent audit of `x10-o7-agg2-506.md` (#506, milestone 2, leaf O7, E27): PASS with repairs R-O7AG-1--R-O7AG-4

Status: **independent audit review; PASS with repairs; O7 stays OPEN and E27
keeps its label; no milestone completion.** Session 50, 2026-12-21, branch
`research/506-s50-o7agg2audit-20261221`, based on
`origin/research/506-s50-o7agg2-20261221` at `e80cd7c3` (the packet commit is
the signed `0d65af3b`) with `origin/optimal-noisy` merged in (already
contained at that tip, `0e052c9a`). I wrote none of the audited material and
reused none of its code: my independent exact verifier is
[verify_506_x10_o7_agg2_audit.py](verify_506_x10_o7_agg2_audit.py)
(standard library only, integers and `fractions.Fraction` only, no
randomness, no floating point in any decision, no code shared with any other
506 verifier). Exactly `epsilon = 1/20`; no Lean.

Scope lock and benchmark:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) and issue
#506, milestone 2 - exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`, branching allowed; `n` iid uniform-start oriented reads
of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`. No other noise rate is considered.
This audit proves no general lower bound, closes no leaf and does not claim
milestone 2.

Labels: **PASS**, **PASS with repair**, **FAIL**; the repairs are
R-O7AG-1--R-O7AG-4, applied inline to the audited note with dated markers.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | The exact statement decided: for which `r` the FO-R aggregate is blind or separating, with exact distance, and the range of `r` | **PASS with repairs** R-O7AG-1, R-O7AG-2 |
| 2 | Every theorem and lemma: statement and proof line by line, nothing overclaimed | **PASS with repairs** R-O7AG-1, R-O7AG-4 |
| 3 | Every exact computation: the verifier rerun and a meaningful part recomputed independently | **PASS** |
| 4 | Imports at their audited scopes in repaired form (R-O7BL-1--3, R-O7SA-1--4, R-O7PR-1--10); no removed claim reintroduced | **PASS** |
| 5 | The failed approaches recorded, not used | **PASS** |
| 6 | The recommended next packet follows from the proved/refuted facts; `5 <= L <= 31` not conflated | **PASS** |
| 7 | Scope: O7 OPEN, E27 label, milestone 2 not claimed, exactly `epsilon = 1/20`, no axiom/sorry/admit | **PASS** |
| 8 | The verifier: counts pinned, every block failure fatal, exact parsing, non-vacuous, further mutations | **PASS** |
| 9 | The gap-map update: accurate, labelled unaudited, no label upgraded | **PASS with repairs** R-O7AG-1--R-O7AG-3 |

AUDIT-STATUS: <<Independent audit `o7agg2audit-20261221` (2026-12-21), [x10-o7-agg2-506-review.md](x10-o7-agg2-506-review.md) §0. Verdicts (audit verifier [verify_506_x10_o7_agg2_audit.py](verify_506_x10_o7_agg2_audit.py), `OK (122013 exact checks)` by default and `OK (122021 exact checks)` with `--long`, no shared code): overall **PASS with repairs** (R-O7AG-1--R-O7AG-4; O7 remains **OPEN**, E27 keeps its label, no leaf upgraded, milestone 2 not claimed complete, exactly `epsilon = 1/20`, no `axiom`/`sorry`/`admit`): item 1 **PASS with repairs** (only `r = L` is decided at the pair, exactly and quantitatively by the imported Theorem Prof-1; `r = 1` is reduced to the exact criterion but not decided at the nonconstructive pair; `2 <= r <= L-1` stays open; R-O7AG-1: the `r = 1` criterion is exact only for equal lengths, in general it is on the normalised composition multisets; R-O7AG-2: the open range at the pair is `1 <= r <= L-1` per R-O7SA-2, not only `2 <= r <= L-1`); item 2 **PASS with repairs** (Theorem AGG-1, Corollaries AGG-1a/AGG-1b and Theorem AGG-3 correct; Theorem AGG-2 correct after R-O7AG-1; R-O7AG-4: the Section 4(c) distance display has a spurious factor `1/h`); item 3 **PASS** (packet verifier reruns `OK (182913 exact checks)` and `OK (182921)` with `--long`; the independent verifier reproduces the composition criterion, all six `L = 8` total variations, the ranks `35/216/250/256`, the `F_r` injectivity range and the 10 blind groups); item 4 **PASS** (imports at audited scopes: FO-R, Lemma Joint, Span-R, Lemma Simple, Spec-1 as R-O7SA-1, Spec-2/Prof-1 as R-O7PR-1 with its `D(S) != D(g)` hypothesis, Spec-4; no withdrawn claim reintroduced - the `r = 1` blindness claim stays withdrawn); item 5 **PASS** (atom injectivity, order-`R` profile equality forcing `M_1` blindness, the original order-1 hypothesis, and direct evaluation of the nonconstructive pair are all recorded and used in no proof); item 6 **PASS** (mixture injectivity on window laws for `r >= 2` or an exact kernel pair follows from Section 4; the `5 <= L <= 31` range is kept separate); item 7 **PASS** (scope, exactly `epsilon = 1/20`, no axiom/sorry/admit); item 8 **PASS** (per-block counts, fatal failures, exact pins, substantive overall; 16 further mutations tried, 10 killed and 6 survivors that are all coverage weakenings, recorded in the review); item 9 **PASS with repairs** (the O7 paragraph is accurate after R-O7AG-1--R-O7AG-3, labelled unaudited, and upgrades no label; this AUDIT-STATUS is added).>>

## 1. What was audited, and how

The target is [x10-o7-agg2-506.md](x10-o7-agg2-506.md), its verifier
[verify_506_x10_o7_agg2.py](verify_506_x10_o7_agg2.py) and the O7 paragraph of
[m2-gap-map-506.md](m2-gap-map-506.md). The signed commits are `0d65af3b`
(the packet) and `e80cd7c3` (merge of `origin/optimal-noisy`).

Read first on `origin/optimal-noisy`, at their stated scopes: the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); the O7 and
E27 entries of [m2-gap-map-506.md](m2-gap-map-506.md) with all their
AUDIT-STATUS paragraphs; rank 1 of [m2-route-review3-506.md](m2-route-review3-506.md)
§3 with [m2-route-review3-506-audit.md](m2-route-review3-506-audit.md)
(R-M2R3-1--13, in particular R-M2R3-7 which removed the already served
fixed-order statement); [x10-o7-blind-506.md](x10-o7-blind-506.md) with
[x10-o7-blind-506-review.md](x10-o7-blind-506-review.md) (R-O7BL-1--3);
[x10-o7-spec-506.md](x10-o7-spec-506.md) with
[x10-o7-spec-506-review.md](x10-o7-spec-506-review.md) (R-O7SA-1--4);
[x10-o7-prof-506.md](x10-o7-prof-506.md) with
[x10-o7-prof-506-review.md](x10-o7-prof-506-review.md) (R-O7PR-1--10); and
through the O7 entry the earlier O7 notes with their reviews (m0, qpair,
quant, tq, mw, be, dense, m1, btag, sep, and the lemmaw chain). Nothing in
them contradicts the target's claims, and the target imports only the
results listed in its Section 1.2.

The directly imported results were checked at their scopes: Theorem FO-R,
Lemma Joint and Theorem Span-R in [x10-o7-blind-506.md](x10-o7-blind-506.md)
§2/§3 (audited PASS with R-O7BL-1--3); Lemma Simple in
[lemmaw-select-506.md](lemmaw-select-506.md) §2; Theorem Spec-1 as repaired
by R-O7SA-1; Theorem Spec-2/Theorem Prof-1 as repaired by R-O7PR-1
(including its hypothesis `D(S) != D(g)`); Proposition Spec-4.

My own verifier is independent: I wrote its blocks from the definitions, with
different data structures and algorithms (integer weights over a common
denominator instead of the packet's `Fraction`-valued read laws; a
fraction-free Bareiss elimination for the ranks; a full-DNA fibre scan at
`h = 9` as a cross-check of the binary shortcut; a normalised-window-law
comparison for the blind groups).

## 2. Item 1 - the exact statement decided

**What is decided at the FO-R pair.** Only `r = L`: `M_L(Y) = Y`, so
`law_x(M_L) = q_x`, and `q_S != q_g` at the pair; the quantitative form is
imported from Theorem Prof-1(iii)-(iv) with `D(S) != D(g)` supplied by the
singleton fibre. `r = 1` is **reduced**, not decided: Theorem AGG-2 turns
`M_1` blindness into the composition-multiset condition `phi_S = phi_g`, and
the FO-R hypothesis matches only shapes of size `<= R <= L-1`, so it does not
determine `phi`. For `2 <= r <= L-1` nothing is decided.

**The range of `r` (R-O7AG-2).** R-O7SA-2, in force, says the open range at the
FO-R pair is `1 <= r <= L-1` (the `r = 1` blindness claim was withdrawn by
R-O7SA-1). The target itself says in Section 3 that `r = 1` "stays open" at
the nonconstructive pair, and its ledger's Question uses `1 <= r <= L-1`; but
the Status, the "What remains" paragraph and the ledger's Result/Epistemic
class wrote `2 <= r <= L-1`, which silently drops `r = 1`. I restored
`1 <= r <= L-1` (with `r = 1` open only through `phi`) and noted in Section 5
that what is newly decided at `r = 1` is the criterion, not the pair's answer.

**Hypotheses.** Theorem AGG-1/AGG-2 need `h >= L` (and `h = m` after
R-O7AG-1); Theorem AGG-3 needs the FO-R pair (`L >= 32`, prime
`h in (2^{L-2},2^{L-1})`), a `B >= h` and `0 < delta <= 1/8`. The finite
Corollary AGG-2b instances are at `L = 8`, `h = 9, 10`; they are in-class,
profile-equal pairs at the parameter choice `(L, R) = (8, 1)`, but they are
**not** Theorem FO-R pairs, since FO-R has `L >= 32` and `h = Theta(2^L)`
(R-O7AG-3; the note's parenthetical "the defining property of a Theorem FO-R
pair" was too strong, though its use of "FO-R parameters" for `(L, R)` is
legitimate).

Verdict **PASS with repairs** R-O7AG-1, R-O7AG-2, R-O7AG-3.

## 3. Item 2 - every theorem and lemma

**Theorem AGG-1 (window mixture).** `q_x = (1/h) sum_i K^{tensor L}(. | u_i)`
and `law_x(M_r)` is its pushforward under the linear map `y -> M_r(y)`;
pushforward commutes with mixtures. Correct; my block `[B]` checks the two
computations (group-then-map vs map-then-group) exactly for every rotation
class at `L = 3`, `h = 3..5` and `L = 4`, `h = 4, 5`, every `r`, with integer
weights.

**Corollary AGG-1a.** `law_x(M_r)` depends on `x` only through the cyclic
`L`-window multiset. Correct (the mixture is over the windows).

**Corollary AGG-1b (mean).** For each read position
`P_x(Y_t..Y_{t+r-1} = v) = (1/h) sum_s K^{tensor r}(v | x_s..x_{s+r-1})`, so
`E_x[M_r] = ((L-r+1)/h) K^{tensor r} c_r(x)`; equal laws give equal means,
`h` is common, and `K^{tensor r}` is invertible. Correct; checked exactly in
block `[B]`, and at `r = L` it gives `D(S) = D(g)`, which the singleton fibre
forbids.

**Theorem AGG-2 (`r = 1` criterion).** The characteristic-function proof is
correct up to the last step: averaging gives
`chi_{M_1}(K^{-1} xi) = (1/h) sum_c phi_x(c) xi^c`, and linear independence
of the monomials determines `phi_x/h`, not `phi_x`. For `h = m` this is
`phi_x = phi_y`, so the theorem is correct as a same-length criterion (which
is the only way the note uses it, including Corollary AGG-2a at the FO-R
pair). As stated for arbitrary `h, m` it is false: at `L = 2`,
`x = ACAC` (`h = 4`) and `y = AC` (`m = 2`) have `phi_x = 2 phi_y` and the
same `M_1` law (`q_x = q_y` is the uniform mixture of the same two windows),
while the multisets differ. R-O7AG-1 narrows the theorem to `h = m`, states
the normalised general form, and records the witness; my block `[C]`
recomputes the witness and brute-forces the equivalence over all pairs at
`L = 2`, `h = 2, 3, 4` and `L = 3`, `h = 3`.

**Theorem AGG-3 (`r = L`).** Imported, with the repaired Theorem Prof-1.
Checked the import: `b_L` is the `l1 -> l1` norm `(31/28)^L` of
`(K^{-1})^{tensor L}` (absolute column sums `59/56 + 3/56`), `TV(p_S,p_g) >= 1/h`
from integrality, `TV(q_S,q_g) >= TV(p_S,p_g)/b_L`, `H^2 >= TV^2`, the exact
product Hellinger formula, and `TV_n >= H_n^2/2 >= 1 - (1-1/(2h^2b_L^2))^n`.
The final chain `n/(2h^2b_L^2) >= C c_B t 2^{2L-4}/(2L b_L^2) >= C 10^9`
(at `t = log2(1/delta) >= 3`) holds at `L = 32` exactly
(`1335227814... >= 10^9`) and increases with `L`.

**Section 4(c) distance (R-O7AG-4).** With `z = (D_S - D_g)/h` the identity
`law_S(M_r) - law_g(M_r) = sum_w z_w F_r(w)` gives
`TV = (1/2) sum_v |sum_w z_w F_r(w)(v)|`; the displayed `1/(2h)` is the formula
for `z = D_S - D_g`. I repaired the display; my block `[C]` checks both forms
at the `L = 4` order-2 pair (the plain form equals the pinned TV
`43904/151875`).

No other statement is overclaimed: the finite claims are labelled verified
finite, the exploratory `h = 7` run is called exploratory, and the pair's
nonconstructiveness is stated, not bypassed.

Verdict **PASS with repairs** R-O7AG-1, R-O7AG-4.

## 4. Item 3 - every exact computation

The packet verifier reruns: `OK (182913 exact checks)` by default (about
3 min) and `OK (182921 exact checks)` with `--long` - both counts match the
note.

My independent verifier reproduces, with its own code: the channel inverse
and determinant; the window decomposition and the mean identity; the
substitution identity; the `GAAC`/`GACA` value `98/225`; the `L = 4` order-2
pair values `43904/151875` (`M_2`) and `85064/151875` (read law); the six
`L = 8` aggregate total variations (`0`,
`2356585273/73811250000`, `67379500699/123018750000`,
`323801634527/369056250000`, `245219034557/1640250000000`,
`3723727952539/5248800000000`); `C_506(8)` membership of the two pairs
(binary fibre enumeration, cross-checked at `h = 9` against a full DNA
enumeration); the ranks `35, 216, 250, 256` at `L = 4`; `F_r` injectivity at
`L = 2..5` for every `r` (and `L = 6`, `r = 2` with `--long`); the
composition-class counts `10, 20, 35, 56`; and the 10 blind `M_2` groups at
`L = 4`, `h <= 6` with equal window laws. Every value agrees.

Verdict **PASS**.

## 5. Item 4 - imports

Every imported statement is used at its audited scope and in its repaired
form: Theorem FO-R (with its `L >= 32` and counting hypothesis; only its
abstract pair property is used), Lemma Joint, Theorem Span-R (listed, not
used in a proof), Lemma Simple, Theorem Spec-1 as repaired by R-O7SA-1 (the
target proves an equivalence at equal length, so it does not restore the
withdrawn order-1 hypothesis), Theorem Spec-2/Prof-1 as repaired by
R-O7PR-1 (the target explicitly invokes the `D(S) != D(g)` hypothesis), and
Proposition Spec-4 at its `L = 4` instance. R-O7BL-1--3, R-O7SA-1--4 and
R-O7PR-1--10 are respected. The only repaired-form slip is the range wording
of R-O7SA-2 (item 1, R-O7AG-2), which narrows the open range in prose; the
withdrawn `r = 1` blindness claim is not reintroduced (the note says the pair
stays open).

Verdict **PASS**.

## 6. Item 5 - the failed approaches

The note records four failures, all of them real and none used in a proof:
(i) atom injectivity (`F_r` distinct) does not decide the mixture - the `L = 4`,
`r = 2` atom matrix has rank `216 < 256` (verified, block `[F]`); (ii)
order-`R` profile equality does not force `M_1` blindness - the `h = 10` pair
at `L = 8` is in class, profile-equal and `M_1`-separating (verified); (iii)
the original order-1 hypothesis for `M_1` is false - `GAAC`/`GACA` at `L = 2`
(R-O7SA-1, imported and recomputed); (iv) the FO-R pair cannot be evaluated
directly - it is nonconstructive with `h = Theta(2^L)`.

Verdict **PASS**.

## 7. Item 6 - the recommended next packet

The recommendation - prove or refute injectivity of the mixture map on window
laws for `r >= 2`, or exhibit an exact window-law pair in the kernel at some
`L` - is the exact complement of the Section 4 obstruction: blindness at the
pair is `sum_w z_w F_r(w) = 0` with `z` a difference of cyclic window laws,
so injectivity on that class would give separation at every FO-R pair, and a
kernel pair would refute it. Both outcomes are informative and neither is
claimed. The note keeps the `5 <= L <= 31` injectivity range of the
order-`<= 4` profile map separate, which is correct (a different question at a
different object).

Verdict **PASS**.

## 8. Item 7 - scope

O7 stays **OPEN** and E27 keeps its label throughout; milestone 2 is not
claimed; the noise model is exactly `epsilon = 1/20`; there is no Lean, and
no `axiom`, `sorry` or `admit` is introduced or assumed. No general word-RAM
lower bound or impossibility for O7 is claimed. The recommendation and the
finite statements do not conflate a method-class obstruction with a lower
bound.

Verdict **PASS**.

## 9. Item 8 - the verifier

- **Rerun:** both counts reproduce (`182913`, `182921` with `--long`).
- **Counts pinned, failures fatal:** every block prints its count, and
  `main` returns 1 on any failure; no block is skipped silently.
- **Exact parsing:** the pins are exact rationals and exact tuples (e.g.
  `43904/151875`, `245219034557/1640250000000`, the rank tuple, the
  composition-class counts), not substrings or relaxed inequalities.
- **Non-vacuity:** `[B]` exhausts every rotation class in its range, `[C]`
  recomputes real distances and the `Z = 0` polynomial separation, `[D]`
  exhausts the (binary) fibre and the full DNA fibre at `h = 9` is consistent
  with that shortcut, `[E]` builds the full atom tables, `[F]` does exact
  elimination and the blind-group census. The only weak spots are in `[G]`:
  the `cnt7 != 9 or sp7 != sp8` check is a disjunction whose second branch is
  already true, and the "mutation of the TV pin" check is implied by the
  baseline pin. They do not make any block vacuous.
- **Further mutations (16, including statement-level ones):** 10 killed -
  `[A]` determinant pin, `[B]` mean factor `L-r+1 -> L-r`, `[B]` mixture
  weight `1/h -> 1/(h+1)`, `[C]` `GAAC`/`GACA` pin, `[C]` `h = 10` `M_1` pin,
  `[D]` `h = 9` `M_2` pin, `[E]` composition-count pin, `[F]` rank pin,
  `[F]` blind-group count, `[G]` the one-letter mutation; 6 survived, all
  coverage weakenings, not wrong pins: dropping the `h = 3` half of the
  `Z = 0` separation loop, `== 0 -> >= 0` for the `h = 9` `M_1` check,
  `cnt == h -> cnt >= h` in the fibre test, dropping `is_primitive` there,
  shortening the `[E]` length list, and shrinking `[B]`'s `hmax`. Recorded,
  not a defect of the shipped pins.

Verdict **PASS**.

## 10. Item 9 - the gap-map update

The O7 paragraph was compared with the note: the window decomposition, the mean condition, the pair-dependence at the FO-R parameters, the `L = 4` ranks and blind groups, the imported `r = L` separation and the open middle range are accurate. Two phrases needed repair: the `r = 1` criterion was stated without the equal-length condition (R-O7AG-1) and the open range was written `2 <= r <= L-1` (R-O7AG-2; the correct range is `1 <= r <= L-1`). The `L = 8` examples are correctly described as "at the FO-R parameters", not as FO-R pairs (R-O7AG-3 applies to the note only). It is labelled unaudited and upgrades no label. I added the AUDIT-STATUS quote above.

Verdict **PASS with repairs** R-O7AG-1--R-O7AG-3.

## 11. Repairs

| Repair | Location | Content |
|---|---|---|
| R-O7AG-1 | note §0 Theorem AGG-2 and its proof, §3, ledger; O7 gap-map paragraph | Theorem AGG-2 is exact for `h = m`; for arbitrary `h, m` the criterion is `phi_x/h = phi_y/m`. The proof determines only `phi_x/h`. Witness: at `L = 2`, `ACAC` (`h = 4`) and `AC` (`m = 2`) have `phi_x = 2 phi_y` and equal `M_1` laws. |
| R-O7AG-2 | note Status, §0 "What remains", §4(c), §5, ledger Result/Epistemic class; O7 gap-map paragraph | The open range at the FO-R pair is `1 <= r <= L-1` (R-O7SA-2 in force): `r = 1` is open at the pair through `phi`, `2 <= r <= L-1` through the kernel obstruction. What is newly decided at `r = 1` is the criterion, not the pair. |
| R-O7AG-3 | note §0 Corollary AGG-2b | The `L = 8`, `h = 9, 10` instances are not Theorem FO-R pairs (FO-R: `L >= 32`, `h = Theta(2^L)`); "FO-R parameters" names only the parameter choice `(L, R = floor(L/8))`. |
| R-O7AG-4 | note §4(c) | With `z = (D_S - D_g)/h`, `TV = (1/2) sum_v |sum_w z_w F_r(w)(v)|`; the displayed `1/(2h)` is the formula for `z = D_S - D_g`. |

All four are applied inline in [x10-o7-agg2-506.md](x10-o7-agg2-506.md) with
dated markers.

## 12. Verifier

`python3 docs/research/verify_506_x10_o7_agg2_audit.py` prints
`OK (122013 exact checks)` in about 188 s at 105 MB peak RSS; `--long` adds
the `L = 8` pair pins at `r = 3, 4` and the `L = 6`, `r = 2` injectivity run and
prints `OK (122021 exact checks)` in about 241 s at 349 MB peak. Standard
library only, integers and `Fraction`s only, no randomness, no floating point
in any decision, no code shared with any other 506 verifier.

## 13. Ledger

**Question.** At exactly `epsilon = 1/20`, for O7 (E27): is
[x10-o7-agg2-506.md](x10-o7-agg2-506.md) correct and in scope as a research
note on the aggregated `r`-mer spectrum at the FO-R pair - the window
decomposition, the `r = 1` criterion, the pair-dependence at the FO-R
parameters, the finite middle-range data, the imports, the failed approaches,
the recommendation, the verifier and the O7 entry?

**Result.** Yes, with four repairs. The window decomposition and its mean
condition, the `r = 1` criterion at equal length (with the normalised general
form), the `L = 8` instances, the ranks and the blind-group census, the
imported `r = L` separation and the scope all check out. Repaired: the
`r = 1` criterion at unequal lengths (R-O7AG-1), the open range at the pair
(R-O7AG-2), the description of the `L = 8` instances (R-O7AG-3) and the
Section 4(c) distance factor (R-O7AG-4). No proof of a stated theorem is
invalidated: AGG-1, AGG-1a, AGG-1b and AGG-2 at equal length stand, and the
middle range stays **OPEN** with the exact kernel obstruction. O7 stays
**OPEN**; E27 keeps its label; no leaf is upgraded; milestone 2 is not
complete.

**Epistemic class.** Audit (proof reading plus independent exact finite
computation). No new theorem; the repairs are statement and scope
corrections.

**Assumptions.** The scope lock; exactly `epsilon = 1/20`; `C_506`;
Definition P/V; the imported audited results at their stated scopes.

**Evidence.** This review; [x10-o7-agg2-506.md](x10-o7-agg2-506.md);
[verify_506_x10_o7_agg2_audit.py](verify_506_x10_o7_agg2_audit.py)
(`OK (122013)`; `OK (122021)` with `--long`);
[verify_506_x10_o7_agg2.py](verify_506_x10_o7_agg2.py)
(`OK (182913)`; `OK (182921)` with `--long`); the notes and reviews of §1.

**Failed approaches.** (i) Hoping that atom injectivity decides the mixture:
the atom matrix at `L = 4`, `r = 2` has rank `216 < 256` (the packet's own
finding, verified). (ii) Hoping that order-`R` profile equality forces `M_1`
blindness: the `h = 10` pair is a counterexample. (iii) The original order-1
hypothesis for `M_1`: `GAAC`/`GACA` refute it (R-O7SA-1). (iv) Evaluating the
FO-R pair directly: it is nonconstructive. (v) Comparing raw composition
multisets at unequal lengths: the `ACAC`/`AC` witness shows only the
normalised comparison is invariant (found in this audit).

**Recommended next packet.** Decide mixture injectivity on window laws for
`r >= 2` (or exhibit a kernel pair at some `L`), as the note recommends; the
`5 <= L <= 31` order-`<=4` injectivity range stays a separate question.

**Branch and commit.** `research/506-s50-o7agg2audit-20261221`, based on
`origin/research/506-s50-o7agg2-20261221` at `e80cd7c3` with
`origin/optimal-noisy` merged in; this review, the independent verifier, the
repairs and the O7 AUDIT-STATUS are committed there (signed) and the branch is
pushed to origin. Not merged into `optimal-noisy` or `main`.

Overall for merge into `optimal-noisy`: **PASS with repairs R-O7AG-1--R-O7AG-4** (applied on this audit branch); the window decomposition, the equal-length `r = 1` criterion, the finite instances and the scope are correct, and O7 stays **OPEN** with E27 keeping its label.
