# Independent audit of the O2 threshold note (`x10-o2-threshold-506.md`) (#506 milestone 2, `O2`/`E13`, exactly `epsilon = 1/20`)

Status: **independent audit**, session 50, 2026-12-21, branch
`research/506-s50-o2thresholdaudit-20261221`, based on
`origin/research/506-s50-o2threshold-20261221` at `a33cf86b` with
`origin/optimal-noisy` (`aa8cfc02`) merged in (already an ancestor). The
auditor wrote neither the audited note nor its verifier. The audited objects
are [x10-o2-threshold-506.md](x10-o2-threshold-506.md) and
[verify_506_x10_o2_threshold.py](verify_506_x10_o2_threshold.py). Exactly
`epsilon = 1/20` symmetric substitution throughout; no other noise rate is
considered. No Lean, no manuscript change, no milestone completion.
**`(SUP')` on all of `R2_open`, `(P-complete)` and `(P-sound)` on
`R2_open`, `(PSOUND)`, `X8'`, `O2` and milestone 2 remain open; no leaf is
upgraded.**

Notes read first on `origin/optimal-noisy` (accepted state):
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope
lock), the `O2` and `E13` entries of [m2-gap-map-506.md](m2-gap-map-506.md)
with their `AUDIT-STATUS` paragraphs, [x10-o2-mid-506.md](x10-o2-mid-506.md)
with [x10-o2-mid-506-review.md](x10-o2-mid-506-review.md) (`R-O2M-1..7`),
[x10-o2-qs-506.md](x10-o2-qs-506.md) with
[x10-o2-qs-506-review.md](x10-o2-qs-506-review.md) (`R-O2Q-1..10`),
[x10-o2-agg-506.md](x10-o2-agg-506.md) with
[x10-o2-agg-506-review.md](x10-o2-agg-506-review.md) (`R-O2A-1..8`),
[x10-o2-sup-506.md](x10-o2-sup-506.md) with
[x10-o2-sup-506-review.md](x10-o2-sup-506-review.md) (`R-O2S-1..4`),
[x10-o2-win-506.md](x10-o2-win-506.md) with
[x10-o2-win-506-review.md](x10-o2-win-506-review.md) (`R-O2W-1..8`),
[r2-pos-506.md](r2-pos-506.md) with
[r2-pos-506-review.md](r2-pos-506-review.md) (`R-O2P-1..9`),
[r2-open-506.md](r2-open-506.md) with
[r2-open-audit-506.md](r2-open-audit-506.md) (`R1-R4`),
[r2-full-506.md](r2-full-506.md) with
[r2-full-audit-506.md](r2-full-audit-506.md) (frontier `190/333/485`),
[r2-mass-506.md](r2-mass-506.md), [r2-budget-506.md](r2-budget-506.md),
[r2-route2-506.md](r2-route2-506.md),
[r2-residual-band-audit-506.md](r2-residual-band-audit-506.md),
[composition3-promise-506.md](composition3-promise-506.md),
[r2-sup3-506.md](r2-sup3-506.md) and [r2-sup5-506.md](r2-sup5-506.md) for
`R2_small`, `(DET)` and `(MAR)`. Where a note and its audit disagree, the
audited (repaired) statement is used.

Companion checker written for this audit:
[verify_506_x10_o2_threshold_audit.py](verify_506_x10_o2_threshold_audit.py)
(standard library only; exact `int`/`Fraction`; no floating point in any
decision; no randomness; every block fatal; no code shared with the audited
verifier, which is executed only as a black box in its mutation block;
`218` independent exact checks in about `2-4` minutes and `35` MB peak
memory).

## 0. Verdicts

AUDIT-STATUS quote for the `O2` entry:

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O2T-1..9 (applied on this audit branch); `O2` stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.

| # | Packet item | Verdict | Repairs |
|---|---|---|---|
| 1 | The exact threshold in `h` between the subset-query lower bound and the `Q_s = O(1)` positive regime: exact statement, both directions, side conditions; polylog factor open? | **PASS with repairs.** The threshold exponent `1/alpha` is proved on both sides in `SQ` on the uniform ensemble; the exact threshold is sandwiched and the polylog factor is correctly **OPEN**. | R-O2T-1, R-O2T-7, R-O2T-8 |
| 2 | The adaptive/comparison-augmented lower bound: statement and proof, or the exact obstruction | **PASS.** No lower bound is claimed; the two reasons the oblivious proof fails are correct, the exact instance is reproduced, and the comparison-augmented counting bound is quoted at its recorded scope and does not separate. Both lower bounds are labelled **OPEN**. | -- |
| 3 | Every theorem and lemma: nothing overclaimed | **PASS with repairs.** All statements survive; the repairs are proof-level (a missing side condition in Lemma 2.1 and four arithmetic/justification defects in Theorem 3.2, one witness constant in Theorem 3.4, one prose factor in Remark 3.5). | R-O2T-1..8 |
| 4 | Every exact computation: rerun the verifier; recompute a meaningful part independently | **PASS.** `verify_506_x10_o2_threshold.py` reruns `OK: 1081 exact checks passed` in about `16` s; the audit checker recomputes the constants, the sharp maximum on a wider grid, different positive instances, a different impossibility instance, both transfer-matrix identities and the conditional obstruction with independent code. | -- |
| 5 | Imports at their audited scope, in repaired form; no removed claim reintroduced | **PASS.** `C_506`, `R2`, `K`, `N*`, Definitions V/P; `R2_small`, `G_tau`; `Q_s` (`R-O2M-1`); `SQ` (`R-O2M-4`); Theorem 5.3 with its `+1/h` (`R-O2Q-6`); `Q_s` unboundedness; the Eulerian structure (`R-O2S-1..4`). The withdrawn fixed-truth Theorem 4.1 is not used and no withdrawn claim is reintroduced. | -- |
| 6 | Failed approaches recorded, not used | **PASS.** The eleven recorded approaches are listed and none is constructed; the new failed route (per-middle `4^{-p}` identity) and the adaptive union-bound route are recorded and not used as positive results. | -- |
| 7 | Scope: `O2` OPEN, `E13` OPEN, no leaf upgraded, milestone 2 not complete, exactly `epsilon = 1/20`, no new axiom/sorry/admit | **PASS.** Both entries stay `OPEN`, no branch is constructed, only `19/20` and `1/60` appear, and the branch touches documentation only (no Lean file). | -- |
| 8 | The verifier: counts pinned, every block failure fatal, exact parsing (not substring), non-vacuous; at least ten further mutations | **PASS with observations.** Exact `Fraction`/`int` arithmetic, fatal blocks, real computations; but the count `1081` is display-only (not pinned) and there are no note pins, so statement-level mutations of the note survive by construction. Of `12` further mutations, `10` were killed and `2` survived as coverage weakenings. | -- |
| 9 | The gap-map update: accurate, labelled unaudited, no label upgraded, `AUDIT-STATUS` added | **PASS with repair.** The paragraph is `UNAUDITED` and upgrades no label, but its "success `1-o(1)`" is corrected to the theorem's constant, and the `AUDIT-STATUS` quote is added. | R-O2T-9 |

No item FAILs. The repairs are applied in
[x10-o2-threshold-506.md](x10-o2-threshold-506.md) and in the `O2` entry of
[m2-gap-map-506.md](m2-gap-map-506.md) with dated notes (R-O2T-9 for the gap
map).

## 1. The exact threshold (item 1)

**What the note proves.** The maximum of the audited subset-query bound is
`Theta(h^{-alpha}/(log_4 h)^{1-alpha})`, `alpha = log_4(20/19)` (Lemma
2.1, constants `1/8` and `2`). I re-derived the three cases of the upper
bound and the lower bound independently: the case split `q >= 0`,
`q < 0` with `y <= log_4 s`, `y >= log_4 s` is correct (`p >= 0` gives
`y <= s`, which the third case needs and does not state), and the lower
bound uses `p = floor(s) - r`, `4^r <= s < 4^{r+1}`, `5*4^alpha = 100/19 < 8`.
My Block B checks the two constants exactly at `h = 4^{4^j}` for `j <= 5`,
on the exact grid `h = 4^s` for every `s = 2..30` with the bracket
`1/28 < alpha < 1/27`, and on `h = 2^k` for `k in {20,50,100,200,400}`. All
pass.

**Repair R-O2T-1.** The lower bound needs the maximizing `p` to be in the
range, `p <= d`; the lemma's statement omitted that side condition. It is
false without it (`h = 4^100`, `d = 1`: the maximum is about `3.8/h`, the
claimed lower bound about `8.8 * 10^-6`). In every use of the note `h in R2`
and `s <= d` (Lemma 2.2), so the added side condition `d >= floor(log_4 h)`
is satisfied.

**Both directions.** Theorem 3.1 (impossibility at `h >= L^{1/alpha}`) is a
correct consequence of (5.3) plus Lemma 2.1 and the conditioning of
Section 1.4. Theorem 3.2 (the block-intersection algorithm) gives success at
least `1 - 9e^{-8} - o(1) > 0.99` at expected cost `O(h^alpha log h)`. The
conditioning extension of Section 1.4 is correct: with
`psi = O(h 2^{-L} + h^2 4^{-(L-1)} + h^2 2^{-0.58L})` and `h < L V^{L/2}`,
`V < 4^{1/25}` gives `psi -> 0` uniformly in `h in R2`, and
`P(success | E) <= P(success)/(1-psi)`.

**The sandwich.** `h*(L)` is defined at success `>= 1/2` and expected cost
`<= L`; the upper side `h*(L) <= c_2 L^{1/alpha}` follows from Theorem 3.1 at
`C = L`, and the lower side from Theorem 3.2. The lower-side witness constant
was wrong (R-O2T-7): `floor((L/(256 log L))^{1/alpha})` gives
`h^alpha log_4 h ~ L/(256 alpha)`, about `6.8` times `L/64`, so it does not
satisfy the note's own condition. With `2^14` both displays hold
(`2^14 alpha > 512`, `8(20/19)^2 2^alpha (9/2) < 128`). The theorem's
statement is unaffected.

**Is the polylog factor open as stated?** Yes. The sandwich leaves a factor
`(log L)^{1/alpha}` between the two sides, and nothing in the note (or in the
accepted notes) decides it. The note is also explicit that this is `SQ` on
the uniform ensemble and that the worst-case/minimax threshold is open,
because `Q_s` is unbounded on `R2_small`.

## 2. Adaptive and comparison-augmented models (item 2)

**No lower bound is claimed**, and the two recorded reasons for the failure
of the oblivious union-bound proof are exact:

1. the ratio step pairs the unconditional hit probability with the
   unconditional expected cost, while an adaptive `P_i` is a function of the
   past answers, so the conditional pair is the relevant one;
2. a past answer reveals letters of middles `z_x` at positions
   `x+1+P_j`, which coincide with fresh positions of `z*` whenever
   `x+1+P_j` meets `x*+1+P_i`; a past miss also conditions `z*|_{P_j}` to
   differ from `m|_{P_j}`.

The small instance is exact: `h = 8`, `L = 4`, `m = AC`, past `P = {0}`,
fresh `P' = {1}`. My Block F recomputes the posterior by summing over the
truths directly (not over the noise) and confirms
`P(x* in A') = 19/20`, `E|A'| = 37/15` unconditionally,
`57/59` and `175/59` given `A = {0}`, and `0` and `2` given `A = {0,1}`.
The obstruction is an obstruction to the proof, not a lower bound, as the
note says.

**Comparison-augmented model.** The note quotes the counting bound of
[x10-o2-mid-506.md](x10-o2-mid-506.md) Section 6 item 4 (`R-O2M-4` scope):
`Omega(log h/log L)` comparisons of cost `O(L)`, i.e.
`Omega(L log h/log L)`, which at `h = L^a` is `Omega(aL)` and does not
separate from `O(L)`. The `2`-Lipschitz observation
`|d(m,z_x) - d(m,z_{x+1})| <= 2` is correct (two adjacent middles differ in
two coordinates). Both directions remain **OPEN**, correctly labelled.

## 3. Theorems and lemmas (item 3)

Re-derived from the definitions; the label system is used consistently.

* **Lemma 2.1 (sharp maximum)** -- correct after R-O2T-1.
* **Lemma 2.2** -- correct after R-O2T-2. The delivered chain wrote
  `K(L) = L sqrt(V^L)`, but `K` is the ceiling; `h < K` with integer `h`
  gives `h < L V^{L/2}` directly. The same correction is in Section 1.4.
* **Theorem 3.1** -- correct from (5.3), Lemma 2.1 and Section 1.4; the
  `h >= L^{1/alpha}` step `L h^{-alpha} <= 1` is right, and the minimax
  reading ("an algorithm succeeding on every truth would contradict the
  average bound") is valid.
* **Theorem 3.2** -- the statement survives; four proof defects were
  repaired:
  * R-O2T-3: the displayed Chernoff bound
    `e^{-mu/8}(1+mu) <= e^{-7/8}(1+7) < 0.05` is false
    (`e^{-7/8} * 8 = 3.33...`). The correct lower-tail bound is
    `(1-p_s)^{t-1}(1-p_s+tp_s) <= e^{-(mu-1)}(1+mu) <= 9e^{-7} < 0.05`.
    The consequent "source has two votes with probability `1-o(1)`" is
    wrong; it is `1 - 9e^{-8}`, and the theorem's own constant
    `1 - e^{-8}(1+8) - o(1)` is the honest one.
  * R-O2T-4: `P(agree on P) <= 2^{-|P|}` is not Lemma 4.1, which bounds
    `E prod K` and gives only `(20/19)^{|P|} 2^{-|P|}`. Summing `m` first
    gives the matrix `M = (15/16) I + (1/80) J`; the same cycle computation
    (`M J = J M = (79/80) J`, `trace J = 4`) gives cycle factors
    `(79/320)^k`, `1`, `((79/80)^n+3(15/16)^n)/4^n`, each at most `2^{-k}`.
    My Block E checks the `M` formula against exhaustive enumeration and
    finds, e.g., the fully active value `5779/25600 > 4^{-2}` but
    `< 2^{-2}`.
  * R-O2T-5: the `C(t,2)` pair factor was dropped; with the sharper
    sum over shifts `h 4^{-2p} + p^2 2^{-2p}` the bound is
    `(t^2/2)(1/(4h) + p^2/(2h)) = o(1)`. Keeping `2d 2^{-2p}` instead would
    give `(t^2/2) d/h = L^{1-a(1-2alpha)}` at `h = L^a`, which is not
    `o(1)` for `a < 1/(1-2alpha) = 1.080...`.
  * R-O2T-6: the answer-size equality is not exact for overlapping middles;
    the `M`-split gives `E|A_i| <= h4^{-p} + p^2 2^{-p} + (19/20)^p <=
    3/2 + o(1)`, hence the expected cost `t(p+2)`.
  My independent exact sum over shifts (`sum_x P(agree on B_i)`) at
  `h = 1200`, `p = 6` is `2.26 * 10^-4`, far below both `h 4^{-p} = 0.29`
  and `2d 2^{-p} = 37.4`, which confirms that the crude per-overlap term is
  not the true size.
* **Corollary 3.3** -- correct after R-O2T-3 and R-O2T-7; the `h = L^a`
  membership `h in R2` holds for fixed `a` and large `L`, and `a alpha < 1`
  gives `h^alpha log h = o(L)`.
* **Theorem 3.4** -- statement correct; proof witness repaired (R-O2T-7).
* **Remark 3.5** -- correct after R-O2T-8; the cost gap to the lower-bound
  scale is `(log h)^{2-alpha}`, not `log h`.
* **Lemma 4.1 (transfer matrix)** -- correct. I re-derived
  `K^2 = (196/225) I + (29/900) J` (eigenvalues `1` and `196/225`), the
  cycle products (`J^2 = 4J`, `J K^2 = K^2 J = J`) and the `zeta` display,
  and my Block E checks the formula against enumeration on six cases. The
  `2^{-|P|}` consequence is right (the fully active factor is at most
  `2^{-n}` for `n >= 2`, and `Delta = 0` is excluded).
* **Corollary 4.2** -- correct: with disjoint middle supports no shift cycle
  is fully active, so the value is exactly `4^{-|P|}`.
* **Remark 4.3** -- correct: at `h = 6`, `x = 0`, `x* = 3`, `P = {0,3}` the
  value is `55291/270000 = 0.2047...`, above `4^{-2}` and below `2^{-2}`.

Nothing open is called proved. No theorem statement is false after the
repairs.

## 4. Exact computations (item 4)

* `python3 docs/research/verify_506_x10_o2_threshold.py` reruns
  `OK: 1081 exact checks passed` in about `16` s (standard library, exact
  `int`/`Fraction`, no randomness, fatal blocks).
* My independent checker recomputes with separate code:
  * the constants `V < 4^{1/25}`, `1/28 < alpha < 1/27`,
    `5*4^alpha < 8`, `V < 2^{0.58}`;
  * the sharp maximum at `h = 4^{4^j}` (`j = 1..5`), at `h = 4^s`
    (`s = 2..30`) and at `h = 2^k` (`k = 20..400`), with exact rational
    brackets for both irrational powers;
  * positive instances at `(L,a) = (10^6,7), (10^6,10), (10^6,12)` (not the
    audited `8,10,13`): `h in R2`, the `p` pin, `t`, `tp <= d`, `mu >= 8`,
    `t(p+2) <= L`, and the repaired pair-union bound with the `C(t,2)`
    factor;
  * a different impossibility instance `L = 10^5`, `h = 4^{4^4}`:
    `h in R2`, `h >= L^{1/alpha}` (`20^256 > 10^5 * 19^256`) and the value
    below `1/2`;
  * the `K`-transfer formula and the `M`-transfer identity against
    exhaustive enumeration for `h = 5, 6`, including a fully active cycle.
* The audited verifier's Block E brute force is the bulk of its `16` s; its
  count is reproducible. Its `55291/270000` is confirmed by my own
  enumeration (`55291/270000`).

## 5. Imports (item 5)

Every import is used at its repaired scope:

* `C_506`, `R2`, `K`, `N*`, Definitions V/P: composition3 Section 1 and
  3.2, audited;
* `R2_small = R2_tri^m` with arbitrary multiplicities and `G_tau`:
  r2-sup3 Section 1.1, r2-sup5 Section 1.2, audited with repairs;
* the middle profile and `Q_s`: `R-O2M-1`;
* `SQ` (query-only access): `R-O2M-4`;
* Theorem 5.3 and its `+1/h` term: `R-O2M-4`, `R-O2Q-6` (the one-line guess
  term is used as audited, not improved);
* `Q_s` unbounded on `R2_small`: x10-o2-qs Theorem 3.2 (after
  `R-O2Q-1..4`);
* the Eulerian structure: `R-O2S-1..4`.

The **withdrawn** fixed-truth Theorem 4.1 of
[x10-o2-qs-506.md](x10-o2-qs-506.md) is explicitly not used (`R-O2Q-6`),
and no claim removed by an earlier audit is reintroduced: not the
`h^{-alpha}/log h` maximum (`R-O2Q-7`), not the `h/4^s` floor
(`R-O2M-1`), not the unqualified `c_z <= 3` (`R-O2A-8`), not the withdrawn
primitivity exponent or the `(L-1)`-profile implication (`R-O2Q-3`,
`R-O2Q-5`). The header lists `R-O2P-1..9` as in force; no r2-pos statement is
actually used in a proof, which is harmless.

## 6. Failed approaches (item 6)

Checked one by one: the fixed-point contraction, the constant-cap mass
interface, the two non-search interfaces, the sub-read branches, the score
self-check, the marginal-Eulerian interface, the Eulerian support step, the
A-family exact-window search (recorded as inconclusive, not refuted,
`R-O2A-5`), the exact-lookup middle interface, the distance-query exact
normalizer and the capped range-DFS trie. None is retried. The note's own new
failed approach -- the exact per-middle `4^{-p}` identity, which fails on a
fully active shift cycle (Remark 4.3) -- is recorded and not used as a
positive result, and the adaptive union-bound route is recorded as not
extending. The Eulerian structure is used only as structure, not as a
decision device.

## 7. Scope (item 7)

* `O2` and `E13` stay **OPEN** in the note, the gap map and this audit; no
  leaf is upgraded; milestone 2 is not claimed complete.
* Exactly `epsilon = 1/20`: the only channel constants are `19/20` and
  `1/60`.
* No new axiom, `sorry` or `admit`: the target commit touches three
  documentation files only (`x10-o2-threshold-506.md`,
  `verify_506_x10_o2_threshold.py`, `m2-gap-map-506.md`); no Lean file.
* The goal is not changed and no other noise rate is considered. The note is
  explicit that its positive side is average-case on the uniform ensemble in
  the query-only model, not a minimax algorithm, and that no branch is
  constructed.

## 8. The verifier (item 8)

Rerun: `1081` exact checks, about `16` s, standard library only, exact
`int`/`Fraction`, no floating point in any decision, no randomness, every
block fatal.

* **Exact parsing.** There is no parsing: the verifier never reads the note
  (`open(`, `read_text` and `Path(` do not occur; the note's file name is
  only in the docstring). Statement-level mutations of the note therefore
  survive by construction -- a coverage limit, not a false claim.
* **Count pinned?** No. The final `print` of `CHECKS` is display-only; a
  mutation printing `CHECKS + 1` still exits `0`.
* **Non-vacuity and further mutations.** I ran `12` black-box mutations of
  the audited verifier (my driver, no shared code). Killed (`10`): `V^25`
  against `3*3136^25`; the `4^38` alpha bracket; the one-read base
  `19/20 -> 18/20`; the `55291/270000` pin; the `57/59` and `2` conditional
  pins; the `union < 1/100` margin; the impossibility margin at `10^-25`;
  the fully active `196/225 -> 197/225`; the source mean `>= 8 -> >= 9`.
  Survived (`2`): the tail loop `range(s+1, s+201) -> range(s+1, s+1)`
  (an empty loop) and the count display. Both are coverage weakenings.
* **Coverage limits.** One instance per block, no note pins, and the mutation
  block checks only a handful of named inequalities. The verifier checks no
  analytical proof, as the note says.

## 9. The gap-map update (item 9)

The delivered `O2` paragraph is headed **UNAUDITED**, says it upgrades no
label, and keeps `O2`/`E13` `OPEN`: the labelling is correct. One sentence
was inaccurate: "success `1-o(1)`" for Theorem 3.2, which is
`1 - 9e^{-8} - o(1) > 0.99` (R-O2T-9). It is corrected in place. The rest
matches the note at its repaired scope: the `Theta` maximum and its correction
of the log power, the impossibility at `h >= L^{1/alpha}`, the algorithm's
cost, the exact exponent, the sandwich with the polylog **OPEN**, the exact
adaptive instance, the comparison-augmented counting bound, and the
average-case caveat. The `AUDIT-STATUS` quote of Section 0 is added. No label
changes: `O2` and `E13` stay **OPEN**.

## 10. Repairs (R-O2T-1..9)

| Repair | Where | Change |
|---|---|---|
| R-O2T-1 | [x10-o2-threshold-506.md](x10-o2-threshold-506.md) Lemma 2.1 | Added the side condition `d >= floor(log_4 h)` needed by the lower bound (satisfied for every `h in R2` by Lemma 2.2); the bound is false without it. |
| R-O2T-2 | Lemma 2.2, Section 1.4 | `K(L) = L V^{L/2}` corrected: `K` is the ceiling, and `h < K` with integer `h` gives `h < L V^{L/2}`. |
| R-O2T-3 | Theorem 3.2 proof, Section 0, Corollary 3.3, Ledger | The false Chernoff display is replaced by `e^{-(mu-1)}(1+mu) <= 9e^{-7} < 0.05`; `1-o(1)` for the source's two votes is corrected to `1 - 9e^{-8}`. |
| R-O2T-4 | Theorem 3.2 proof | `P(agree) <= 2^{-|P|}` is proved with the `M`-transfer matrix `M = (15/16)I + (1/80)J`, not with Lemma 4.1 (which gives only `(20/19)^{|P|}2^{-|P|}`). |
| R-O2T-5 | Theorem 3.2 proof | The `C(t,2) <= t^2/2` factor is restored, and the overlapping sum is sharpened to `p^2 2^{-2p}`; the result is `o(1)` since `t = O(h^alpha)`. |
| R-O2T-6 | Theorem 3.2 proof | The answer-size equality is replaced by the upper bound `h4^{-p}+p^2 2^{-p}+(19/20)^p <= 3/2+o(1)`, which still gives the expected cost `t(p+2)`. |
| R-O2T-7 | Theorem 3.4 proof | The witness constant `256` is replaced by `2^14` and the condition by `h^alpha log_4 h <= L/512`; `256` does not satisfy the delivered condition (about `6.8` times too large), and the cost display is recomputed. The theorem statement is unchanged. |
| R-O2T-8 | Remark 3.5 | "loses a factor `log h`" corrected to the factor `(log h)^{2-alpha}` between the algorithm's cost and the lower-bound scale. |
| R-O2T-9 | [m2-gap-map-506.md](m2-gap-map-506.md), `O2` entry | "success `1-o(1)`" corrected to `1 - 9e^{-8} - o(1) > 0.99`; the `AUDIT-STATUS` quote is added; no label changes. |

## 11. What this audit does not do

It does not re-audit the imported machinery (`C_506`, `R2`, `R2_small`,
`R2_open`, the one-read law, `Theorem 5.3` and its `+1/h` term, the
Eulerian structure); it takes them at their recorded repaired status. It
constructs no branch, proves no lower bound for general `O(nL)` algorithms,
and does not touch `(PSOUND)`, `X8'`, `O2` or milestone 2. It does not
decide the polylog factor of `h*(L)`, the adaptive or comparison-augmented
lower bounds, or the minimax threshold.

## Ledger

**Question.** Is the O2 threshold note `x10-o2-threshold-506.md` (session
50, `research/506-s50-o2threshold-20261221`) correct at exactly
`epsilon = 1/20`, does it respect the scope lock, and does it claim only what
it achieves?

**Result.** PASS with repairs R-O2T-1..9, applied. The core results hold:
the sharp maximum `Theta(h^{-alpha}/(log_4 h)^{1-alpha})` with constants
`1/8` and `2`, the impossibility at `h >= L^{1/alpha}` in `SQ` on the uniform
ensemble, the block-intersection algorithm at expected cost
`O(h^alpha log h)` and success `> 0.99`, the exact threshold exponent
`1/alpha`, the sandwich `c_1(L/log L)^{1/alpha} <= h*(L) <= c_2 L^{1/alpha}`
with the polylog factor **OPEN**, the transfer-matrix lemma, and the exact
obstruction to the adaptive union bound. The repairs add a missing side
condition, correct four proof defects in Theorem 3.2 (a false Chernoff
display, a misattributed agreement bound, a dropped pair factor and an
inexact answer-size equality), fix the witness constant of Theorem 3.4 and
one prose factor, and correct the gap-map sentence. No theorem statement is
false after the repairs; `O2` and `E13` stay **OPEN** and no leaf is
upgraded.

**Epistemic class.** Independent audit of a research note: re-derivations
plus an independent exact finite verifier. Agreement is not a proof
promotion.

**Assumptions.** Exactly `epsilon = 1/20`; the scope lock; `L >= 400` for the
`R2` statements; the subset-query model with query-only access (`R-O2M-4`);
the uniform-truth ensemble for the positive side; `Q_s` as defined.

**Evidence.** [verify_506_x10_o2_threshold_audit.py](verify_506_x10_o2_threshold_audit.py)
(`218` exact checks, about `2-4` minutes, `35` MB peak, no shared code); the
audited verifier `OK: 1081 exact checks passed`; the re-derived arguments of
Sections 1-9 and the mutation matrix of Section 8.

**Failed approaches.** None of my own against the note's claims. Two of my
intermediate suspicions did not survive checking and are recorded for
completeness: I first thought the `E|A'| = 37/15` instance was wrong (my
hand computation had missed that the channel value for a mismatch is `1/60`,
not `1/80`; the enumeration confirms `37/15`), and I first read the `M`-cycle
mixed factor as `4c^k` instead of `4^j c^k` (the exact enumeration of the
`j = 1` cycle gives `(79/320)^k`).

**Recommended next packet.** (a) Decide the polylog factor of `h*(L)`: an
identification-based lower bound (Yao on the uniform ensemble with the exact
posterior over candidate sets) or an algorithm reaching
`h^alpha (log h)^{1-alpha}`. (b) An adaptive `SQ` lower bound, or an adaptive
algorithm beating `h^alpha log h`. (c) A comparison-augmented algorithm or
lower bound at `h = L^a`. (d) The support-recovery half
`(DET)`/`(MAR)`/guard/`(I)`.

**Branch and commit.** `research/506-s50-o2thresholdaudit-20261221`, based on
`origin/research/506-s50-o2threshold-20261221` (`a33cf86b`) with
`origin/optimal-noisy` (`aa8cfc02`) merged; see the tip commit for this
review, the independent verifier and the repairs.

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O2T-1..9 (applied on this audit branch); `O2` stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.
