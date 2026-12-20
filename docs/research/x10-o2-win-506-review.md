# Independent audit of `x10-o2-win-506.md`: the exact-window kind at `L = 400` (#506 milestone 2, `O2`/`E13`, exactly `epsilon = 1/20`)

Status: **independent audit note.** Session 50, 2026-12-20, branch
`research/506-s50-o2winaudit-20261219`, based on
`origin/research/506-s50-o2win-20261219` at `747a71c0`, with
`origin/optimal-noisy` merged in. Exactly `epsilon = 1/20` symmetric
substitution throughout; no other noise rate is considered. No Lean, no
manuscript change, no milestone completion. **`(P-complete)` on `R2_open`,
`(P-sound)` on `R2_open`, `(SUP')`, `(PSOUND)`, `X8'`, `O2` and milestone 2
remain open; no leaf is upgraded.**

I did not write the audited note [x10-o2-win-506.md](x10-o2-win-506.md) or
its verifier [verify_506_x10_o2_win.py](verify_506_x10_o2_win.py). I had no
access to the author's context. The audit is independent in the sense that
every finite claim was recomputed by a separate checker
([verify_506_x10_o2_win_audit.py](verify_506_x10_o2_win_audit.py), written
from the definitions, sharing no code with the audited verifier) and every
analytical step was re-derived. Agreement between a worker and an audit
does not promote a claim to a stronger epistemic class.

Notes read first on `origin/optimal-noisy` (accepted state):
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope
lock), the `O2` and `E13` entries of
[m2-gap-map-506.md](m2-gap-map-506.md), [r2-pos-506.md](r2-pos-506.md)
with [r2-pos-506-review.md](r2-pos-506-review.md) (`R-O2P-1..9` in force),
[r2-open-506.md](r2-open-506.md) with
[r2-open-audit-506.md](r2-open-audit-506.md) (`R1-R4`),
[r2-full-506.md](r2-full-506.md) with
[r2-full-audit-506.md](r2-full-audit-506.md) and
[r2-full-reaudit-506.md](r2-full-reaudit-506.md) (the corrected TV
frontier `190/333/485`), [r2-mass-506.md](r2-mass-506.md),
[r2-budget-506.md](r2-budget-506.md), [r2-route2-506.md](r2-route2-506.md),
[r2-residual-band-audit-506.md](r2-residual-band-audit-506.md),
[composition3-promise-506.md](composition3-promise-506.md) (Definitions V
and P, §1, §3.2, §4), and the `O7` entry of the gap map. Where a note and
its audit disagree, the audited (repaired) form is used.

Companion checker: [verify_506_x10_o2_win_audit.py](verify_506_x10_o2_win_audit.py)
(standard library only; exact `int`/`Fraction`; every logarithm a rigorous
rational bracket by range reduction and the `atanh` series, every square
root an integer square root at scale `10^60`; no floating point in any
decision; no randomness; no shared code with the audited verifier; `13268`
independent checks in about 37 seconds and about 19 MB peak memory; a
`--slow` flag adds a wider `(h_T, d)` grid and gives `16095` checks).

## 0. Verdicts

AUDIT-STATUS quote for the `O2` entry:

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O2W-1-R-O2W-8 (applied on this audit branch); item 1 FAILs as delivered and is corrected by R-O2W-1, every other item passes after its repairs, `O2` stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.

| # | Packet item | Verdict | Repairs |
|---|---|---|---|
| 1 | The second-pair search: the A-family minimum, the "about 100x above the threshold", larger `h` or `d` worse | **FAIL as delivered, PASS after repair** | R-O2W-1, R-O2W-6 |
| 2 | The 345-tag attempts: the exact-window exponent and the affinity bound `A^345 > 1/4` | **PASS with repairs** | R-O2W-2, R-O2W-3 |
| 3 | The universal no-refutation bound via `sum (p-q)^2/(2 max(p,q))` | **PASS with repair** (the `H^2` constant) | R-O2W-4 |
| 4 | What is decided: the refuted / bounded / open labels | **PASS with repairs** | R-O2W-2, R-O2W-3, R-O2W-5 |
| 5 | Scope: `O2` OPEN, no leaf upgraded, no milestone completion, exactly `epsilon = 1/20`, no axiom/sorry/admit, no withdrawn claim reintroduced | **PASS** | -- |
| 6 | The verifier: rerun, non-vacuity, exact parsing, further mutations | **PASS with repairs** | R-O2W-7 |
| 7 | The gap-map update: accurate, labelled, upgrading no label | **PASS with repairs** | R-O2W-8 |

The repairs are listed in §8 and were applied on 2026-12-20.

## 1. The second pair (item 1)

**The family is exactly as defined.** `S = A^{h_S-1}C`, `T = A^{h_T-1}C`,
`h_S = h_T + d`, `h_T >= 6L/5`, `L = 400`. I checked independently, by
enumerating windows of the actual words: the `L` windows `W_j =
A^{L-1-j} C A^j` are distinct; the Hamming distances are exactly
`d(A^L,A^L) = 0`, `d(A^L,W_j) = 1`, `d(W_i,W_j) = 2` (`i != j`),
`d(W_j,W_j) = 0`; the spectra are `h_S - L` copies of `A^L` plus one of
each `W_j` (and `h_T - L` for `T`); for `d = 1` the spectra differ in
exactly one window (`m_S = m_T + 1` at `A^L`); `h = 480, 481` satisfy
`6L/5 <= h` and `h^2 3136^L < L^2 3307^L` (so `h in R2`), and the words are
primitive. `C_506` membership is the audited import
([r2-open-506.md](r2-open-506.md) Theorem 2.2).

**The law is not the law of the kind (R-O2W-1).** The exact-window kind of
[r2-full-506.md](r2-full-506.md) Definition 4.1 has **one coordinate per
distinct window**: `(N_w)_{w in A_g}` with `N_w = #{i : Y_i = w}`. For
`g = T` the distinct windows are `A^L` and `W_0..W_{L-1}`, so the one-read
law is a multinomial with `402` categories. The audited verifier's
`afam` instead gives the `A^L` coordinate `h_T - L` coordinates
(`cats = [(h_T - L, "AL")] + ...`), which is the law of a positional
statistic that knows *which* occurrence of `A^L` a read matched; no read
carries that information, and the resulting total mass of the `A^L`
categories (`80 * p` at `h_T = 480`) is not the mass of any event of the
read law. I recomputed both models exactly:

| model at `h_T = 480`, `d = 1` | `KL` | `H^2` |
|---|---|---|
| exact-window kind (one coordinate per distinct window) | `4.01738e-14` | `2.00670e-14` |
| positional model of the audited verifier | `8.13374e-13` | `4.06065e-13` (`4.04208e-13` for the constant-`4` sum) |

The note's displayed `8.13374e-13` and `4.04208e-13` are the second row:
they are not the exact-window statistic. The same replacement changes the
`n_K/N_ub` values: at `(480, 1)` the exact bracket is
`[1.99989, 1.99989]`, not `9.92853e-2`.

**What the corrected numbers say.**

* The no-refutation certificate (`n_K/N_ub <= 1`) **fails** for the
  `d = 1` pairs: `1.99989` (`h = 480`), `2.13751` (`500`), `2.48728`
  (`600`), `2.11061` (`1200`), and `2.51660` at `h = 800` in the wider
  grid. It holds for the `d = 2` pair (`4.98339e-1` at `480`) and for the
  v-pair (`2.91466e-4`).
* The kind is still **not refuted**: `KL` is at least `4.01738e-14`
  against a threshold of at most `7.97720e-15` at `(480, 1)`, and the
  closest tabulated ratio is about `4.05` (`h_T = 600`); the wider grid
  reaches `3.998` at `h_T = 800`. No computed pair is near a refutation.
* `8.13374e-13` is not a minimum in any model: the delivered note's own
  table had `5.46554e-14` at `h_T = 1200`, and the exact-window kind has
  `3.93335e-16` there. It was the largest ratio in the positional model.
* "About `10^2` above the threshold" is wrong for the kind: the margin is
  about `5` at `(480, 1)`.
* "Larger `h` or `d` is worse" is only half right: larger `d` is worse for
  the ratio, while larger `h` is not monotone worse (`2.48728` at `600`
  against `1.99989` at `480`).

The note's conclusion "the exact-window kind is not refuted at `L = 400`"
survives; its table, ratio, minimum, margin and monotonicity claims did
not. After R-O2W-1/R-O2W-6 they are the corrected ones above.

## 2. The 345-tag attempts (item 2)

**The arithmetic is exact.** `Lambda_3 = ln(4/sqrt 7) = (1/2) ln(16/7)`,
bracketed to `4.13339e-1`; `Lambda_3/345` is `1.19808e-3`; `TV = 49/22500`
is reproduced independently from the signed matrix `R` of the pair
(`||R||_1 = 392/75`), and `TV^2/2 = 2.37135e-6`.

**The exact-window exclusion is valid, with a different exponent name
(R-O2W-2).** Lemma 2.3 and Jensen give `D_B <= KL/2`, not a bound on the
Chernoff information `C` (which is at least `D_B`). The rigorous necessary
condition is `n D_B >= Lambda_u` ([r2-full-506.md](r2-full-506.md)
Theorem 3.1), so at `345` reads one needs `KL >= 2 Lambda_3/345`; with
`KL < 7.31e-12` the kind needs at least `2 Lambda_3/KL >= 1.13088e11`
reads at `u = 3`. The ledger's phrase "its exponent is 10^11 times too
small" names the read count, not a factor: the factor at `345` reads is
about `3.3 x 10^8`. Both statements are repaired in the note.

**The affinity bound is `A^345 > 1/4`, and the note's derivation of it is
invalid (R-O2W-3).** `A >= 1 - TV` and
`345 * (-ln(1-TV)) = 7.52152e-1 < ln 4 = 1.38629` give
`A^345 >= (1-TV)^345 > 1/4` (exactly `4 * 22451^345 > 22500^345`). The
note instead used `A^n <= e^{-n TV^2/2}` and `345 TV^2/2 = 8.18118e-4 <
ln 4`: that inequality is an *upper* bound on `A^n` and implies nothing
about `A^n > 1/4`. A counterexample, checked exactly: for
`p = (1,0)`, `q = (19839/20000, 161/20000)` one has `TV = 161/20000`,
`345 TV^2/2 < 1 < ln 4`, and `A^345 = (19839/20000)^345 <= 1/4`. The
conclusion `A^345 > 1/4` is true; the displayed reason was not.

## 3. The universal no-refutation bound (item 3)

**The `KL` half is correct.** `ln x >= 2(x-1)/(x+1)` gives
`KL >= 2 sum (p-q)^2/(p+q)`, and `p+q <= 2 max(p,q)` gives
`KL >= sum (p-q)^2/(2 max(p,q))`; my verifier checks the chain on the
exact-window pair and on a small instance.

**The `H^2` half is false as stated (R-O2W-4).** Termwise,
`(p-q)^2 = (sqrt p - sqrt q)^2 (sqrt p + sqrt q)^2` and
`(sqrt p + sqrt q)^2 <= 4 max(p,q)`, so
`H^2 >= sum (p-q)^2/(4 max(p,q))`. The constant `2` fails on
`p = (1/2,1/2)`, `q = (1/4,3/4)`: `H^2` is about `0.0681` while
`sum (p-q)^2/(2 max) = 5/48` is about `0.1042`. The note itself said that
"the verifier uses the safer constant `4`", so the note and its verifier
disagreed; the note is repaired.

**Scope.** The bound is for the one-read laws of the exact-window kind at a
pair of truths. The note correctly leaves the universal statement OPEN:
"the worst case of that expression over admissible spectra is not
determined here" is accurate, and no general impossibility is claimed.
The repair makes the universal statement harder, not easier.

## 4. What is decided (item 4)

The note must not claim the kind is refuted if it is not, and it does not:
it says "the exact-window kind is not refuted at `L = 400`" and "no pair
in the computed family can refute it" (a general impossibility OPEN), and
this is what the computations support after R-O2W-1. The labels assigned
to the four newly proved statements are correct after the repairs:
Lemma 2.2 and Lemma 2.3 ("proved here"), §4.2 and §4.3 ("proved here" --
their proofs now use `D_B <= KL/2` and the `U` route), the family tables
("computed exact", finite instances only), and the OPEN items (a general
no-refutation bound, the pair's Chernoff information, the tag, `O2`).

Before the repairs, three labels did not match their content: §4.2 was
labelled "proved here" while bounding `D_B` under the name of `C`; §4.3 was
labelled "proved here" with an invalid step; and §3.3's "checked exactly"
covered five rows while the sentence spoke of "the family". One further
defect is repaired under R-O2W-5: the note's criterion said that a pair
"refutes" when `n_K > N_ub`, but `n_K` is an upper bound on the reads that
*suffice* for the likelihood-ratio test, so `n_K > N_ub` refutes nothing;
only `n_K <= N_ub` certifies no-refutation, and a refutation needs an
upper bound on `KL` below `2 Lambda_u/N_ub`.

## 5. Scope (item 5)

* `O2` stays **OPEN** in the note, the gap map and the audit; no leaf is
  upgraded; milestone 2 is not claimed complete.
* Exactly `epsilon = 1/20` is used throughout (`K(a,a) = 19/20`,
  `K(a,b) = 1/60`); no other noise rate appears.
* No Lean is changed; the note contains no `axiom`, `sorry` or `admit`
  (it is a research note, and the scope lock's ban is respected).
* No claim removed by an earlier audit is reintroduced: the note uses the
  corrected `Lambda_u = -ln(2 sqrt(2^-u(1-2^-u)))` (not the withdrawn
  `(u-1) ln 2` form), the corrected frontier `190/333/485`, the repaired
  sub-read form of [r2-open-506.md](r2-open-506.md), and describes `345`
  as the `m`-full-read frontier.
* No merged statement is contradicted by the repaired note. The one place
  where the delivered note contradicted an accepted one was its `H^2`
  constant-`2` claim, which the accepted verifier practice already used
  with constant `4` (R-O2W-4).

## 6. The verifier (item 6)

**Rerun.** `python3 docs/research/verify_506_x10_o2_win.py` printed
`OK: 22961 exact checks passed` in about 18 seconds on this machine (the
note says "about nine seconds"; the count is exact). It uses the standard
library only, `int`/`Fraction`, directed `atanh` brackets and integer
square roots; there is no floating point in any decision (only in two
`print`s) and no randomness. After R-O2W-7 it prints
`OK: 22967 exact checks passed`.

**Exact parsing.** The note is pinned by exact substring matching after
whitespace normalization (`note_displays`), not by numeric parsing. This is
the accepted pattern, with gaps: I mutated a scratch copy of the note and
the delivered verifier

| mutation | delivered verifier |
|---|---|
| `8.13374e-13` -> `8.13373e-13` | caught |
| `7.31e-12` -> `7.32e-12` | caught |
| `1.19808e-3` -> `1.19809e-3` | caught |
| `8.06054e-15` -> `8.06053e-15` | caught |
| `TV = 49/22500` -> `50/22500` | **survives** |
| frontier `190` -> `191` | **survives** |

and of the verifier itself: `GEOM = 1/58` caught, `KERNEL = 19/21`
caught, `upoly` with `5` instead of `4` caught (by the note pin),
`4 max` -> `2 max` caught (by the note pin), and weakening
`ratio_hi < 1/10` to `ratio_hi < 1` survives (a weaker assertion, as
expected). R-O2W-7 adds pins for `TV = 49/22500` and for
`189 U < Lambda_3 < 190 U`.

**Further findings in the delivered verifier.**

* Block A computed the positional model of §1 (the main failure); R-O2W-7
  replaces it by the exact-window law with exact `H^2` brackets and
  correct no-refutation checks (`ratio_hi > 1` for the `d = 1` rows).
* `ln_bounds` returns a *swapped* bracket for `0 < x < 1`
  (`ln_bounds(1/2)` gives `(-0.6931471805599442, -0.6931471805599453)`:
  `lo > hi`), because the `atanh` tail is negative there. No call in the
  delivered or repaired script uses `x < 1`, so nothing computed is
  affected; R-O2W-7 restricts the documented domain to `x >= 1` and
  asserts it.
* Block D's affinity check used the `TV^2/2` inequality that does not
  imply `A^345 > 1/4`; R-O2W-7 checks `345 U < ln 4` and the exact
  `4 * 22451^345 > 22500^345` instead.
* In Block B `p_sum`/`q_sum` are computed and never used, and the check
  labelled "the small instance's statistic `D_B` is below `KL/2`" only
  compares a lower bracket of `D_B` with an upper bracket of `KL`; it is
  true but nearly vacuous. These are not repaired (no claim depends on
  them).

## 7. The gap-map update (item 7)

As delivered, the `O2` progress entry ([m2-gap-map-506.md](m2-gap-map-506.md))
is labelled `UNAUDITED` and upgrades no label: it says `O2` stays OPEN,
that the note is a progress note and that it decides neither goal. That
part is accurate. Its text repeated three statements corrected above: "the
best is `KL = 8.13374e-13` at `h_T = 480`, `d = 1`" (not a minimum, and the
positional model), "Every computed pair is certified not to refute" (false
for the `d = 1` A-family rows under the kind's law), and
"`C <= KL/2 < 3.66e-12`" (`D_B`, not `C`). R-O2W-8 corrects the paragraph,
updates the verifier count to `22967`, and adds the AUDIT-STATUS quote of
§0. The entry still upgrades no label: `O2` stays **OPEN**.

## 8. Repairs (R-O2W-1..8)

| Repair | Where | Content |
|---|---|---|
| R-O2W-1 | [x10-o2-win-506.md](x10-o2-win-506.md) §3, table, §3.3, §3.4, §0, ledger | The A-family law is the exact-window law (one coordinate per distinct window); the table, ratios, minimum, margin and monotonicity are recomputed; the no-refutation certificate is reported as failing for the `d = 1` rows. |
| R-O2W-2 | note §4.2, §0, ledger | Bounds `D_B`, not the Chernoff information; the exclusion uses `n D_B >= Lambda_u`; the needed count is `>= 1.13088e11` reads. |
| R-O2W-3 | note §4.3 | `A^345 > 1/4` is derived from `A >= 1 - TV` and `345 U < ln 4`; the `TV^2/2` route is stated to be invalid, with an exact counterexample. |
| R-O2W-4 | note §1.3 | Hellinger constant `4` (constant `2` false, with the `p = (1/2,1/2)`, `q = (1/4,3/4)` counterexample). |
| R-O2W-5 | note §2 | The criterion no longer claims that `n_K > N_ub` refutes. |
| R-O2W-6 | note title, §0, §3.3, §3.4, ledger | "Computed" where only the computed family is meant; monotonicity in `h` dropped. |
| R-O2W-7 | [verify_506_x10_o2_win.py](verify_506_x10_o2_win.py) | Block A exact-window law with exact `H^2` brackets and correct checks; Block D affinity check; `ln_bounds` domain; pins for `TV` and the frontier. |
| R-O2W-8 | [m2-gap-map-506.md](m2-gap-map-506.md), `O2` entry | Corrected numbers and exponent name, verifier count, AUDIT-STATUS added. |

No label is upgraded; `O2` stays **OPEN**.

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O2W-1-R-O2W-8 (applied on this audit branch); item 1 FAILs as delivered and is corrected by R-O2W-1, every other item passes after its repairs, `O2` stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.
