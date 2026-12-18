# Independent audit of `x10-o3-span-506.md` (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit, 2026-12-18, PASS with repairs R-O3S-1 to
R-O3S-5.** The audited packet is [x10-o3-span-506.md](x10-o3-span-506.md)
(branch `research/506-s50-o3span-20261218`, tip `a9c1552a`), with its
verifier [verify_506_x10_o3_span.py](verify_506_x10_o3_span.py) and the O3
gap-map update. This review was written on branch
`research/506-s50-o3spanaudit-20261218`, based on the packet branch with
`origin/optimal-noisy` merged. Issue #506, milestone 2, under the scope lock
in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). **O3
stays OPEN; no leaf is upgraded; milestone 2 is not complete.**

The independent verifier is
[verify_506_x10_o3_span_audit.py](verify_506_x10_o3_span_audit.py), written
from scratch for this audit with no code shared with the packet verifier:
words are plain Python tuples (the packet uses bitmask integers), the defect
is the definitional circular `n_11` difference on `S = w + v + z` and
`T = w + w` with explicit modular indexing (the packet builds symbolic
quadratic forms), and span membership is decided on evaluation vectors over
every binary `q`-periodic `p` by exact `Fraction` elimination. Standard
library only, exact integers and `Fraction`, no randomness, no floating
point in any decision. Default run: `OK`, about `43` s; `--wide --deep`:
`OK`, about `2` min `51` s; peak memory `16.4` MB (measured), far below
`1.5 GB`.

## 0. Verdicts

| # | Item (packet) | Verdict |
|---|---|---|
| 1 | The counterexamples to the general span statement, recomputed exactly; in scope and outside the audited family; the `504`/`912` reproduction | **PASS** |
| 2 | The zero-set claim: common binary zeros exactly the constants, `cut_A = 0`, `E-FORCE` not refuted; the note claims no more | **PASS** |
| 3 | The pinned subfamily and `E_{s+q} = E_s`: ranges recomputed, labelled COMPUTED not proved | **PASS with repairs** R-O3S-1, R-O3S-2 (the exactness sentences are family-bound) |
| 4 | Lemma M-IND and the conditional claim (M-IND + G-DIFF-POS gives the interior identity for `s > 4d`) | **PASS with repair** R-O3S-3 (M-IND unproved and reproduced; the reduction has a gap) |
| 5 | Consequences: E-FORCE-SPAN and EFORCE-ROTCLS correct; no merged statement overclaims; merged wording to narrow | **PASS with repair** R-O3S-4 (the observed `G-k` set), R-O3S-5 (merged ring wording) |
| 6 | Scope: the `ROT-CLS-(1)` split, `c = 3` not started, O3 OPEN, no leaf upgraded, no removed claim reintroduced | **PASS** |
| 7 | The verifier: rerun default and `--wide --deep`; checks at the stated strength, not vacuous, further and statement-level mutations | **PASS with caveats** (all runs `OK` and the counts match; `13` of `22` further mutations caught, `9` assertion removals survive) |

The note's own 11-row verdict table, row by row:

| # | Note's row | Audit |
|---|---|---|
| 1 | The span statement, `k <= 2q`, audited family (`504`, `912` at `q <= 7`) | **confirmed COMPUTED exact**, reproduced instance by instance |
| 2 | The span statement in general | **confirmed REFUTED** for `k` near `G` (independent exact ranks `6 < 7`, `4 < 5`, `3 < 4`) |
| 3 | `E_s = -cut_A` on the window (Sec. 3.1) | **confirmed COMPUTED** (`1180`/`2210` reproduced); the exactness sentence is narrowed (R-O3S-1) |
| 4 | `E_{s+q} = E_s` on the periodicity window (Sec. 3.2) | **confirmed COMPUTED** (`4441`/`9704` reproduced); the exactness sentence is narrowed (R-O3S-2) |
| 5 | Independence of `E_s` from `m` (Lemma M-IND, Sec. 3.3) | **confirmed COMPUTED, not proved**; the conditional consequence is not established as written (R-O3S-3) |
| 6 | The quadratic forms for `D_s` against the definitional defect | **confirmed EXACT** (`212144`/`1015216`, recomputed independently) |
| 7 | `E-FORCE` for `rho != 0` | **confirmed OPEN**: no counterexample; the span route is refuted for large `k`, `E-FORCE` is not |
| 8 | `ROT-CLS-(1)` for `q ∤ m`, `h >= 2d` | **confirmed OPEN** (would follow from `E-FORCE`, EFORCE-ROTCLS) |
| 9 | `ROT-CLS-(1)`: `q \| m`, and `q ∤ m` with `h < 2d` | **confirmed PROVED** (imported: ROT-CLS-ZERO, ROT-CLS-11) |
| 10 | `c = 3` | **confirmed NOT STARTED** |
| 11 | O3 / leaves | **confirmed UNCHANGED, O3 OPEN**; no leaf upgraded, milestone 2 not complete |

## 1. Method

- Read the packet note and verifier, the O3 entry of
  [m2-gap-map-506.md](m2-gap-map-506.md), the scope lock, and the `c = 2`
  chain at its repaired scope: the ring packet with its
  [review](x10-o3-ring-506-review.md) (R-O3R-1..6), the eid packet with its
  [review](x10-o3-eid-506-review.md) (R-O3E-1..3), base11 with its
  [review](x10-o3-base11-506-review.md) (R-O3B11-1..3), rotcls5 with its
  [review](x10-o3-rotcls5-506-review.md) (R-O3R5-1..6), rotcls2, and the
  imported statements at their audited scope (`TWO-ARC-CLASS`,
  `C2-FORM`/`C2-DEFECT`, `E-SYSTEM` (R-O3RC2-1), Lemma E-FIX, `G-DIFF-POS`,
  `ROT-CLS-ZERO`, `ROT-CLS-11`, `E-FORCE-0`).
- Re-derived the note's statements and the reduction of Sec. 3.3 by hand.
- Wrote the independent verifier from scratch (tuple words, the direct
  C2-DEFECT formula, evaluation-vector rank) and ran it at the default and
  `--wide --deep` bounds.
- Reran the packet verifier unchanged (default, `--wide --deep`) and
  mutation-tested modified copies in `/tmp/opencode/o3spanaudit/mut` (the
  committed file was never modified).
- Checked every row of the note's verdict table and the scope statements
  against the earlier audits.

## 2. Item 1: the counterexamples and the audited family (PASS)

**Counterexamples.** Recomputing with my own code (tuple words, the direct
defect formula, exact `Fraction` elimination on the `2^q` evaluation
vectors), the four pinned instances give exactly the claimed rank pairs:

| `(q, d, G, k)` | `m = G+d` | `rank{E_s}` | `rank{E_s, cut_A}` | in scope | outside family |
|---|---|---|---|---|---|
| `(6, 6, 31, 28)` | `37` | `6` | `7` | `5m = 185 < 186 = 6L`, `G = L` | `k > 2q` |
| `(6, 6, 31, 29)` | `37` | `4` | `5` | same | `k > 2q` |
| `(4, 4, 21, 19)` | `25` | `3` | `4` | `5m = 125 < 126 = 6L`, `G = L` | `k > 2q` |
| `(6, 6, 33, 31)` | `39` | `4` | `5` | `5m = 195 < 198 = 6L`, `G = L` | `k > 2q` |

Every instance is a legal normal-form instance (binary `p`, `G = L`,
`5m < 6L`, non-orbit `k`: `k mod q != 0` and `(G-k) mod q != 0`), and every
one is outside the audited family (`k > 2q`). The smallest failing `m` found
by my independent scan (`q <= 4`, `D0 <= 2`, all `k`, `L = G`) is `m = 25`,
as the note says. The failures are near `G`: at `(6, 6, 31)` exactly
`k = 28, 29` fail.

**The audited family.** My enumeration of the note's family (`q <= 6`,
`D0 <= 2`, `T in {5D0, 5D0+1}`, every `rho`, every non-orbit `1 <= k <= 2q`,
`L` minimal and `L = G`) gives exactly `504` instances; with `q <= 7`
exactly `912`. In every instance `cut_A` is in the span and some single
`E_s` is a nonzero multiple of `cut_A` (`504/504`, `912/912`), and the exact
rank comparison is also checked for every `q <= 5` instance (`244`).
The `504`/`912` reproduction is exact.

The interior subfamily claim is also exact: in every one of the `504`
instances some proportional witness `E_s = c cut_A`, `c != 0`, has
`s = G (mod q)` inside the interior window, so the note's attribution of the
scan to that subfamily is supported.

## 3. Item 2: the zero-set claim (PASS)

At each of the four counterexamples the common zeros of the `E_s`,
`1 <= s <= L-q-1`, on the binary cube are exactly the two constant words
`0^q` and `1^q` (nothing else), each with `minperiod = 1` and
`cut_A = 0`. So the implication "all `E_s = 0` implies `cut_A = 0`" holds at
these instances and the span failure does not refute `E-FORCE`; it only
kills the linear certificate. The note states exactly this and keeps
`E-FORCE` OPEN. It claims no more: it does not claim the zero-set check
proves `E-FORCE` (it in fact would prove it at these instances, since a
primitive `p` has `minperiod = q >= 2` and is not constant; the note's
weaker reading is not wrong).

## 4. Item 3: the pinned subfamily and `E_{s+q} = E_s` (PASS with repairs R-O3S-1, R-O3S-2)

**Interior window.** My independent scan of the note's family reproduces
the counts exactly: `1180` `(instance,k,s)` identities over `200` instances
at `q <= 5`, `2210` over `380` at `q <= 6`, and in every instance the set of
`s` with `E_s = -cut_A` equals the window `[k, G-k-q]` (`rho != 0`) or
`[q, G-q]` (`rho = 0`) restricted to `s = G (mod q)`. The two pinned
instances are exact: `E_4 = E_7 = E_10 = -cut_A` at `(3,3,16,2)` and
`E_7 = E_13 = E_19 = -cut_A` at `(6,6,31,2)`.

**Periodicity.** `4441` identities at `q <= 5` and `9704` at `q <= 6`,
with the exact range `[k, G-k-2q]` (`rho != 0`) and `[1, G-2q]`
(`rho = 0`) confirmed as set equality in every instance.

Both are labelled **COMPUTED exact, not proved**, which is correct.

**Repair (R-O3S-1).** The note's sentence "Outside the window, at
`s = G (mod q)`, the identity fails" is false in general. At
`(q, d, G, k) = (3, 3, 16, 11)` - a legal instance (`m = 19`, `L = 16`,
`5m = 95 < 96`, `G = L`, non-orbit `k = 11`) - the window
`[k, G-k-q] = [11, 2]` is empty, yet `E_7 = -cut_A` as forms (`7 = G mod 3`).
The exactness is established only inside the scanned family `k <= 2q`.

**Repair (R-O3S-2).** Likewise "exactly on `[k, G-k-2q]`" is family-bound:
at `(3, 3, 16, 8)` the window `[8, 2]` is empty, yet `E_1 = E_4`.

## 5. Item 4: M-IND and the conditional claim (PASS with repair R-O3S-3)

**M-IND.** The statement is labelled **COMPUTED exact; not proved**, which
is correct. I reproduce the pinned `18` comparisons (six `(q,d,k,rho,s)`
families over four admissible `G` each) and a broader independent scan
(`q <= 4`, `D0 in {1,2}`, every non-orbit `k <= 2q`, `s <= 9`, four
consecutive admissible `G`: `2160` comparisons in the audit verifier,
`2280` in an earlier probe), with no failure. Finite evidence only.

**The reduction.** The note's step is: apply G-DIFF-POS at the shifted
instance `G' := s+d` (hypothesis `k <= G'-d = s`, which is the window's
lower bound), then transfer by M-IND. Two steps are missing as written:

1. M-IND is stated only for `G >= s+q+k`. At `G' = s+d` this is
   `k <= d-q`, not the window's `k <= s`. For `d = q` (`D0 = 1`) it fails
   for every `k >= 1`.
2. At the shifted instance G-DIFF-POS gives `E_{G'} = -cut_A`, not
   `E_s = -cut_A`. The identification `E_s = E_{G'}` at `m' = s+2d` is the
   `d`-step periodicity, which is itself only COMPUTED, and its last step
   `E_{G'-q} -> E_{G'}` is never inside the periodicity window
   `[k, G'-k-2q]` for `k >= 1`.

Exact witness: `q = 3`, `d = 3`, `k = 2`, `rho = 1`, `s = 13`
(`s > 4d = 12`, so `m' = 19 > 6d = 18`). Then `G' = 16 < s+q+k = 18`,
`E_13` at `G = 16` differs from `E_13` at the admissible `G = 19`, while
`E_16` at `G = 16` equals `-cut_A` (G-DIFF-POS). The conclusion of the
reduction is true here (`E_13 = -cut_A` at `G = 19`), but the argument as
written does not establish it. This is a gap in the reduction, not a false
conclusion.

## 6. Item 5: consequences (PASS with repairs R-O3S-4, R-O3S-5)

- **E-FORCE-SPAN stays correct.** It is an implication: if `cut_A` is in the
  span of the `E_s` then `E-FORCE` holds. Its proof (a primitive non-orbit
  `p` with all `E_s = 0` has `cut_A = 0`, hence is `k`-invariant and
  `minperiod | gcd(q,k) < q`) does not use that the premise is true. The
  refutation of the premise at some instances makes the theorem vacuous
  there, not false.
- **EFORCE-ROTCLS stays correct.** `E-FORCE` implies `ROT-CLS-(1)` for every
  `h`; `E-FORCE` itself is not refuted (the zero-set check leaves it intact),
  so the implication is unaffected.
- **No merged statement asserted the general span statement as proved or as
  true beyond the computed family.** The merged ring note says "No
  counterexample exists in this range" and "The span statement is **not
  proved**" (correct then and now), and the O3 gap-map entry says "The span
  statement itself is not proved" (still correct).
- **Merged wording needing narrowing (R-O3S-5).**
  [x10-o3-ring-506.md](x10-o3-ring-506.md) Sec. 4.4 ends "the general span
  statement is still open". After this packet it is **false in general**
  (`k` near `G`, exact ranks), and open only in the remaining range. The
  ring note is narrowed on this branch with a dated repair note.

## 7. Item 6: scope (PASS)

- `ROT-CLS-(1)`: PROVED for `q | m` (ROT-CLS-ZERO) and for `q ∤ m` with
  `h < 2d` (ROT-CLS-11); **OPEN** for `q ∤ m` with `h >= 2d`. Exactly as
  stated.
- `c = 3`: not started; no claim about `c >= 3`.
- O3 stays OPEN; no leaf is upgraded; milestone 2 is not claimed complete.
- No claim removed by an earlier audit is reintroduced: `E-SYSTEM` is used
  as unconditional (R-O3RC2-1), `G-DIFF-POS` at its audited scope, and the
  note does not restate R3-RANGE, BAND-BOUND or the fixed-`k` monotonicity.

## 8. Item 7: the verifier (PASS with caveats)

Rerun of [verify_506_x10_o3_span.py](verify_506_x10_o3_span.py) unchanged:

| run | result |
|---|---|
| default | `OK`: A `212144`, B `1180`, C `4441`, D `504`, E `3`, F `7/7`, G `18`, about `48` s |
| `--wide --deep` | `OK`: A `1015216`, B `2210`, C `9704`, D `912`, about `2` min `9` s |

The counts match the note's Sec. 5 exactly. Unlike the ring verifier
(R-O3R-6), every count here is asserted against `PINS` and every block
failure is fatal; the note's description of its verifier is accurate.

**Further mutations** (copies in `/tmp/opencode/o3spanaudit/mut`, the
committed file untouched; `22` applied):

| mutation | result |
|---|---|
| `A` `k` step `2` | caught (count pin) |
| `A` drop the formula-vs-definition assertion | **survived** |
| `A` `build` `z` shifted by one | caught |
| `A` `e` boundary index `<` to `<=` | caught |
| `B` `-cut_A` target sign flipped | caught |
| `B` window always the `rho = 0` one | caught |
| `B` drop the outside-window assertion | **survived** |
| `B` drop the congruence condition | caught (count pin) |
| `B` drop only the window condition | caught (count pin) |
| `C` window always full | caught |
| `C` drop the periodicity assertion | **survived** |
| `D` drop the span assertion | **survived** |
| `D` drop the proportional assertion | **survived** |
| `D` `E_s` range one shorter | **survived** |
| `D` proportional test inverted | caught |
| `E` drop the definitional confirmation | **survived** |
| `E` `E_s` range one shorter | caught (rank pin) |
| `E` weaken the rank pin | caught |
| `F` drop one self-test | caught |
| `F` accept `c = 0` as a witness | **survived** |
| `G` two `G` values per family | caught |
| `G` weaken the admissibility `G >= s+q+k` to `G >= s+q` | **survived** |

So the verifier is not vacuous (the semantic mutations of the core routines
are caught, and range reductions are caught where a count is pinned), but
nine assertion removals survive. The `G` admissibility survival is harmless
for the claim (M-IND holds more broadly in the scanned range) but means the
admissibility hypothesis itself is untested.

## 9. Repairs

- **R-O3S-1** (note Sec. 3.1, verdict row 3). The "outside the window the
  identity fails" sentence is narrowed to the scanned family; exact witness
  `(q,d,G,k) = (3,3,16,11)`, `s = 7`.
- **R-O3S-2** (note Sec. 3.2, verdict row 4). The periodicity exactness is
  narrowed to the scanned family; exact witness `(3,3,16,8)`, `s = 1`.
- **R-O3S-3** (note Sec. 3.3, verdict row 5). The reduction is narrowed: it
  needs `k <= d-q` for M-IND at `G'`, and the `d`-step periodicity at `m'`,
  which is not available from the computed window; witness
  `(q,d,k,rho,s) = (3,3,2,1,13)`.
- **R-O3S-4** (note Sec. 2). The observed failing `G-k` set `{2,3,5}` is
  narrowed to what scans reproduce: `{2,3}` at `L = G` (`q <= 6`) and
  `{2,6}` at the minimal `L` (`q <= 4`); `5` was not reproduced.
- **R-O3S-5** ([x10-o3-ring-506.md](x10-o3-ring-506.md) Sec. 4.4). "The
  general span statement is still open" is narrowed to "false in general for
  `k` near `G` (O3-span packet, 2026-12-18), and open in the remaining
  range".

No theorem, finite count or earlier repair is weakened. The `504`/`912`
family, the counterexamples, the interior/periodicity counts, the pins and
the M-IND comparisons are unchanged.

AUDIT-STATUS: <<item 1 **PASS** (the four counterexamples recomputed independently with exact rational ranks -- `(6,31,28)` is `6 < 7`, `(6,31,29)` `4 < 5`, `(4,21,19)` `3 < 4`, `(6,33,31)` `4 < 5` -- all in scope (`5m < 6L`, `G >= L`, binary `p`, non-orbit `k`) and outside the audited family (`k > 2q`); the `504`/`912` family reproduced exactly with a proportional witness in every instance and exact ranks at `q <= 5` (`244`)); item 2 **PASS** (at every counterexample the common binary zeros of the `E_s` are exactly the two constant words, with `minperiod = 1` and `cut_A = 0`, so the span failure does not refute `E-FORCE`; the note claims no more); item 3 **PASS with repairs** R-O3S-1, R-O3S-2 (the counts `1180`/`2210` and `4441`/`9704` and the set equality inside the family are reproduced independently, the pins `E_4 = E_7 = E_10 = -cut_A` and `E_7 = E_13 = E_19 = -cut_A` are exact, and both are labelled COMPUTED not proved; but the exactness sentences are family-bound: at `(3,3,16,11)` the window is empty yet `E_7 = -cut_A`, and at `(3,3,16,8)` the window is empty yet `E_1 = E_4`); item 4 **PASS with repair** R-O3S-3 (M-IND is labelled unproved and is reproduced on the pinned `18` comparisons and in a broader `2160`-comparison scan; but the reduction has a gap -- M-IND at the shifted instance `G' = s+d` needs `k <= d-q`, and `E_s(m') = E_{G'}(m')` needs a `d`-step periodicity at `m'` whose last step is never in the computed window; witness `(q,d,k,rho,s) = (3,3,2,1,13)`: `G' = 16 < s+q+k = 18`, `E_13` differs at `G = 16` and `G = 19`, while `E_16(16) = -cut_A`); item 5 **PASS with repairs** R-O3S-4, R-O3S-5 (E-FORCE-SPAN and EFORCE-ROTCLS are valid implications unaffected by the refuted premise; the observed `G-k` set `{2,3,5}` is not reproduced -- my scans give `{2,3}` at `L = G` and `{2,6}` at the minimal `L`; the merged ring wording "the general span statement is still open" is narrowed); item 6 **PASS** (`ROT-CLS-(1)` PROVED for `q | m` and `q ∤ m` with `h < 2d`, OPEN for `q ∤ m` with `h >= 2d`; `c = 3` not started; O3 stays OPEN; no leaf upgraded; milestone 2 not complete; no repaired claim reintroduced); item 7 **PASS with caveats** (packet verifier rerun: default `212144`/`OK`, `--wide --deep` `1015216`/`OK`, counts matching the note; `22` further mutations, `13` caught including the semantic ones, `9` survived: A check, B outside-window, C check, D span, D proportional, D range, E definitional, G admissibility, F zero-witness); `O3` stays **OPEN**>>

## 10. Ledger

**Question.** Is `x10-o3-span-506.md` correct: are the span counterexamples exact and in scope, is the audited `504`/`912` family reproduced, is the zero-set reading of `E-FORCE` right, are the interior/periodicity windows computed exactly and labelled as such, is the M-IND reduction valid, do E-FORCE-SPAN and EFORCE-ROTCLS stay correct, is the scope exact, and does the verifier test the stated claims?

**Result.** Yes, with five repairs. The counterexamples are exact (`6 < 7`, `4 < 5`, `3 < 4`, `4 < 5`) and in scope; the `504`/`912` family is reproduced exactly; the zero-set claim holds and does not refute `E-FORCE`; the interior and periodicity counts are exact (`1180`/`2210`, `4441`/`9704`) but their exactness is family-bound; M-IND is unproved and reproduced, but the reduction to the interior identity has a gap; `E-FORCE` for `rho != 0` and `ROT-CLS-(1)` for `h >= 2d` stay OPEN.

**Epistemic class.** Independent audit by a different agent with a
from-scratch exact verifier; exact finite computations complete only for the
stated ranges; no new analytical proof claimed.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; binary alphabet;
`5m < 6L` and `G >= L` in the two-arc sections; exact arithmetic; `p`
ranges over every binary `q`-periodic word.

**Evidence.** [verify_506_x10_o3_span_audit.py](verify_506_x10_o3_span_audit.py)
(default `OK` about `43` s, `--wide --deep` about `2` min `51` s, `16.4` MB
peak, no code shared with the packet verifier), the packet verifier rerun
(default and `--wide --deep`), and the mutation table of Sec. 8.

**Failed approaches.** (i) Assuming the note's exactness sentences are
global: they are family-bound, and the first out-of-family instance
`(3,3,16,11)` (interior) / `(3,3,16,8)` (periodicity) shows extra holds.
(ii) Reading the M-IND reduction as a proof modulo M-IND: the shifted
instance is not in M-IND's range for `k > d-q`, and the `d`-step
periodicity is not available. (iii) My first fast defect computation was
wrong at the wrap-around (`m` not a multiple of `q`); the audit verifier
uses explicit modular indexing.

**Recommended next packet.** (i) Strengthen M-IND into a directly provable
`m`-independence at the shifted instance (`G' = s+d`), or find a different
route from G-DIFF-POS to the interior identity. (ii) For the `k` near `G`
range, where the span fails, prove the zero-set implication directly (a
Positivstellensatz or a combinatorial zero-set argument on the binary cube)
to settle `E-FORCE` for `rho != 0`. (iii) Only then `c = 3`.

**Branch and commit.** `research/506-s50-o3spanaudit-20261218`, based on the
packet branch `a9c1552a` with `origin/optimal-noisy` merged; this review, the
audit verifier, the repaired note and the O3 gap-map `AUDIT-STATUS` are
committed there (signed commit, `Co-authored-by` per AGENTS.md).

Overall for merge into `optimal-noisy`: **PASS with repairs R-O3S-1 to R-O3S-5 (applied on this audit branch); O3 stays OPEN.**
