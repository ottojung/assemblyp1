# Independent audit of `x10-o3-ring-506.md` (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit, 2026-12-18, PASS with repairs R-O3R-1 to
R-O3R-6.** The audited packet is [x10-o3-ring-506.md](x10-o3-ring-506.md)
(branch `research/506-s50-o3ring-20261218`, tip `c5e6a510`), with its
verifier [verify_506_x10_o3_ring.py](verify_506_x10_o3_ring.py) and the O3
gap-map update. This review was written on branch
`research/506-s50-o3ringaudit-20261218`, based on the packet branch with
`origin/optimal-noisy` merged. Issue #506, milestone 2, under the scope lock
in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). **O3
stays OPEN; no leaf is upgraded; milestone 2 is not complete.**

The independent verifier is
[verify_506_x10_o3_ring_audit.py](verify_506_x10_o3_ring_audit.py), written
from scratch for this audit with no code shared with the packet verifier:
words are plain Python lists (never bitmask words), the defect is the
definitional circular `n_11` difference on `S = w + v + z` and `T = w + w`,
the ring form uses an independent Laurent dictionary implementation, and the
span of the `E_s` is decided on *evaluation vectors* over every binary
`q`-periodic `p` (a different method from the packet's symbolic matrix
rank). Standard library only, exact integers and `Fraction`, no randomness,
no floating point in any decision. Default run: `OK`, about `22` s;
`--wide`: `OK`, about `34` s; `--deep`: `OK`, about `1.5` min; `--mutate`:
`9/9` statement-level self-tests caught, `OK`. Peak memory `15` MB
(measured), far below `1.5 GB`.

## 0. Verdicts

| # | Item (packet) | Verdict |
|---|---|---|
| 1 | Sec. 2: E-ID extended exactly to `m <= 30`; the binarity-not-rotation boundary; independent recomputation of the range (at least `m <= 24`) and the anagram failed-approach diagnosis | **PASS with repairs** R-O3R-1, R-O3R-2: the `m <= 30` count is reproduced exactly and extended to `m <= 32`; the boundary and the finite-word-period diagnosis are correct; Block B1's claimed range is not what it checks |
| 2 | Lemma CUT-JQ and Lemma CUT-A-KERNEL (Sec. 4.1-4.2), line by line | **PASS**: both proofs are correct; CUT-JQ independently checked (`5852` forms) |
| 3 | Theorem E-FORCE-SPAN (Sec. 4.3): the span statement really implies E-FORCE for `rho != 0` | **PASS**: the proof is valid at the stated scope |
| 4 | The span statement (Sec. 4.4), `504` instances; independent recomputation of `q <= 5` and the `E_2 = cut_A/2` pin; computed-not-proved label; the false identities with exact counterexamples | **PASS with repairs** R-O3R-4, R-O3R-5: `504` instances reproduced (and `912` at `q <= 7`), both pins exact, correctly labelled COMPUTED; the two false identities are correctly reported false but the note gave no exact counterexamples |
| 5 | Theorem EFORCE-ROTCLS (Sec. 5.1), line by line; imports at their audited scope; the exact `ROT-CLS-(1)` status split | **PASS with repair** R-O3R-3: the implication is valid; the E-SYSTEM side condition is checked and stated |
| 6 | Scope: O3 OPEN, `c = 3` not started, no leaf upgraded, milestone 2 not claimed complete, no repaired claim reintroduced, no merged theorem contradicted | **PASS** |
| 7 | The verifier: rerun (default, `--wide`, `--mutate`); checks at the stated strength and non-vacuous (further and statement-level mutations) | **PASS with repair** R-O3R-6: all runs `OK` and the counts match; but a Block A E-ID failure does not fail the run, and several range reductions survive |

The note's own 17-row verdict table, row by row:

| # | Note's row | Audit |
|---|---|---|
| 1 | `E-ID` for `rho = 0` (Lemma E-RHO0) | **confirmed** (imported, audited) |
| 2 | Ring form exactly equivalent to `E-ID` | **confirmed** (43 coefficient identities reproduced; the equivalence is term by term and does not assume E-ID) |
| 3 | `E-ID` for `rho != 0`, every in-scope instance `m <= 30` | **confirmed** for nonzero `u` (R-O3R-2): `183310` checks reproduced; audit extended to `m <= 32` |
| 4 | `E-ID` for every binary anagram `z` of `P`, `m <= 16` | **confirmed as a statement**; the packet verifier checks only `13 <= m <= 16`, `L = G`, nonzero `u` (R-O3R-1); the audit covers every in-scope instance `m <= 16` |
| 5 | `E-ID` for a non-binary gap word `e'` | **confirmed FALSE** (witness reproduced: true shift `0`, e-only RHS `-2`) |
| 6 | Lemma CUT-JQ | **confirmed** (proof re-derived; `5852` independent checks) |
| 7 | Lemma CUT-A-KERNEL | **confirmed** (proof re-derived) |
| 8 | Theorem E-FORCE-SPAN | **confirmed** (proof re-derived) |
| 9 | The span statement, exact scan | **confirmed COMPUTED** for `504` instances (and `912` at `q <= 7`); not proved |
| 10 | Some `E_s = c cut_A`, `c != 0` | **confirmed COMPUTED** for the same `504` (and `912`) instances |
| 11 | `E-FORCE` for `rho = 0` | **confirmed** (imported, audited) |
| 12 | `E-FORCE` for `rho != 0` | **confirmed OPEN**; no counterexample, reduced to the span statement |
| 13 | Theorem EFORCE-ROTCLS | **confirmed** (proof re-derived; R-O3R-3) |
| 14 | `ROT-CLS-(1)`: `q \| m`, and `q ∤ m` with `h < 2d` | **confirmed** at the audited scopes of ROT-CLS-ZERO and ROT-CLS-11 |
| 15 | `ROT-CLS-(1)`: `q ∤ m`, `h >= 2d` | **confirmed OPEN** |
| 16 | `c = 3` | **confirmed NOT STARTED** |
| 17 | O3 / leaves | **confirmed UNCHANGED, O3 OPEN**; no leaf upgraded, milestone 2 not complete |

AUDIT-STATUS: <<item 1 **PASS with repairs** R-O3R-1, R-O3R-2 (E-ID reproduced exactly with an independent list-based definitional verifier: `183310` checks over nonzero `u` at `m <= 30` -- the packet's count -- and `240966` including `u = 0`, plus `406744` at `m <= 32`; the audited `m <= 22` count `39152` is reproduced; the non-binary witness is `(0,-2)` exactly; the finite-word-period diagnosis is correct: `010` has finite period `2` but infinite period `3`, E-ID fails at `s = 0` with `q = 2` and holds with `q = 3`; but Block B1 only covers `13 <= m <= 16`, `L = G`, `u != 0`, so "the complete range `m <= 16`" is not what the verifier checks -- the audit covers every in-scope instance `m <= 16` (`960` anagram checks over `38` instances, no failure) and E-ID holds for every binary `z` at `m <= 13` (`32640` forms), so the anagram hypothesis is not needed); item 2 **PASS** (CUT-JQ re-derived: `cut_T = 2 sum_{t<m} |w_t - w_{t+s mod m}| = 2jQ(rho)` since `q | s` and `m = rho (mod q)`, and `cut_S` splits into `0 + Y_1 + cross_1 + cross_2`; CUT-A-KERNEL is the square sum with `minperiod | gcd(q,k)`; CUT-JQ independently checked for every `u` including `0`, `m <= 16`: `5852` forms); item 3 **PASS** (E-FORCE-SPAN is valid: the span identity at a primitive non-orbit `p` with all `E_s = 0` gives `cut_A(p) = 0`, hence `p` is `k`-invariant and `minperiod(p) | gcd(q,k) < q` because `q` does not divide `k`); item 4 **PASS with repairs** R-O3R-4, R-O3R-5 (`504` instances reproduced independently by exact elimination on evaluation vectors over all binary `p`, not symbolic matrices: `cut_A` in the span `504/504` and some single `E_s = c cut_A`, `c != 0`, `504/504`; the pins `E_2 = cut_A/2` at `q = 3`, `d = 3`, `G = 16`, `k = 2` and `E_3 = cut_A/2` at `q = 6`, `d = 6`, `G = 31`, `k = 2` are exact; `--deep` extends to `912` instances at `q <= 7` with the same result; the span statement is labelled COMPUTED, not proved; `D_{jq} = -j cut_A` and `E_{jq} = -cut_A` are correctly reported false, but no exact counterexample was given -- the audit's: at `q = 2`, `d = 2`, `G = 11`, `rho = 1`, `k = 1`, `p = 10`, `D_2 = 1 != -2 = -cut_A` and `E_2 = 2 != -2 = -cut_A`, while at `rho = 0` both hold); item 5 **PASS with repair** R-O3R-3 (EFORCE-ROTCLS is valid: lag-validity plus E-SYSTEM gives `E_s = 0` for `1 <= s <= L-q-1`, contradicting E-FORCE at primitive `p` and non-orbit `k`; the E-SYSTEM side condition `L-q-1 >= 1` is automatic since `q < m/6` and `L > 5m/6` give `L-q-1 > 2m/3-1 >= 1`; `ROT-CLS-(1)` is proved for `q | m` (ROT-CLS-ZERO) and `q` not dividing `m` with `h < 2d` (ROT-CLS-11), open for `q` not dividing `m` with `h >= 2d`, exactly as stated); item 6 **PASS** (O3 stays OPEN, `c = 3` not started, no leaf upgraded, milestone 2 not claimed complete, no repaired claim reintroduced, no merged theorem contradicted); item 7 **PASS with repair** R-O3R-6 (packet verifier rerun: default `15192`/`OK`, `--wide` `183310`/`OK`, `--mutate` `6/6`/`OK`; the counts match the note; but the claim that every block asserts its form count is false and a Block A E-ID failure is non-fatal -- flipping the `Delta` sign makes Block A print "caught at (13, 11, 2, 1, 1)" and the run still prints `OK` with exit `0`; surviving mutations: span range `q <= 5`, Block H `m <= 12`, B1 `m <= 14`, one `s` less in `eid_check`, dropping a ring pin, Block E accepting `c = 0`, weakening the Block F pin, dropping the span assertion, and the `m = 6d` boundary; the `in_span`-always-true mutation is caught only by `--mutate`); `O3` stays **OPEN**>>

## 1. Method

- Read the packet note and verifier, the O3 entry of
  [m2-gap-map-506.md](m2-gap-map-506.md), the scope lock, and the `c = 2`
  chain at its repaired scope: the E-ID packet with its
  [review](x10-o3-eid-506-review.md) (R-O3E-1..3), base11 with its
  [review](x10-o3-base11-506-review.md) (R-O3B11-1..3), rotcls2 and rotcls5,
  and the imported statements at their audited scope (`TWO-ARC-CLASS`,
  `C2-FORM`/`C2-DEFECT`, `E-SYSTEM` (R-O3RC2-1), `SLIP-ZERO`,
  `ROT-CLS-ZERO`, Lemma E-FIX, `G-DIFF-POS`, `RED`, `MID-CLOSED`,
  `BASE-11`, `MID-CLOSED-U`, `ROT-CLS-11`, `POS-CORR`, `E-RHO0`,
  `E-FORCE-0`).
- Re-derived every proof line of the note by hand: CUT-JQ, CUT-A-KERNEL,
  E-FORCE-SPAN, EFORCE-ROTCLS, the ring-form equivalence and the E-ID
  statement.
- Wrote the independent verifier from scratch (different primitives and a
  different method for the span) and ran it at the default, `--wide`,
  `--deep` and `--mutate` bounds.
- Reran the packet verifier unchanged (default, `--wide`, `--mutate`) and
  mutation-tested modified copies in `/tmp/opencode/o3ringaudit/mut` (the
  committed file was never modified).
- Checked every row of the note's verdict table and the scope statements
  against the earlier audits.

## 2. Item 1: the E-ID range and the binarity boundary

**Range (R-O3R-2).** The packet's Block A reports `15192` checks at
`m <= 20` and `183310` at `m <= 30`. My independent list-based verifier
reproduces both exactly for nonzero `u`: `15192` and `183310` (over
`11052` `(instance,k)` pairs at `m <= 30`). Including `u = 0`, which the
packet's `umask` loop skips, gives `23138` and `240966`; `u = 0` is trivial
(`e = 0`, `Delta = 0`, `D = 0`). The audited E-ID count at `m <= 22` was
`39152` including `u = 0`; my `m <= 22` count is exactly `39152`, so the
ranges agree. I extended the scan to `m <= 32` (`406744` checks including
`u = 0`, `323513` nonzero-`u`): no failure. Finite evidence only.

**Boundary (B2/B3).** The non-binary gap word `e' = (-1,0,1,0,...)` at
`m = 13`, `L = 11`, `d = 2`, `u = 10`, `k = 3`, `s = 0` reproduces exactly:
the true `q`-shift is `0` and the `e`-only right side is `-2`, while
`sum e' = 0`. So a proof cannot use only `sum e_t = 0`. The pinned
non-rotation anagram at `m = 19`, `L = 16`, `d = 3`, `u = 010` satisfies
E-ID.

**Binarity, not anagram.** E-ID is an identity about the gap word
`b = Delta ++ e`; the step `b_j = Delta_j` for `j < d` uses only
`(v z)_j = w_{G+j}`, and `b_j = e_{j-d}` for `j >= d` uses `q | d`. So the
anagram property is not used by the algebra. I checked every binary `z`
(not only anagrams) at `m <= 13`: `32640` forms, no failure. The note's
"binarity, not rotation" reading is therefore right, and the anagram
hypothesis can be weakened to binarity in the checked range.

**The anagram failed approach.** The note says its first probe used a
finite-word `minperiod` (`010` has finite period `2`) and reported a false
E-ID failure. I reproduce the diagnosis: `finite_period(010) = 2` while
`inf_period(010, 3) = 3`; with `q = 2` E-ID fails at `s = 0` at the pinned
anagram, and with the divisor-correct `q = 3` it holds (B3). Correct.

**B1 coverage (R-O3R-1).** The packet's Block B1 loops `m` in `[13,16]`,
admits `L > G` (outside the normal form's `G >= L`) and skips `u = 0`; it is
not "the complete range `m <= 16`". My scan over every in-scope instance
with `m <= 16`, every `L` and every `u` (including `0`) gives `960` anagram
checks over `38` instances (`922` non-rotations), no failure. The
mathematical sentence is true; the evidence claim is narrowed.

## 3. Item 2: Lemma CUT-JQ and Lemma CUT-A-KERNEL

**CUT-JQ.** `2D_s = cut_T(s) - cut_S(s)` because `|S| = |T|` (`v z` is a
permutation of `w`) and `sum_t |x_t - x_{t+s}| = 2|X| - 2 n_11(X,s)`.
`cut_T(s) = 2 sum_{t<m} |w_t - w_{t+s mod m}|`; for `t < m-s` both terms are
equal (`q | s`), and for the last `s = jq` positions the difference is
`|p_{t-rho} - p_t|`, which sums to `j Q(rho)` over `j` full periods. The four
blocks of the `2m`-circular `cut_S` are `0`, `cross_1`, `Y_1`, `cross_2` in
the order `[0,m-s)`, `[m-s,m)`, `[m,2m-s)`, `[2m-s,2m)`. Hence
`2D = 2jQ - Y_1 - cross_1 - cross_2`. Every index is in range for `s < m`;
the proof is correct. My verifier checks it against the definitional defect
for every `u` including `0`, every `k` and every admissible `j` at
`m <= 16`: `5852` forms, no failure (the packet's `3253` is the same scan
over nonzero `u`).

**CUT-A-KERNEL.** Each summand is a square, so the sum vanishes iff
`p_c = p_{c+k}` for every `c`, i.e. `k` is a period of `p`; since `q` is also
a period and the periods of a periodic infinite word are closed under gcd,
`minperiod(p) | gcd(q,k)`. Correct.

## 4. Item 3: Theorem E-FORCE-SPAN

The proof is valid. If `cut_A = sum_{s=1}^{L-q-1} alpha_s E_s` as quadratic
forms and `p` is primitive with all `E_s(p) = 0`, then `cut_A(p) = 0`; by
CUT-A-KERNEL `p` is `k`-invariant, so `minperiod(p) | gcd(q,k) < q` because
`q ∤ k` (non-orbit), contradicting primitivity. The theorem is per-instance
and conditional on the span identity; it does not assert that the span
identity holds. For `rho != 0` it is the relevant case; for `rho = 0` the
conclusion is already E-FORCE-0. No step needs `q ∤ (G-k)`; that stronger
non-orbit condition is only part of the target's definition.

## 5. Item 4: the span statement

**Enumeration.** My enumeration from the note's description (`q <= 6`,
`D0 <= 2`, `T in {5D0,5D0+1}`, every `rho`, every non-orbit `1 <= k <= 2q`,
`L` minimal and `L = G`) gives exactly `504` cases (`q = 2: 4`, `3: 24`,
`4: 68`, `5: 148`, `6: 260`).

**Independent method.** For every case and every binary `p` I compute `D_s`
from the definitional `S = w + v + rot_k(P)`, `T = w + w` (no symbolic form
manipulation), then decide the span of the value vectors by exact rational
elimination. This is equivalent to the form-space statement: a quadratic
form vanishing on all `{0,1}^q` is zero. Results: `cut_A` is in the span for
`504/504`, and some single `E_s` is a nonzero multiple of `cut_A` for
`504/504`. The pins are exact: at `q = 3`, `d = 3`, `G = 16`, `k = 2`,
`s = 2`: `E_2 = cut_A/2`; at `q = 6`, `d = 6`, `G = 31`, `k = 2`, `s = 3`:
`E_3 = cut_A/2`. With `--deep` (`q <= 7`) there are `912` cases, again all in
the span and all with a proportional witness. The note labels the span
statement COMPUTED, not proved; that label is correct.

**A consequence the note does not state.** Since the span certificate is an
exact identity of forms and the range `1..L-q-1` only grows with `L`,
E-FORCE-SPAN plus the certificate yields E-FORCE for every admissible `L`
at each scanned `(q, D0, T, rho, k)` (an exact finite statement, not the
general theorem). The note's ledger keeps E-FORCE in the OPEN row, which is
still correct in general; R-O3R-4 narrows the remark that the span
statement is "independent of `u`, `L`".

**The false identities (R-O3R-5).** The note reports `D_{jq} = -j cut_A` and
`E_{jq} = -cut_A` false without an exact counterexample. Mine: at `q = 2`,
`d = 2`, `G = 11` (`T = 5D0`), `rho = 1`, `k = 1`, `p = 10`,
`D_2 = 1 != -2 = -cut_A` and `E_2 = D_4 - D_2 = 2 != -2 = -cut_A`; at the
pin `q = 3`, `d = 3`, `G = 16`, `k = 2`, `E_2 = cut_A/2 != -cut_A`. At
`rho = 0` both are true for every `j` (`E_{jq} = -sum_c e_c e_{c+jq} =
-cut_A`, E-RHO0), which is the subfamily the note refers to.

## 6. Item 5: Theorem EFORCE-ROTCLS and the ROT-CLS-(1) status

The implication is valid. If `rot_k(P)` is lag-valid and `k` is a non-orbit,
E-SYSTEM gives `E_s = 0` for `1 <= s <= L-q-1`; at primitive `p = u^infty`
and non-orbit `k`, E-FORCE says not all of those vanish, a contradiction.
So some lag `1 <= s < L` has `D_s != 0`.

R-O3R-3: the proof does not check E-SYSTEM's side condition `L-q-1 >= 1`.
It is automatic: `q <= d <= h = m-L` and `5m < 6L` give `q < m/6` and
`L > 5m/6`, hence `L-q-1 > 2m/3-1 >= 1` for `m >= 7`. The repaired note
records this. The proof uses only `q ∤ k`; "non-orbit" is the same
both-divisibility notion as in `ROT-CLS-(1)`.

**The status split is exactly as stated.** `ROT-CLS-(1)` is PROVED for
`q | m` (ROT-CLS-ZERO) and for `q ∤ m` with `h < 2d` (Corollary ROT-CLS-11),
and OPEN for `q ∤ m` with `h >= 2d`. Small independent checks: at `m <= 20`
there are `66` `h < 2d` non-orbit forms at `s0 = G-d`, none with
`D_{s0} = 0` (ROT-CLS-11 not contradicted), no lag-valid non-orbit rotation
in the `h >= 2d` range, and no lag-valid non-orbit rotation at `rho = 0`
(ROT-CLS-ZERO not contradicted). Sec. 5.2's route observation (`s0 >= L`,
the E-system cannot step back) is arithmetically correct and is labelled a
route observation, per R-O3E-3.

## 7. Item 6: scope

- O3 stays OPEN; no leaf is upgraded; milestone 2 is not claimed complete.
- `c = 3` is not started; no claim about `c >= 3` is made.
- No claim removed by an earlier audit is reintroduced: E-SYSTEM is used as
  unconditional (R-O3RC2-1); R3-RANGE, the BAND-BOUND proof step and the
  fixed-`k` monotonicity are not restated; the E-scan counts are attributed
  to `rho != 0` with the audited split; the route discussion is not a
  necessity claim.
- No merged theorem is contradicted: E-FORCE-0 is consistent with
  ROT-CLS-ZERO, and `h < 2d` is the audited Corollary ROT-CLS-11.
- The claim "E-FORCE implies ROT-CLS-(1) for every h" is conditional and does
  not contradict the merged statement that `h >= 2d` is OPEN.

## 8. Item 7: the verifier

Rerun of [verify_506_x10_o3_ring.py](verify_506_x10_o3_ring.py) unchanged:

| run | result |
|---|---|
| default | `OK`, `15192` E-ID checks, about `30` s |
| `--mutate` | `OK`, `6/6` mutations caught, about `42` s |
| `--wide` | `OK`, `183310` E-ID checks, about `48` s |

The counts match the note's Sec. 7 (A `15192`/`183310`, B1 `1860`, C `43`,
D `504`, E `504`, F `72`, H `3253`). Peak memory is `15` MB, matching the
note's `16` MB. The times are slightly above the note's (`26`/`36`/`44` s),
a load difference on the shared host.

**Statement-level mutations** (copies in `/tmp/opencode/o3ringaudit/mut`,
the committed file untouched):

| mutation | result |
|---|---|
| span enumeration reduced to `q <= 5` | **not caught** (no count asserted) |
| Block H reduced to `m <= 12` | **not caught** |
| B1 reduced to `m <= 14` | **not caught** |
| one `s` less in `eid_check` | **not caught** (Block A's count is not asserted; its failures are not fatal) |
| `Delta` sign flipped in `eid_check` | **detected but not fatal**: Block A prints `caught at (13, 11, 2, 1, 1)` and the run still prints `OK`, exit `0` |
| span assertion dropped (`if False`) | **not caught** |
| Block F pin weakened to `is None` | **not caught** |
| Block E accepts `c = 0` | **not caught** |
| the `m = 6d` boundary admitted | **not caught** |
| one ring pin dropped | **not caught** |
| `in_span` always true | not caught by default; **caught by `--mutate`** (the `wrong cut target` self-test) |
| CUT-JQ sign flipped | caught (Block H assertion, `(13, 11, 2, 1, 0)` at `j = 1`) |
| B2 expected value changed | caught |

So the verifier is not vacuous for its asserted blocks, but the note's
sentence that every block asserts its form count (and hence that a reduced
range fails the run) is false, and the central E-ID block in particular can
report a failure without failing the run (R-O3R-6). My audit verifier
asserts its counts and treats every failure as fatal.

## 9. Repairs

- **R-O3R-1** (note Sec. 2.3, Sec. 7, verdict row 4). Block B1 covers only
  `13 <= m <= 16`, `L = G` and nonzero `u`, and admits `L > G`; it is not
  "the complete range `m <= 16`". The sentence is narrowed to what it
  checks; the audit verifier covers every in-scope instance with `m <= 16`
  and finds no failure.
- **R-O3R-2** (note Sec. 2.2, Sec. 7, ledger). The E-ID counts `15192` and
  `183310` are over nonzero `u` (the verifier's `umask` starts at `1`);
  including `u = 0` gives `23138` and `240966`. "Every `u`" is narrowed; the
  `u = 0` case is trivial and is checked by the audit verifier.
- **R-O3R-3** (note Sec. 5.1). The EFORCE-ROTCLS proof now records that
  E-SYSTEM's side condition `L-q-1 >= 1` is automatic in the regime, and
  that non-orbit is the `ROT-CLS-(1)` notion (the proof only uses `q ∤ k`).
- **R-O3R-4** (note Sec. 4.4). "Independent of `u`, `L`" is narrowed: the
  `E_s` are forms in `p` alone (independent of `u` and the read model), but
  the span statement depends on `L` through its range.
- **R-O3R-5** (note Failed approaches (ii), (iii)). Exact counterexamples
  are added for `D_{jq} = -j cut_A` and `E_{jq} = -cut_A`, and the true
  `rho = 0` subfamily is identified.
- **R-O3R-6** (note Sec. 7). The sentence "every block asserts its exact
  form count, so a silently reduced range fails the run" is replaced by an
  accurate description: the counts are printed, not all asserted, and a
  Block A E-ID failure is non-fatal.

No theorem, finite count or earlier repair is weakened. The E-ID `m <= 30`
count, the `504` span instances, the pins and the verdicts are unchanged.

## 10. Ledger

**Question.** Is `x10-o3-ring-506.md` correct: is E-ID extended exactly to
`m <= 30` and is the binarity boundary right, are CUT-JQ, CUT-A-KERNEL,
E-FORCE-SPAN and EFORCE-ROTCLS proved, is the span statement exactly
computed and the false-identity report right, is the `ROT-CLS-(1)` status
split exact, and does the verifier test the stated claims?

**Result.** Yes, with six repairs. E-ID is independently reproduced to
`m <= 30` (nonzero `u`) and extended to `m <= 32`; the boundary and the
finite-word-period diagnosis are correct; CUT-JQ, CUT-A-KERNEL,
E-FORCE-SPAN and EFORCE-ROTCLS are correct; the `504` span instances are
reproduced exactly (and `912` at `q <= 7`) with both pins exact; the two
false identities are correctly reported false and now have exact
counterexamples; `ROT-CLS-(1)` is proved for `q | m` and `q ∤ m`, `h < 2d`
and open for `q ∤ m`, `h >= 2d`; the verifier's Block A failure is
non-fatal and several range reductions survive. **O3 stays OPEN; no leaf
upgraded; milestone 2 not complete.**

**Epistemic class.** Independent audit by a different agent with a
from-scratch exact verifier; analytical re-derivation of every proof line;
exact finite computations complete only for the stated ranges.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; binary alphabet;
`5m < 6L` and `G >= L` in the two-arc sections; exact arithmetic; `p`
ranges over every binary `q`-periodic word.

**Evidence.**
[verify_506_x10_o3_ring_audit.py](verify_506_x10_o3_ring_audit.py) (default
`OK` about `22` s, `--wide` about `31` s, `--deep` about `2` min,
`--mutate` `9/9`, `15` MB peak, no code shared with the packet verifier),
the packet verifier rerun (default, `--wide`, `--mutate`), and the mutation
table of Sec. 8.

**Failed approaches.** (i) Treating the packet's B1 loop as the complete
in-scope range: it is not (it starts at `m = 13`, takes `L = G` only and
admits `L > G`); the independent full-range scan is the honest check.
(ii) Expecting a range reduction of the packet verifier to be caught: the
counts are printed but not asserted, and Block A's failure marker does not
stop `main`.

**Recommended next packet.** (i) Prove the span statement of Sec. 4.3 (the
`E_s = c cut_A` subfamily is the natural start): this would prove E-FORCE
for `rho != 0` and hence `ROT-CLS-(1)` for every `h`. (ii) Alternatively
prove E-ID for binary `z` via the ring form and redo the E-FORCE-0 Fourier
argument with the slip boundary. (iii) Only then `c = 3`.

**Branch and commit.** `research/506-s50-o3ringaudit-20261218`, based on
the packet branch `c5e6a510` with `origin/optimal-noisy` merged; this
review, the audit verifier, the repaired note and the O3 gap-map
`AUDIT-STATUS` are committed there (signed commit, `Co-authored-by` per
AGENTS.md).

Overall for merge into `optimal-noisy`: **PASS with repairs R-O3R-1 to R-O3R-6 (applied on this audit branch); O3 stays OPEN.**
