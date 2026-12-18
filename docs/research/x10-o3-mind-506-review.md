# Independent audit of `x10-o3-mind-506.md` (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit, 2026-12-18, PASS with repairs R-O3M-1 to
R-O3M-3.** The audited packet is [x10-o3-mind-506.md](x10-o3-mind-506.md)
(branch `research/506-s50-o3mind-20261218`, tip `99c2e289`), with its
verifier [verify_506_x10_o3_mind.py](verify_506_x10_o3_mind.py) and the O3
gap-map update. This review was written on branch
`research/506-s50-o3mindaudit-20261218`, based on the packet branch with
`origin/optimal-noisy` merged. Issue #506, milestone 2, under the scope lock
in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). **O3
stays OPEN; no leaf is upgraded; milestone 2 is not complete.**

The independent verifier is
[verify_506_x10_o3_mind_audit.py](verify_506_x10_o3_mind_audit.py), written
from scratch for this audit with no code shared with the packet verifier:
the defect is evaluated definitionally from the `2m`-circular pair counts
`n_11(S,s) - n_11(T,s)` with `S = w + v + rot_k(P)`, `T = w + w` (the packet
uses the `C2-DEFECT` expansion throughout), the `E_s` are represented as
exact multilinear polynomials in `p_0..p_{q-1}` modulo `p_i^2 - p_i` (so
"for every binary `p`" is decided by exact coefficient equality, not by
sampling), and the certificate systems are solved by an independent exact
RREF. Standard library only, exact integers and `Fraction`, no randomness,
no floating point in any decision. Default run: `OK`, about `100` s;
`--deep`: `OK`, about `6` min; peak memory `26` MB (measured), far below
`1.5 GB`.

## 0. Verdicts

| # | Item (packet) | Verdict |
|---|---|---|
| 1 | Row 1: `G-DIFF-POS` at its exact audited reading, imported audited and re-checked | **PASS** (the reading is the audited one; `26852` default / `67424` deep comparisons reproduced, no failure) |
| 2 | Row 2: the same-instance form `D_{G+q} - D_G = -cut_A` refuted; an additional gap, no audited statement contradicted | **PASS with repair** R-O3M-1 (the direct certificate reproduces; the shifted tally `364/765` does not count the stated claim -- corrected `55/121`, `55/55` on the reduction's slice) |
| 3 | Row 3: `M-IND` stays OPEN; no in-scope failure, failures only outside `G >= s+q+k` | **PASS** (`30745`/`13349` default and `54755`/`25887` deep reproduced; every in-scope check is in the E-system range) |
| 4 | Row 4: Lemma INSERT proved, checked line by line and exactly | **PASS** (proof re-derived; `4780`/`38260` reproduced) |
| 5 | Row 5: the bridge is NOT CLOSED; `R-O3S-3` stays in force | **PASS** (the note claims no closure) |
| 6 | Rows 6-8: the criterion, the strong containment refuted, `rho = 0` kept distinct, `CUT-A-KERNEL` not contradicted | **PASS** (counterexample re-checked definitionally; no `rho = 0` violation; `cut_A = 0` iff `k`-invariant verified) |
| 7 | Rows 9-12: no primitive zero, `IDEAL-FORCE`, the degree-2 certificates, the impossibility, `E-FORCE` for `rho != 0` OPEN | **PASS** (scan reproduced; certificates re-solved independently with the same canonical coefficients; the impossibility is complete at any degree) |
| 8 | Rows 13-14 and scope: the `ROT-CLS-(1)` split, `c = 3` not started, O3 OPEN, no leaf upgraded, milestone 2 not complete, no removed claim reintroduced, no new axiom/sorry/admit, `eps = 1/20` | **PASS** |
| 9 | The verifier: rerun default and `--deep`; strength, vacuity, further and statement-level mutations; every count pinned; every block failure fatal | **PASS with repair** R-O3M-2 (both runs `OK`; `10/10` further mutations caught; in `--deep` the exact solution tuple is printed but not pinned) |
| 10 | The gap-map update: accurate, labelled unaudited, no label upgraded | **PASS with repair** R-O3M-1 (the shifted tally is repeated there; the entry is labelled `UNAUDITED` and the O3 tree entry stays `OPEN`) |

The note's own 16-row verdict table, row by row:

| # | Note's row | Audit |
|---|---|---|
| 1 | `G-DIFF-POS` at the kernel-lag reading, re-checked | **confirmed PROVED** (imported audited; reading and counts reproduced) |
| 2 | The same-instance form refuted | **confirmed REFUTED**; the shifted tally is narrowed (R-O3M-1), and the boundary witness is clarified (R-O3M-3) |
| 3 | Lemma `M-IND` | **confirmed OPEN**, not proved; the scan is reproduced exactly |
| 4 | Lemma INSERT | **confirmed PROVED**, and the exact check reproduced |
| 5 | The bridge | **confirmed NOT CLOSED**; `R-O3S-3` stays in force |
| 6 | The criterion "no primitive zero" | **confirmed PROVED** (it is the definition, with `CUT-A-KERNEL` for the strong form) |
| 7 | The strong containment | **confirmed FALSE** in general, true at `rho = 0` |
| 8 | Every zero satisfies `minperiod \| gcd(q,k)` | **confirmed FALSE** (the same counterexample) |
| 9 | Primitive common zeros | **confirmed NONE** in the scanned ranges (`0` of `12138`/`29876`) |
| 10 | Theorem `IDEAL-FORCE` | **confirmed PROVED** |
| 11 | The ideal certificate at the four span failures; impossible at `(4,4,27,25,26)` | **confirmed COMPUTED exact** (coefficients reproduced) and **impossible at any degree** |
| 12 | `E-FORCE` for `rho != 0` in general | **confirmed OPEN** (no counterexample; holds at every scanned instance) |
| 13 | `ROT-CLS-(1)` for `q ∤ m`, `h >= 2d` | **confirmed OPEN** (would follow from `E-FORCE`) |
| 14 | `ROT-CLS-(1)`: `q \| m`, and `q ∤ m` with `h < 2d` | **confirmed PROVED** (imported: `ROT-CLS-ZERO`, `ROT-CLS-11`) |
| 15 | `c = 3` | **confirmed NOT STARTED** |
| 16 | O3 / leaves | **confirmed UNCHANGED, O3 OPEN**; no leaf upgraded, milestone 2 not complete |

AUDIT-STATUS: <<item 1 **PASS** (the kernel-lag reading of `G-DIFF-POS` is the audited one, `D(p) := D_s` at `s = G-d`, and `D(G+q) - D(G) = -cut_A` is reproduced independently in `26852` default / `67424` deep comparisons with no failure); item 2 **PASS with repair** R-O3M-1 (the same-instance reading is refuted exactly at `(4,8,45,14)`, `p = 0101`: `D_{G+q} - D_G = -4 != 0 = -cut_A`, and `6/16` at that instance; but the shifted-instance tally `364/765` is not the stated claim -- it reuses the unshifted `rho` and counts lags `G'+q >= m'` where `E_{G'}` is undefined; with each instance's own `rho` and a valid lag it is `55/121`, and `55/55` on the `s = G (mod q)` slice; the refutation and the `R-O3S-3` gap stand); item 3 **PASS** (`M-IND` stays OPEN; the exact symbolic scan reproduces `30745`/`13349` default and `54755`/`25887` deep, no failure inside `G >= s+q+k`, and every in-scope check lies in the E-system range); item 4 **PASS** (Lemma INSERT re-derived line by line; the exact check `4780`/`38260` reproduced); item 5 **PASS** (the note claims no closure; `R-O3S-3` stays in force); items 6-8 **PASS** (the criterion is the definition; the strong containment is false at `(4,4,27,25,26)`, `p = 0101`, re-checked definitionally: all `21` `E_s` vanish, `minperiod 2`, `cut_A 4`, `gcd 1`, not `k`-invariant; at `rho = 0` every scanned zero is `k`-invariant and `CUT-A-KERNEL` is not contradicted); items 9-12 **PASS** (no primitive zero, `0` of `12138`/`29876`; `IDEAL-FORCE` proof correct; the four degree-2 certificates re-solved independently with the same canonical coefficients `11/41/44/42` and verified on the cube, the one at `(4,4,21,19)` an exact polynomial identity; impossibility at `(4,4,27,25,26)` complete at any degree; `E-FORCE` for `rho != 0` stays OPEN); items 13-14 and scope **PASS** (`ROT-CLS-(1)` `PROVED` for `q | m` and `q ∤ m` with `h < 2d`, `OPEN` for `q ∤ m` with `h >= 2d`; `c = 3` not started; `O3` OPEN; no leaf upgraded; milestone 2 not complete; `eps = 1/20`; no new axiom, sorry or admit); item 9 of the packet (the verifier) **PASS with repair** R-O3M-2 (default and `--deep` rerun `OK`, `18.1`/`18.0` MB; `10` further mutations including statement-level ones all caught; every literal counted name is pinned in default, but `E_solution_4_4_21_19` is unpinned in `--deep`); the gap-map entry is accurate apart from R-O3M-1 and stays labelled `UNAUDITED` before this audit; `O3` stays **OPEN**>>

## 1. Method

- Read the packet note and verifier, the O3 entries of
  [m2-gap-map-506.md](m2-gap-map-506.md), the scope lock, and the `c = 2`
  chain at its repaired scope: the ring packet with its
  [review](x10-o3-ring-506-review.md) (R-O3R-1..6), eid with its
  [review](x10-o3-eid-506-review.md) (R-O3E-1..3), base11 with its
  [review](x10-o3-base11-506-review.md) (R-O3B11-1..3), the base chain
  `base6..10`, the `ROT-CLS-(1)` chain `rotcls..rotcls5` with their reviews
  (R-A1..R-A4, R-LF1..2, R-RC1-1..6, R-O3RC2-1..5, R-O3RC3-1..6,
  R-O3R4-1..7, R-O3R5-1..6), the span packet with its
  [review](x10-o3-span-506-review.md) (R-O3S-1..5), and the imported
  statements at their audited scope (`TWO-ARC-CLASS`, `C2-FORM`/`C2-DEFECT`,
  `E-SYSTEM` (R-O3RC2-1), Lemma E-FIX, `G-DIFF-POS`, `ROT-CLS-ZERO`,
  `ROT-CLS-11`, `POS-CORR`, `E-RHO0`, `E-FORCE-0`, `MID-CLOSED-U`,
  `BASE-11`, `E-FORCE-SPAN`, `EFORCE-ROTCLS`, `CUT-A-KERNEL`).
- Re-derived the note's statements by hand, in particular the `M-IND`
  reduction and the boundary cases of `E_s`.
- Wrote the independent verifier from scratch (definitional `2m`-circular
  defect, symbolic multilinear forms, exact RREF) and ran it at the default
  and `--deep` bounds.
- Reran the packet verifier unchanged (default and `--deep`) and
  mutation-tested mutated copies of it loaded in memory (the committed file
  was never modified).
- Checked every row of the note's verdict table, the scope statements, and
  the O3 gap-map entry.

## 2. Item 1: `G-DIFF-POS` at the audited reading (PASS)

The audited statement is [x10-o3-rotcls5-506.md](x10-o3-rotcls5-506.md)
Sec. 2.3 (PASS in its [review](x10-o3-rotcls5-506-review.md) item 2): for
`q >= 2`, `d = q D0`, `G = q T + rho`, `m = G + d > 6d` and
`1 <= k <= G-d`, `D(G+q) - D(G) = -cut_A(p)`, where (its Sec. 1)
`D(p) := D_s(rot_k(P))` at `s = G-d`. So the audited reading really compares
two instances, `m` and `m+q`, at the kernel lag, exactly as the packet note
says (its Sec. 2.1). I checked the identity independently for every
in-scope `(q,d,G)`, every non-orbit `k <= G-d` and every binary `p`:
`26852` comparisons in the default range (`q <= 5`, `d <= 2q`, `G <= 45`)
and `67424` in the deep range (`q <= 6`, `G <= 50`), with no failure. This
counts: the reading is the audited one and the re-check is exact.

One remark on the formulation: `D(G+q) - D(G)` at `s = G-d` is a comparison
of *different* instances (`m` and `m+q`), not a same-instance identity; the
note says this explicitly. The theorem's hypothesis `k <= G-d` is reproduced
(note that the boundary `k = G-d` is always a `q`-orbit rotation, since
`G - (G-d) = d` is a multiple of `q`, so among non-orbit `k` the condition is
equivalent to `k < G-d`; this does not weaken the check).

## 3. Item 2: the same-instance reading (PASS with repair R-O3M-1)

**The direct certificate (confirmed).** At `(q,d,G,k,L) = (4,8,45,14,45)`:
`m = 53 > 6d = 48`, `5m = 265 < 270 = 6L`, `G = L`, `k <= G-d = 37`,
`k` non-orbit (`14 mod 4 = 2`, `31 mod 4 = 3`), `rho = 1`. With the
definitional circular defect, `D_{49} - D_{45} = -4` at `p = 0101` while
`-cut_A = 0`, and `6` of the `16` binary `p` fail. This is an exact
refutation of the same-instance identity `D_{G+q} - D_G = -cut_A`. It does
not contradict the audited `G-DIFF-POS`, which is the cross-instance
statement of item 1; it is an additional gap on top of `R-O3S-3`
([x10-o3-span-506-review.md](x10-o3-span-506-review.md), item 4). One
precision: this witness has `s = G = L`, outside the E-system range
`1 <= s <= L-q-1`, so it refutes the `D`-identity, not literally an `E_s`;
the shifted-instance scan below is the part aimed at the reduction.

**R-O3M-1: the shifted-instance tally is not the stated claim.** The packet
verifier's Block F scans `q <= 3`, `d <= 2q`, `G <= 25`, every non-orbit `k`
and every `s in [k, G-k-q]`, and at each shifted instance `G' = s+d` it
checks `D_{G'+q} - D_{G'} = -cut_A` with `rho` taken from the *original*
instance. Two defects: (i) the shifted instance has residue `G' mod q`, which
equals the original `rho` only when `s = G (mod q)`; (ii) when `d = q` the
lag `G'+q` equals `m' = G'+d`, where `E_{G'}` is not defined (and the
`C2-DEFECT` fast form used there is not the definitional defect; the two
disagree already at valid instances with the wrong residue). I reproduced
the packet's numbers exactly as computed (`765` checks, `364` with some
failing `p`), and then recomputed correctly:
with each instance's own `rho` and a valid lag `G'+q < m'` (`d > q`),
`55` of `121` checks fail; on the reduction's slice `s = G (mod q)`,
`55` of `55` fail; and on that slice with `s > 4d` (so `m' = s+2d > 6d`,
the hypothesis under which the reduction invokes `G-DIFF-POS`),
`4` of `4` fail. So the refutation is in fact stronger on the relevant
slice, but the sentence "`364` of `765`" (also in verdict row 2, the
evidence line and the gap-map entry) must be narrowed as above.

**R-O3M-3: the explanatory witness is a boundary identity.** The sentence
"the witness `(q,d,k,rho,s) = (3,3,2,1,13)` of `R-O3S-3` ... (`E_16(16) = -cut_A`
for every binary `p` at `q = 3`)" is correct as a `D` computation (`8/8`,
reproduced definitionally), but at `d = q` one has `s + q = m = 19`, so
`E_16` is the boundary lag, outside the E-system range `[1, L-q-1] = [1, 12]`.
It is a boundary `D`-identity, not an `E_s`, and should be called that.

## 4. Item 3: the `M-IND` scan (PASS)

`M-IND` ([x10-o3-span-506.md](x10-o3-span-506.md) Sec. 3.3) is labelled
OPEN, and the note says so. My symbolic scan decides the form equality
exactly for every binary `p` (coefficient equality, not sampling):
`30745` in-scope checks and `13349` failures outside the condition in the
default range, `54755`/`25887` in the deep range; the first failure outside
is `(2,2,1,0,12,11)`. No failure occurs inside `G >= s+q+k`. Two range facts
are checked mechanically: every in-scope check has `s <= G-q-1` (so it is
inside the E-system range, not hidden by the condition), and the condition
is monotone in `G`, so the `G -> G+q` comparison proves the statement for
every `G' = G + tq` by transitivity. This is finite evidence only; `M-IND`
remains unproved.

## 5. Item 4: Lemma INSERT (PASS)

*Proof, line by line.* By Lemma E-FIX, `b(G) = Delta ++ e` with
`e = f_k(0..K) ++ f_{k-rho}(K..G)`, `K = G-k`, and `b(G+q) = Delta ++ e'`
with `e' = f_k(0..K+q) ++ f_{k-rho}(K+q..G+q)`. Both `f`'s are `q`-periodic,
so `e' = f_k(0..K) ++ P ++ f_{k-rho}(K..G)` with `P = f_k(K..K+q-1)`, and the
last piece has length `G-K = k` and is the same word for `G` and `G+q`.
`Delta` is unchanged. The insertion point is `d + K = m-k`. Correct. The
exact check (every instance, every `k`, every `p`) is reproduced:
`4780` insertions default, `38260` deep, no failure. The note's caveat that
the autocorrelation is not insertion-invariant (and that this is why the
scan has failures outside the condition) is a correct explanation, not a
claim of `M-IND`.

## 6. Item 5: the bridge (PASS)

The note claims no closure: verdict row 5 is NOT CLOSED, Sec. 2.5 lists what
remains, and the ledger repeats it. `R-O3S-3` stays in force, and the new
same-instance gap (item 2) is recorded as a second gap. The proposed
remaining step (`D_{s+q}(m'+q) = D_{s+q}(m')`, a one-step `D`-independence at
the fixed lag) is exactly what the reduction needs; it is not available.

## 7. Items 6-8: `E-FORCE`, the zero set, the counterexample (PASS)

- **The criterion (PROVED).** `E-FORCE` says: for every primitive `p` and
  every non-orbit `k`, not all `E_s` (`1 <= s <= L-q-1`) vanish. That is
  literally "`Z` contains no primitive `p`". The strong form (`Z` contained
  in the `k`-invariant words) implies it through `CUT-A-KERNEL`
  ([x10-o3-ring-506.md](x10-o3-ring-506.md) Sec. 4.2), and the converse
  fails as the note says.
- **The strong containment is FALSE (confirmed).** At
  `(q,d,G,k,L) = (4,4,27,25,26)`, `p = 0101`, I checked definitionally that
  all `21` forms `E_s` vanish, `cut_A = 4`, `minperiod = 2`, `gcd(4,25) = 1`,
  and `p` is not `k`-invariant. This does not contradict `CUT-A-KERNEL`,
  which is about `cut_A = 0` (`cut_A = 4` here); I re-verified the kernel
  statement (`cut_A = 0` iff `k`-invariant, and then
  `minperiod | gcd(q,k)`) for `q <= 6`, `k <= 10` and every `p`.
- **The `rho = 0` case is kept distinct (confirmed).** In the scan every
  zero with `rho = 0` is `k`-invariant (`0` violations of `12138`/`29876`
  zeros); the proof of `E-FORCE-0` in fact gives `e = 0` for every `p`, not
  only primitive ones. The note records this as imported, not reproved.
- **The zero-set scan (reproduced).** Default: `5867` instances, `12138`
  zeros, `404` non-constant, `0` primitive, `6758` at `rho = 0`, `5380` at
  `rho != 0`, `44` violations of `minperiod | gcd`, max `|Z| = 4`, first
  violation `(4,4,27,25,26,0101,2)`. Deep: `14482`, `29876`, `912`, `0`,
  `16008`, `13868`, `110`, `4`. All `44`/`110` violations are non-primitive
  and at `rho != 0`. The scan is not vacuous: every instance has primitive
  candidate words.

## 8. Items 9-12: the primitive scan and the certificates (PASS)

- **No primitive zero** in the scanned ranges (`0` of `12138`/`29876`), so
  `E-FORCE` holds at every scanned instance. This is finite evidence; the
  general statement stays OPEN.
- **Theorem IDEAL-FORCE (PROVED).** The proof is correct: at a binary `p`
  the `h_i` terms vanish, so `cut_A(p) = sum g_s(p) E_s(p)`; if all `E_s`
  vanish then `cut_A(p) = 0`, `p` is `k`-invariant, `minperiod | gcd(q,k) < q`.
- **The four certificates (reproduced).** With my own RREF I re-solved the
  same canonical systems: the linear (degree-0) certificate is infeasible at
  all four span-failure instances, and the degree-2 solutions have exactly
  `11`, `41`, `44`, `42` nonzero coefficients, with the same exact solution
  at `(4,4,21,19)` as the packet pins (constant `1/3`, `p_0: 2/3`,
  `p_1: -4/3`, `p_2: -4/3`, `p_3: 5/3`, `p_0p_1: 1`, `p_0p_2: 5/6`,
  `p_0p_3: -19/6`, `p_1p_2: 11/6`, `p_1p_3: -1/6`, and `4` on `E_16`).
  Every certificate was verified at all `2^q` binary `p`. At
  `(4,4,21,19)` the displayed identity `cut_A = g_1 E_1 + 4 E_16` is in fact
  an exact polynomial identity (the residual has `0` terms), so no `h_i`
  correction is needed there.
- **The impossibility (complete for the degree argument).** At
  `(4,4,27,25,26)`, `p = 0101`, every `E_s` vanishes and `cut_A = 4`;
  evaluating any certificate of any degree at a binary `p` gives `0 = 4`.
  This covers all degrees and all multipliers, because the `h_i(p_i^2-p_i)`
  terms vanish at binary `p`. Correct.
- **`E-FORCE` for `rho != 0`** stays OPEN.

## 9. Items 13-14 and scope (PASS)

`ROT-CLS-(1)` is PROVED for `q | m` (`ROT-CLS-ZERO`) and for `q ∤ m` with
`h < 2d` (`ROT-CLS-11`), and OPEN for `q ∤ m` with `h >= 2d` (it would follow
from `E-FORCE`, `EFORCE-ROTCLS`). `c = 3` is not started; every statement is
specific to the `c = 2` normal form. O3 stays OPEN, no leaf is upgraded,
milestone 2 is not claimed complete, `eps = 1/20` exactly, and the note
contains no new axiom, sorry or admit (it is documentation; the branch adds
no Lean file). No claim removed by an earlier audit is reintroduced: I
checked the repaired sentences of the span, ring, eid, base and rotcls
reviews against the note's text. One non-sharp but correct example: "`q = 2`,
`d = 2`, `G >= 28`" for the existence of `h >= 2d` instances -- the exact
threshold is `G >= 23` (`lmin <= G-d` reads `floor(5(G+2)/6)+1 <= G-2`), so
the parenthetical is sufficient, not sharp; it is not wrong.

## 10. The verifier (PASS with repair R-O3M-2)

Reran unchanged: default `OK` in `3` min `00` s, `18.1` MB peak; `--deep`
`OK` in `4` min `35` s, `18.0` MB peak (the note's `1.5`/`5.5` min are
machine-dependent; the memory figure matches). The pins are exact equalities
and every block failure is fatal: `main` returns nonzero unless every block
result is true, and I checked by `ast` that all seven `okX` results occur in
the final conjunction and that `return 0 if ok else 1` is present.

I loaded mutated copies of the verifier in memory (the committed file was
never modified) and compared each mutated block with the unmutated one on
small ranges, with pins disabled so that only behavioural changes count.
Ten further mutations, including statement-level ones, were all caught:
the `M-IND` condition `>=` to `>`, the `M-IND` `s` range shortened by one,
the INSERT offset `m-k` to `m-k+1`, the inserted period shifted by one, the
kernel lag `G-d` replaced by `G+q`, dropping the last `k` of the chain loop,
the primitive test `mp == q` to `mp >= 1`, the `rho = 0` branch swapped,
the `L`-range lower end raised, and Block A's `s` range shortened. Together
with the packet's own `8/8`, the checks are sensitive to their statements.

**R-O3M-2.** Of the `27` runtime `counted` names (`23` literal plus the four
formatted `E_nonzero_*` names), all are pinned in default mode, but in
`--deep` the exact solution tuple `E_solution_4_4_21_19` is printed as
`(unpinned)` and not asserted (the other `26` are pinned and match). So
Sec. 6's "every count is asserted against a pinned table" must be narrowed
to default mode (or the deep pin added). The other mathematical pins of the
deep table all reproduce (see items 2-7 above).

The verifier's checks are exact by construction (integer and `Fraction`
equality, set equality, exact RREF), not substring tests; the only text is
the `--record` printing. No check is vacuous on the ranges claimed: Block D
has zeros in every category it counts, Block E first confirms that the linear
certificate is infeasible, Block F confirms both the audited reading and its
refutation, and my independent scan confirms all counts.

## 11. The gap-map entry (PASS with repair R-O3M-1)

The O3-mind paragraph is accurate, labelled `UNAUDITED`, and upgrades no
label: the `O3` tree entry `E16` stays `OPEN`, the paragraph says O3 stays
OPEN and milestone 2 is not complete. Its only inaccuracy is the repeated
`364` of `765` shifted tally (R-O3M-1). After this audit an AUDIT-STATUS
quote is appended, and the entry remains an unaudited-packet summary plus an
audit line, not an upgrade of O3.

## 12. Repairs

- **R-O3M-1** (Sec. 2.2, verdict row 2, evidence line, gap-map entry): the
  shifted-instance tally is narrowed to the valid-lag, own-residue counts
  (`55/121` overall, `55/55` on `s = G (mod q)`, `4/4` with `s > 4d`); the
  `364/765` figure counts undefined lags and an unshifted `rho`.
- **R-O3M-2** (Sec. 6): "every count is asserted against a pinned table" is
  narrowed -- in `--deep` the exact solution tuple is not pinned.
- **R-O3M-3** (Sec. 2.2): the `E_16(16)` witness is called a boundary
  `D`-identity (`s+q = m` at `d = q`), not an `E_s`.

## 13. Overall

Overall for merge into `optimal-noisy`: **PASS with repairs R-O3M-1 to
R-O3M-3.** The mathematical content is correct and independently reproduced:
the audited reading of `G-DIFF-POS` (item 1), the refutation of the
same-instance reading (item 2, with the corrected tally), Lemma INSERT, the
`M-IND` scan, the zero-set counterexample and the prime-zero scan, and the
ideal certificates. `E-FORCE` for `rho != 0`, `ROT-CLS-(1)` for `h >= 2d`
and `c = 3` stay OPEN; O3 stays OPEN and no leaf is upgraded.
