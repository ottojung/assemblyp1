# Independent audit of the O1 lens note: shared-one exclusion, length rigidity and the degree-`(2,3)` obstruction (#506, milestone 2, leaf O1)

Status: **independent audit; PASS with repairs R-O1L-1-R-O1L-7, applied on
this branch to [x10-o1-lens-506.md](x10-o1-lens-506.md) and to the O1 entry of
[m2-gap-map-506.md](m2-gap-map-506.md); no Lean; no manuscript change.** Session
50, 2026-12-20, branch `research/506-s50-o1lensaudit-20261220`, based on
`origin/research/506-s50-o1lens-20261220` at `68767082` with
`origin/optimal-noisy` merged first (already an ancestor of the packet branch;
both sides of the gap map kept). Audited object:
[x10-o1-lens-506.md](x10-o1-lens-506.md) with
[verify_506_x10_o1_lens.py](verify_506_x10_o1_lens.py) and the O1 entry of
[m2-gap-map-506.md](m2-gap-map-506.md), against the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2: exactly `epsilon = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`, including preprocessing and
output).

Audited imports, each in its repaired form: [x7-q3-506.md](x7-q3-506.md) with
[x7-q3-audit-506.md](x7-q3-audit-506.md) (R1-R5); [x10-o1-share-506.md](x10-o1-share-506.md) with
[x10-o1-share-506-review.md](x10-o1-share-506-review.md) (R-S1-R-S8);
[x10-o1-l5-506.md](x10-o1-l5-506.md) with
[x10-o1-l5-506-review.md](x10-o1-l5-506-review.md) (R-L5-1-R-L5-4);
[x10-o1-rig-506.md](x10-o1-rig-506.md) with
[x10-o1-rig-506-review.md](x10-o1-rig-506-review.md) (R-O1R-1-R-O1R-6);
[x10-o1-pair-506.md](x10-o1-pair-506.md) with
[x10-o1-pair-506-review.md](x10-o1-pair-506-review.md) (R-O1P-1-R-O1P-3);
[x10-o1-jp-506.md](x10-o1-jp-506.md) with
[x10-o1-jp-506-review.md](x10-o1-jp-506-review.md) (R-O1JP-1-R-O1JP-7);
[x10-o1-tbdec-506.md](x10-o1-tbdec-506.md) with
[x10-o1-tbdec-506-review.md](x10-o1-tbdec-506-review.md) (R-O1T-1-R-O1T-8);
[x10-o1-d0-506.md](x10-o1-d0-506.md) with
[x10-o1-d0-506-review.md](x10-o1-d0-506-review.md) (R-O1D-1-R-O1D-3); and
[x7-balance-506.md](x7-balance-506.md) with
[x7-balance-audit-506.md](x7-balance-audit-506.md). Only repaired forms are
used.

The audit verifier is
[verify_506_x10_o1_lens_audit.py](verify_506_x10_o1_lens_audit.py) (default run
41984 exact checks, `OK`, 6.9 s, 29.4 MB peak RSS; `--deep` 41988 checks,
47.4 s, 32.9 MB; `--with-packet` additionally reruns the packet verifier). It
was written from the definitions for this audit, with no code imported from
the packet verifier and none of its routines reused: necklaces by the FKM
recursion (the packet enumerates all `q^n` words), exact reduced-fraction
marginal keys grouped by a SHA-256 digest and always re-checked exactly by
cross-multiplication (the packet compares full tuples), Fine-Wilf checked
directly on the infinite periodic words, shared-one pairs by explicit vertex
sets, and every mutation fed to the same assertion function that accepts the
true datum. The packet verifier was also rerun: `OK 214 checks passed`,
10.2 s, 33.2 MB peak RSS.

## 0. Verdicts

| # | Packet item | Audit verdict |
|---|---|---|
| 1 | Lemmas 3.1-3.4: every statement and proof line | **PASS with repairs** R-O1L-1 (Lemma 3.1 proof: the constant-vertex sentence is false and the Fine-Wilf range is `<= L-1`), R-O1L-2 (the `q >= L` parenthetical is false; the bound is sharp), R-O1L-3 (Corollary 3.4 needs *positive* counts), R-O1L-5 (the numbering skips 3.2). Lemma 3.3's statement and proof are correct |
| 2 | The Fine-Wilf-style argument `p + q - gcd(p,q) >= L` and the degree-2/3 count-one pattern lemma | **PASS with repairs** R-O1L-1-R-O1L-3; the shared-one constraint holds over complete `B(2,L)`, `L = 2..5`, and all short cycles to `L = 13` in the deep run, and is sharp; the count-one transfer is correct on every instance |
| 3 | The `L = 5` census over all 8800 primitive binary necklaces to length 16: 4032 equal-`(2,3)` pairs, none shared-one; complete `B(2,4)` numbers | **PASS** (all numbers reproduced on independent code; the packet's pinned 38-pair list matches verbatim) |
| 4 | Length rigidity stays OPEN with the new exact obstruction: 38 unequal pairs, histogram `(6,12):2, (7,14):12, (8,16):24`, all `q = 2p`; the rig note's 12/16 pair is degree-2 only; the 6/12 pair refutes difference-of-periods (`gcd = 6 <= 9`) | **PASS** (every datum verified exactly, including `G` zero on `[-4,4]` and `G` not `6`-periodic) |
| 5 | Failed approaches recorded, not used; the census-signature correction is real | **PASS with repairs** R-O1L-4 (the `r = 1` label is unsupported: shared-path count 0) and R-O1L-6 ("no version" narrowed: the refuting pair is not simple); the correction is real (a distinct-pattern signature equates `00001` with `000001`, the exact counts do not) |
| 6 | The exact finite computations: 214 checks, pinned total, fatal blocks, semantic mutations, further mutations | **PASS with repair** R-O1L-7 (three of the seven `[F]` mutations are ad hoc inequalities, not the accepting assertion); the total is pinned, every block failure is fatal, and further statement-level mutations are rejected |
| 7 | Scope: O1 OPEN on `Res400`, `TB` cap neither empty nor nonempty, no branch/selector/constant change, milestone 2 not claimed, no merged statement contradicted, exactly `epsilon = 1/20`, no new axiom/sorry/admit, no removed claim reintroduced | **PASS** |
| 8 | The gap-map update: accurate, labelled unaudited, upgrades no label | **PASS** (one wording repair, `positive` counts; an `AUDIT-STATUS` is appended) |

The honest summary: the note's two positive statements are true after the
proof repairs (Lemma 3.1's proof had a false sentence and an over-strong
supposition, though the lemma itself is true and sharp; Corollary 3.4 needed
"positive"), and every finite number reproduces on independent code: the 8800
words, 4032 pairs, 0 shared-one, the 38 unequal pairs with their histogram
and `q = 2p`, the complete `B(2,4)` row, the degree-2-only 12/16 pair and the
6/12 refutation. Length rigidity and shared-one exclusion stay **OPEN**;
nothing is upgraded.

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O1L-1-R-O1L-7 (applied on this audit branch); every packet item passes after the repairs and O1 stays **OPEN**.

## 1. The lemmas (item 1)

Lemma 3.1 is true. Aligning the two infinite periodic words at the shared
`(L-1)`-mer gives agreement on `L-1` consecutive positions, and if
`p + q - d <= L-1` then Fine-Wilf turns that agreement into `C^inf = Y^inf`,
hence equal vertex sets and a contradiction with exactly one shared vertex.
The proof as written, however, supposes `p + q - d <= L`, and at equality
Fine-Wilf needs `p + q - d` agreed positions while only `L-1 = p + q - d - 1`
are known. It also claims that for the constant vertex `v = a^{L-1}` "the only
outgoing edge is the loop `a^L`, present in both, so they agree on `L`
consecutive positions": from `a^{L-1}` the edges `a^{L-1}b` for every letter
`b` leave as well. The exact witness is the shared-one pair (loop `0`, cycle
`00001`) at `L = 5`: one shared vertex, `p + q - d = 5 = L`, and the two
infinite words differ. So the sentence is false, but the lemma is not: the
strict range is all it needs, and equality satisfies the claim. The audit
verifier checks the complete `B(2,L)` universes for `L = 2..5` and all short
cycles for `L = 6..13` with no violation, and records the sharp cases
(`p + q - d = L` is attained at every tested `L`).

The parenthetical after the proof, "`d <= p` gives `p + q - d >= q >= L`
whenever `q >= L`, which always holds for simple cycles", is false: `q >= L`
fails for simple cycles, the loop `a^L` has length 1 and `01` at `L = 5` is a
simple cycle of length 2 (both checked). The bound is nevertheless sharp
(the 6-word `00001` and the loop `0` at `L = 5`).

Lemma 3.3 is correct as stated and proved: from
`T_A(Y) = (q/p) T_A(C) = (q'/p') T_A(C)` and `gcd(p', q') = 1` one gets
`p' | T_A(C)` and `q' | T_A(Y)`; a count one on one side forces that side's
`p'` (or `q'`) to be 1, i.e. its length divides the other's. The remark that
`p' | T_A(C)` at `r = 3` is also Theorem 3.1(1) of the pair note is accurate.

Corollary 3.4 is true only with "positive": absent patterns have count 0, and
a 6-word has at most 6 of the 8 binary triple patterns at one offset set. The
proof gives exactly that every nonzero count is at least 2 when `p' > 1`.

The numbering skips Lemma 3.2 (there is no such statement); R-O1L-5 records
it.

## 2. Fine-Wilf and the count-one transfer (item 2)

* Classical Fine-Wilf: verified on all binary words of length `<= 5` at every
  shift (agreement on `p + q - d` positions forces agreement everywhere).
* The shared-one constraint `p + q - d >= L`: no violation over the complete
  `B(2,L)` for `L = 2..5` (at `L = 5`, 298 shared-one pairs among the 179
  simple cycles, minimum exactly `5`), and over all short cycles (the only
  ones that could violate it, as both lengths must be `< L`) for `L = 6..13`
  in the deep run. The bound is attained, so it cannot be improved by the
  Fine-Wilf route.
* Count-one transfer: on all 38 unequal pairs, `p' = 1` and `q' = 2`; every
  degree-2 and degree-3 count of the longer word is even and no count equals
  1; every count of the shorter word is divisible by `p'` and every count of
  the longer by `q'`. On the rig note's 12/16 pair at degree 2, `p' = 3` and
  `q' = 4` divide all counts. The `L = 6` pair has count-one triples on both
  sides but equal lengths, so the transfer is vacuous there.

## 3. The `L = 5` census and `B(2,4)` (item 3)

Own FKM enumeration gives exactly 8800 primitive binary necklaces to length
16 (the Burnside sum agrees). The exact degree-`(2,3)` census gives 4032
equal-`(2,3)` pairs, 0 shared-one, and 38 unequal-length pairs with histogram
`(6,12):2, (7,14):12, (8,16):24`, all `q = 2p`. The canonical digest of the
full sorted pair list is
`71b14a70421b5063c0eca16d054b3f109ce8cce9aacdc0949eb247bdb224001e`, the same
list the packet's verifier pins verbatim. The first pinned pair `000001 /
000000100001` has 5 distinct 4-mers in each word (6 and 12 positions).

The complete `B(2,4)` universe (simple cycles of the order-4 binary de Bruijn
graph, by primitive necklaces with distinct 4-mers) reproduces exactly: 179
cycles; 353 equal degree-2 pairs; no unequal-length degree-2 group; 12
equal-`(2,3)` pairs with length histogram `12:1, 13:2, 14:3, 15:4, 16:2`; no
shared-one pair at degree 2 or `(2,3)`.

The deep run extends the census to length 18: 31042 words, 27776 pairs, 0
shared-one, 142 unequal pairs with histogram
`(6,12):2, (7,14):12, (8,16):24, (9,18):92, (6,18):6, (12,18):6`; no unequal
pair is simple-simple. This is beyond the note's stated bound and does not
contradict it: it shows that "all `q = 2p`" is a fact of the length-16 range
only (`q = 3p` and `q = 3p/2` appear at 18), exactly as the note's
"complete only for the stated bounds" caveat says.

## 4. Length rigidity and the exact obstructions (item 4)

Conjecture 2.3 (length rigidity for simple cycles at `L >= 5`) stays
**OPEN**, imported at the repaired scope of the rig note: `min(p,q) <= L-1`
implies `p = q` (Theorem 2.1), `L = 3, 4` (Theorem 2.2), and the divisibility
structure (Lemma 2.4). The note does not upgrade it.

Every obstruction datum was verified exactly on independent code:

* 38 unequal-length primitive pairs with equal normalized degree-2 and
  degree-3 marginals, both words non-simple, all with `q = 2p`, histogram
  `(6,12):2, (7,14):12, (8,16):24`;
* the rig note's `12/16` pair (`000010111011` / `0000011010111011`): degree-2
  equal, degree-3 **unequal**, so it is a degree-2 obstruction only;
* the `6/12` pair (`000001` / `000000100001`): `gcd = 6 <= 2L-1 = 9`,
  equal at degrees 2 and 3, `G_{a,b}(t)` zero for every `(a,b)` and every
  `t` in `[-4, 4]` (9 consecutive positions), and `G` **not** `6`-periodic.
  Since `M_t(C)` is 6-periodic and `M_t(Y)` is 12-periodic, the claimed
  `d`-periodicity of `G` fails exactly; and if `G` were 6-periodic the rest
  of the argument would make `Y` 6-periodic, contradicting its primitivity.

The `L = 6` pair `0001011 / 0001101` is two simple 7-cycles sharing exactly
one vertex and no edge, with equal degree-2 marginals and degree-3 witnesses
at offsets `(0,1,3)`: pattern `(1,0,1)` has counts `1` and `0`, pattern
`(0,1,0)` counts `1` and `2`.

## 5. Failed approaches (item 5)

* (i) Difference-of-periods: recorded in Sec. 4.3 and the ledger, not used;
  the general step is false and the `6/12` pair fails it exactly. R-O1L-6
  narrows "no version" because the pair is not simple.
* (ii) Degree-`(2,3)` homometry alone: refuted by Theorem 4.1; the note does
  not use it.
* (iii) Extending the `L = 3, 4` pinning to `L >= 5`: recorded as an imported
  break point (Proposition 3.1 of the L5 note); the note does not use the
  pinning at `L >= 5`.
* (iv) Support containment alone for shared-one: recorded as
  one-directional; the note does not use it as a proof.
* (v) The first `L = 5` census signature counted parallel arcs; it was
  replaced by the exact distinct-pattern comparison. The correction is real:
  a distinct-pattern signature equates `00001` and `000001` at degree 2,
  while the exact counts differ at offset `(0,1)` (`1/5` against `1/6`). The
  final verifier's signature counts every position (multiplicity included).

R-O1L-4 corrects the one unsupported label in this list (the `L = 6` pair's
"`r = 1`"): the pair shares no edge, so its shared-path count is 0.

## 6. The exact finite computations (item 6)

The packet verifier reruns green: `OK 214 checks passed`, 10.2 s, 33.2 MB
peak RSS (the note says about 10 s and about 33 MB). The total `214` is
pinned and asserted at the end; an exception in any block aborts the run (no
block is wrapped), so every block failure is fatal. The mutations are real:
changing the pinned total to 213, the 4032, the 0 shared-one, the `(7,14)`
histogram entry, the 179 cycles, the 353 degree-2 pairs or forcing
`marg_eq` to true each aborts the run. One further statement-level mutation,
using the degree-2 signature at `L = 4` instead of `L = 5` for the census
grouping, is *not* caught, but only because the final asserted count is the
same (the degree-2 partition changes from 2848 groups to 1703 while the
degree-3 filter leaves 4032 pairs); the asserted statement is unaffected.

Caveat R-O1L-7: in the last three `[F]` mutations (histogram, shared-vertex
count, separating witness) the rejection is a separate inequality
(`bad != hist`, `!= 2`) rather than the same assertion that accepts the true
datum, so the note's earlier sentence "rejected by the same assertions" was
too strong; the note is narrowed, and this audit's verifier implements the
stronger form for all of its mutations.

## 7. Scope (item 7)

Exactly `epsilon = 1/20` is stated; no other noise rate and no "5 %" occurs;
the channel constants cited (`K(a,a) = 19/20`, `K(a,b) = 1/60`,
`lambda = 14/15`, `alpha = 59/56`) are the merged ones (`alpha` is the inverse
diagonal, equal to `(19/20 + 2/60)/(14/15) = 59/56`). No axiom, sorry or admit
occurs (the word "admits" in prose is not a Lean token). O1 stays **OPEN** on
`Res400`; the `TB` cap is neither shown empty nor nonempty; no branch,
selector or constant changes; milestone 2 is not claimed. No merged statement
is contradicted: the note repeats `r0 in [4,L]` with `r0 <= L-1` **not**
proved (R-O1P-1), does not claim `D = 0` (R-O1D-3), does not reintroduce the
`r >= 2` shared-path claim (R-O1R-1), and keeps the `L = 3` window sentence
in its simple-cycle form (R-O1R-3). It adds no lower bound and no leaf
upgrade.

## 8. The gap-map update (item 8)

The new O1 paragraph is accurate (the numbers are the audited ones after
R-O1L-3: "positive" counts), it is labelled "not independently audited", and
it upgrades no label: O1 remains **OPEN**, and the `E10` entry is untouched
(`LABEL: OPEN`, `STATUS: general H_7 is OPEN`). One `AUDIT-STATUS` paragraph
is appended after it.

## 9. Repairs applied to the packet note

* **R-O1L-1 (Lemma 3.1 proof).** The supposition `p + q - d <= L` is
  narrowed to `<= L-1` (the Fine-Wilf range), and the false constant-vertex
  sentence ("the only outgoing edge is the loop `a^L`") is replaced by the
  exact statement; the witness (loop `0`, cycle `00001` at `L = 5`,
  `p + q - d = L`) is recorded.
* **R-O1L-2 (after Lemma 3.1).** The false parenthetical `q >= L` "which
  always holds for simple cycles" is removed (loops; `01` at `L = 5`), and
  the sharpness of the bound is recorded.
* **R-O1L-3 (Corollary 3.4, Sec. 3.4, ledger, gap map).** "Every pattern
  count" is narrowed to "every positive pattern count".
* **R-O1L-4 (Sec. 3.5).** The unsupported "`r = 1` count-one case" label is
  replaced by the exact facts (equal lengths make the transfer vacuous;
  shared-path count 0; the degree-3 witnesses).
* **R-O1L-5 (numbering).** The skip of 3.2 is recorded; "Lemmas 3.1-3.4" is
  corrected to "Lemmas 3.1 and 3.3, Corollary 3.4".
* **R-O1L-6 (Sec. 4.3).** "No version of this argument" is narrowed to
  versions using only balance and primitivity (the pair is not simple), and
  the exact failure (`G` not `6`-periodic) replaces the weaker `p != q`.
* **R-O1L-7 (Sec. 6 and the verifier paragraph).** The mutation description is
  narrowed to what the packet verifier does; the last three `[F]` mutations
  are separate inequality checks.

## 10. Ledger coverage

| Ledger field / note verdict row | Audit |
|---|---|
| Question | Scope lock repeated verbatim; matches item 7 |
| Result (1) shared-one | OPEN at `L >= 5`, `L = 3, 4` imported audited; Lemma 3.1 (R-O1L-1), Lemma 3.3, census evidence, `B(2,5)` imported: items 1-3 |
| Result (2) length rigidity | OPEN; 38 pairs, 12/16, 6/12: item 4; difference-of-periods: item 5 (R-O1L-6) |
| Result (3) state of O1 | O1 OPEN on `Res400`, `TB` neither way, no changes, milestone not claimed: item 7 |
| Epistemic class | Proofs modulo imports; finite computations complete only for the stated bounds; no audit, no Lean, nothing upgraded: items 1-7 |
| Assumptions | Exactly `epsilon = 1/20`, uniform-start oriented reads, `N*` knows `B` not `h`, `Q <= 1021`, `C = 2^4149`: item 7 |
| Evidence | Proofs, verifier, `B(2,4)` reproduced independently, no floating point: items 1-4, 6 |
| Failed approaches (i)-(v) | Item 5 (R-O1L-4, R-O1L-6) |
| Recommended next packet | Advice only, no claim; consistent with the obstructions |
| Branch and commit | `a4916572` is an ancestor of the audited branch (`68767082`) |
| Verdict rows 1-10 | Rows 1-3: items 1-2; row 4: item 4; rows 5-7: item 4; row 8: item 3; row 9: item 3; row 10: item 7 |

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O1L-1-R-O1L-7 (applied on this audit branch); every packet item passes after the repairs and O1 stays **OPEN**.
