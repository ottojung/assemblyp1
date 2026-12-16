# Independent audit of the shared-one exclusion packet: support rigidity, the necklace bound, the sharpened two-petal reduction and the exact searches (#506, milestone 2, leaf O1)

Status: **independent audit; PASS with repairs R-S1-R-S8, applied on this
branch to [x10-o1-share-506.md](x10-o1-share-506.md); no Lean; no manuscript
change.** Session 50, 2026-12-16, branch
`research/506-s50-o1shareaudit-20261216`, based on
`origin/research/506-s50-o1share-20261215` at `f0c15b79` with
`origin/optimal-noisy` merged first. Audited object:
[x10-o1-share-506.md](x10-o1-share-506.md) with
[verify_506_x10_o1_share.py](verify_506_x10_o1_share.py) and the O1 entry of
[m2-gap-map-506.md](m2-gap-map-506.md), against the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (exactly
`epsilon = 1/20`; primitive circular singleton own-length `L`-spectrum
fibre truths, unknown `h >= L >= 2`; `n` iid uniform-start reads of length
`L`; estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)`
uniformly in `B >= L`, `0 < delta <= 1/8`; worst-case word-RAM `O(nL)`
including preprocessing and output) and the audited imports
[x7-o1-r0-506.md](x7-o1-r0-506.md) with
[x7-o1-r0-review-506.md](x7-o1-r0-review-506.md) (repairs R-r0-1-R-r0-6
applied there), [x7-o1-tb-506.md](x7-o1-tb-506.md) with its review,
[x7-o1-tag0-506.md](x7-o1-tag0-506.md) with its review, and
[x7-o1-arm-506.md](x7-o1-arm-506.md) with its review. The audit verifier is
[verify_506_x10_o1_share_audit.py](verify_506_x10_o1_share_audit.py),
written from the definitions for this audit with no code imported from the
packet verifier (139 exact checks, all passing; binary cycles by
aperiodic-necklace generation and integer-rotation signatures, the complete
`B(2,5)` universe by minimum-vertex DFS, fibre quotients by a contracted
arborescence determinant validated against the full determinant). The
packet verifier was also rerun: `OK 75 checks passed`.

## 0. Verdicts

| # | Packet claim | Audit verdict |
|---|---|---|
| 1 | Lemma 3.1 / Corollary 3.2 (support containment of the light cycle in the heavy cycle at every balanced degree `<= 3`) | **PASS** (statement and proof correct; repair R-S8 corrects only the description of the packet verifier's `[D]` witnesses) |
| 2 | Lemma 4.1 (necklace bound `F(m 1_C + m2 1_Y) >= N(m,m2)`, hence `min(m,m2) = 1` for singleton-fibre two-petal truths) | **PASS with repairs** R-S1-R-S2 (as originally written, without a shared-vertex hypothesis, the lemma is false; repaired statement and proof are correct) |
| 3 | Theorem 4.3 and the conditional reduction to Conjectures 5.1-5.2; the `t_w >= 2` step superseded | **PASS with repairs** R-S3-R-S5 (the conditional is valid only with the strengthened Conjecture 5.2+ at the truth's own multiplicities, and the `t_w` supersession holds only for `m, m2 >= 2`) |
| 4 | Finite evidence: `F = 2` at `k = 2`, `F = 4` at `k = 4`; truth search `(7,2,20)`; complete binary `L = 6` pair table; the `L = 6` shared-one degree-2 pair | **PASS with repairs** R-S6-R-S7 (every number reproduced independently; two distinct-cycle "tested" counts corrected, and `B(2,5)` has 32 vertices, not 1024) |
| 5 | Scope: O1 OPEN, Conjecture 5.1 not claimed, no leaf upgraded, imports at audited scopes, constants `Q <= 1021`, `C = 2^4149` | **PASS** |
| 6 | The packet verifier (75 checks) | **PASS with repairs** (reruns green; its checks are non-vacuous for the claims its sections name, with the coverage limits and the parallel-arc tally recorded under R-S6/R-S8; the missing ranges are supplied by the audit verifier) |

The honest summary: the structural reduction is correct after the repairs,
and every finite number in Sec. 6 reproduces on independent code. The
shared-one exclusion (Conjecture 5.1 of the note) and the `k >= 2` fibre
statements (Conjectures 5.2/5.2+) remain **open and unproved**; the
conditional "no two-petal truth is triple-balanced" is now correctly stated
as conditional on Conjectures 5.1 and 5.2+. Nothing is upgraded: O1 stays
**OPEN**, milestone 2 is not claimed.

## 1. Lemma 3.1 and Corollary 3.2 — PASS

Lemma 3.1 (one-directional support form) is correct: `r`-balance gives
`T_A(S)(phi) = (h/p) T_A(C)(phi)` with `h/p > 0`, hence positivity transfers
from `C` to `S` at the balanced degree. Corollary 3.2's algebra is correct:
from `T_A(S) = m T_A(C) + m2 T_A(Y)` and `h = mp + m2|Y|`, balance against
`C` is equivalent to `T_A(Y) = (|Y|/p) T_A(C)`, so every pattern of `Y` at
offsets `|A| = 1, 2` (pair balance), `3` (triple balance) or `4`
(4-balance) occurs in `C`. The hypotheses (two-petal form, the stated
balance degree) are exactly what is used; no converse is claimed.

Independent witness checks ([D] of the audit verifier): for the `p = 401`
pair `C = A^397 CACC`, `Y = A^397 CCAC` at `L = 400` the degree-2 marginals
are in fact **equal** at every lag (stronger than the containment the
packet verifier's `[D1]` checks), and degree 3 first fails at offsets
`(0,1,3)` on pattern `ACA` (counts `1` in `C`, `2` in `Y`); the separate
unbalanced `L = 4` pair `001 / 00011` has a triple of the second word
absent from the first. Repair R-S8 corrects the note's sentence attributing
`[D2-D3]` sharpness to the `p = 401` pair.

## 2. Lemma 4.1 — PASS with repairs R-S1-R-S2

**As written, the lemma was false.** It assumed only edge-disjointness.
Counterexample (audit verifier `[B5-B8]`): at `L = 2` over a four-letter
alphabet, `C = 01` and `Y = 23` are distinct simple cycles with disjoint
edge sets and no shared vertex; the support of `1_C + 1_Y` (and of
`2 1_C + 2 1_Y`) is disconnected, so the fibre is empty:
`F = 0 < N(1,1) = 1` and `F = 0 < N(2,2) = 2`. The proof's sentence "each
`C`-run ... spells a power of `C` up to rotation" is also unjustified for
an arbitrary fibre word (a maximal run is in general a consecutive arc of
`C`, possibly wrapping, and its colour transitions are constrained by the
shared vertices).

**Repair R-S1** adds the hypothesis that `C` and `Y` share a vertex and
replaces the proof by an explicit construction: fix a shared vertex `v`,
emit whole laps based at `v` in the order of any binary necklace with `m`
`C`-beads and `m2` `Y`-beads. Each edge type then occurs with multiplicity
`m` (resp. `m2`), so the concatenation is an Euler circuit of
`m 1_C + m2 1_Y`; the necklace is recovered from maximal colour runs and
their edge-lengths (`r` laps iff length `r|C|`, resp. `r|Y|`), and distinct
necklaces give distinct words. Hence `F >= N(m,m2)`, `F = 1` forces
`min(m,m2) = 1`, and `m, m2 >= 2` gives `F >= 2`. The construction preserves
the edge multiset exactly (each lap uses every petal edge once) and the
count is injective as claimed. **Repair R-S2** deletes Remark 4.2's
unsubstantiated parenthetical that shared-edge quotients "can be `1`"; in
the complete `B(2,5)` universe the exact minimum `(1,1)` quotient is `4`
(`[H12]` below).

Finite fibre values ([B] of both verifiers): bouquet `C = 01`, `Y = 02` at
`L = 2`: `F(1,1) = 1`, `F(2,2) = 2 = N(2,2)`; edge-disjoint `A = 001`,
`B = 00011` at `L = 4` sharing two vertices: `F(1,1) = 2`, `F(2,1) = F(1,2)
= 3`, `F(2,2) = 10`; `L = 6` mechanism sharing four vertices,
edge-disjoint: `F(1,1) = 4`, `F(2,1) = F(1,2) = 15`, `F(2,2) = 164`. The
necklace counts themselves are checked by brute-force rotation classes for
`1 <= m, m2 <= 6` (`N = 1` iff `min = 1`) in `[A]` of both verifiers.

## 3. Theorem 4.3, the conditional reduction, and the `t_w` step — PASS with repairs R-S3-R-S5

After repair the reduction is correct:

* (1) `min(m,m2) = 1`: now justified by connectivity (the spectrum of the
  single word `S` has connected support, so the petals meet) plus repaired
  Lemma 4.1. The original proof cited Lemma 4.1 alone, whose (then missing)
  shared-vertex hypothesis is exactly what connectivity supplies here.
* (2) `r0(S, C)` = minimal separating degree of `(Y, C)`: the algebra
  `T_A(S) = m T_A(C) + m2 T_A(Y)` gives
  `T_A(Y)/|Y| = T_A(C)/p` at every `A`, so `S` is `r`-balanced against `C`
  iff `Y` and `C` have equal normalized degree-`r` marginals. The note now
  states explicitly that the shared-one hypothesis of r0 Theorem 3.5 is
  inessential for (2)-(3) and only its algebra is used — the import is thus
  at its audited scope (the r0 audit's Theorem 3.5 is conditional on one
  shared vertex; its items (2)-(3) are proved by the displayed algebra,
  which needs no such hypothesis).
* (3) now carries the triple-balance hypothesis the equivalence needs:
  for triple-balanced `S`, `r0 = 4` iff degree 4 separates. The original
  "share a vertex" condition did not express this. **Repair R-S3** also
  deletes "(and then all higher degrees up to `L`)": degree-4 equality does
  not propagate. In the complete `B(2,5)` universe **all 336**
  degree-4-equal pairs separate at degree 5 (audit verifier `[H10]`),
  e.g. lengths `31, 31` sharing all 31 vertices with equal degrees 2, 3, 4
  and unequal degree 5. The word "exactly" in "a triple-balanced truth
  with `r0 >= 5` exists exactly if ..." is deleted: equal `2,3,4`
  marginals are necessary, not sufficient (the fibre must also be a
  singleton at the chosen multiplicities).

**Conditional reduction (repair R-S5).** As written it invoked Conjecture
5.2 only in `(1,1)` form (`F(1_C + 1_Y) >= 2`), but the truth's
multiplicities satisfy only `min(m,m2) = 1` (Lemma 4.1), e.g. `(m, 1)` with
`m > 1`; a `(1,1)` statement does not exclude a singleton fibre at `(m,1)`.
The note now states the strengthened **Conjecture 5.2+** (`F >= 2` at all
multiplicities for edge-disjoint petals sharing `k >= 2` vertices; by
Lemma 4.1 its new content is `min = 1` with the other multiplicity
arbitrary) and the reduction assumes Conjectures 5.1 and 5.2+: connectivity
gives a shared vertex, Lemma 4.1 gives `min = 1`, Conjecture 5.2+ excludes
`k >= 2` at these multiplicities, Conjecture 5.1 excludes `k = 1` under
triple balance — contradiction. The conditional is now honestly conditional
on exactly the stated conjectures. Finite support: `F(2,1) = F(1,2) = 3`
(`L = 4` pair) and `15` (`L = 6` mechanism), audit `[B11]`, `[B14]`.

**`t_w` supersession (repair R-S5).** Correct only in the narrowed form:
for `m, m2 >= 2` (edge-disjoint, sharing a vertex) Lemma 4.1 gives
`F >= N(m,m2) >= 2` with no arborescence estimate. For `k >= 2` at
`min(m,m2) = 1` the Euler-fibre identity yields only
`F >= t_w prod(out-1)!/prod c!`, and `F >= 2` is Conjecture 5.2+ — open.
The note's verdict table, Sec. 5 and ledger are narrowed accordingly.
Conjecture 5.1's parenthetical is repaired (**R-S4**): triple balance of a
singleton two-petal truth is exactly equal degree-`2,3` petal marginals;
"`r0 >= 5`" additionally requires degree-4 equality and is no part of the
equivalence.

## 4. Finite evidence — PASS with repairs R-S6-R-S7

All numbers below were reproduced with the audit verifier (own code; the
packet verifier was rerun and agrees on its sections).

**Truth searches ([G]).** Singleton-fibre primitive words and hits:
`(4,2,16)`: 1040 kept, 0 triple-balanced; `(5,2,16)`: 3955, 0;
`(7,2,20)`: **95970 kept, 92209 distinct cycles tested, 0 triple-balanced**
— the headline `(7,2,20)` row reproduces exactly. Repair R-S6: the note's
`(4,2,16)`/`(5,2,16)` "cycles tested" entries `15292`/`30678` count a
vertex cycle once per parallel spectrum arc (the packet verifier's `[G]`
builds adjacency from the window list with repetitions); the distinct
edge-type counts are **1232** and **5126** (audit `[G]`), which is the
convention the `92209` entry already used. Kept counts and zero hits are
unchanged under either convention (duplicates only retest the same cycle).

**Pair tables ([E]).** `(5,2,18)`: 12 pairs, histogram
`12(1), 13(2), 14(3), 15(4), 16(2)`, degree-4-equal 0. `(6,2,18)`: 21 pairs,
histogram `4(1), 6(1), 7(2), 8(2), 10(1), 16(2), 17(4), 18(8)`, degree-4-equal
0. `(7,2,16)`: 6 pairs, `0(1), 2(1), 4(2), 8(2)`, degree-4-equal 0.
`(7,2,24)`: 386 pairs, degree-4-equal 0. `(8,2,22)`: 75 pairs,
degree-4-equal 0. No pair shares exactly one vertex in any row.

**Complete `B(2,5)` universe ([H]).** Direct enumeration gives 30176
simple cycles on the **32** vertices of `B(2,5)` (repair R-S7: the note
said 1024). Equal normalized degree-`2,3` pairs with `gcd > 1`: **29384**,
none sharing exactly one vertex, minimum shared vertices **4** (the unique
such pair is edge-disjoint). Degree-4-equal pairs: **336**, all sharing at
least one edge, and all 336 separate at degree 5. Fibre quotients at
`(1,1)`, `t_w prod(out-1)!/prod c! = t_w / 2^{shared edges}` (computed by a
contracted two-cycle determinant, validated against the full Laplacian
determinant on both extremal pairs, `[H14]`): exact minimum **4** over all
29384 pairs and exact minimum **2048** (`= 2^11`) over the 336
degree-4-equal pairs — so no equal-`2,3` pair at `(1,1)` is a singleton
candidate, as the note claims. Shared-one pairs at degree 2 only, complete
in this universe: **2**, neither degree-3 equal.

**Shared-one scans ([I], [J]).** Degree-2-equal shared-one pairs, none
degree-3 equal: `(6,2,18)` 2, `(7,2,16)` 82, `(8,2,18)` 694, `(9,2,18)`
2172, `(10,2,20)` 8754, complete `(6,2,32)` 2, DNA `(4,4,12)` **24** (from
892682 simple cycles of `B(4,3)` of length `<= 12`). The `L = 6` pair
`0001011 / 0001101` shares exactly one vertex, `gcd = 7`, has equal
degree-2 and unequal degree-3 marginals ([F] of both verifiers), so a
degree-2-only proof of the exclusion is indeed refuted, as claimed.

**Constants ([A]).** `alpha = 59/56`, `V4max = 16 alpha^8 + 1/4`,
`C' = 1252698796`: `L* = floor(C'/(560 V4max)) = 91154` exactly, and the
`L = 400` triple (`V3max = 9 alpha^6 + 1/4`) and quadruple thresholds are
`< 1`. These are imported constants (x7-balance / x7-o1-tb cuts) used at
their audited values; the audit recomputes the arithmetic only.

## 5. Scope — PASS

The note claims no closure: Conjecture 5.1 and Conjecture 5.2/5.2+ are
labelled open, the reduction is conditional, O1 stays OPEN, milestone 2,
Lean and the manuscript are untouched, and no other leaf is upgraded (the
gap-map entry records progress only). Imports are used at audited scopes:
the Euler-fibre identity and BEST form from r0 Theorem 3.4 (with the
`per(T)` correction already in the r0 audit), the r0 two-petal algebra
(items (2)-(3) only, see Sec. 3 above), the bouquet fibre from x7-o1-arm
Theorem 2.4, and the constants `Q <= 1021`, `C = 2^4149` exactly as imported
from the audited composition. The `L* = 91154` cutoff is used only as the
imported threshold arithmetic above.

## 6. The packet verifier — PASS with repairs

Rerun: `OK 75 checks passed` (~37 s). Inspection of its 75 checks:

* `[A]` (40 checks: 4 constant checks + 36 necklace instances): non-vacuous
  and correct; necklace counts by the Burnside formula against the claim.
* `[B]` (11): exact Euler enumeration of the bouquet, `L = 4` pair and
  `L = 6` mechanism, with shared-vertex and edge-disjointness assertions;
  values `1, 2, 2, 10, 4, 164` all reproduce. Its `fibre_words` accepts a
  `cap` argument it never uses — harmless here (all fibres are small) but
  the cap does not make any check cheaper or vacuous.
* `[C]` (5): the `m2` numerator formula on the bouquet for `(m,m2) = (1,2)`
  plus the no-`m2` failure instance — non-vacuous.
* `[D]` (3): `[D1]` checks only pair-support containment for the `p = 401`
  pair (true but weaker than the equality that holds; see R-S8); `[D2-D3]`
  use the separate `L = 4` unbalanced pair. Not vacuous, but the note's
  attribution of sharpness is corrected by R-S8.
* `[E]` (6): covers `(5,2,18)`, `(6,2,18)`, `(7,2,16)` only — exactly as the
  note's Sec. 6.2/7 state. The `(6,2,32)`, `(7,2,24)`, `(8,2,22)` rows and
  all of Sec. 6.3 are **not** in the packet verifier; they are supplied by
  the audit verifier `[E]`, `[H]`, `[I]`, `[J]`.
* `[F]` (4): the shared-one degree-2-only pair — complete for its claim.
* `[G]` (6): kept counts `1040`/`3955` and zero hits are asserted exactly;
  `tested > 0` is the only tally assertion, and the tally itself counts
  parallel-arc duplicates (15292/30678) — the source of repair R-S6. The
  `(7,2,20)` row is not in the packet verifier; the audit verifier `[G]`
  supplies it (95970 / 92209 / 0, distinct cycles).

No check in the packet verifier is vacuous (every `check` is reached with
a nontrivial condition: explicit fibre sets/counts, exact histograms,
named witnesses). Its limits are coverage (above) and the `[D1]` strength,
both now recorded in the note. The audit verifier (139 checks) has no
shared code with it: different cycle generation (aperiodic necklaces and
minimum-vertex DFS vs brute-force `q^n` masks), integer-rotation signatures
vs `Counter` marginals, distinct edge-type spectrum cycles vs
window-list adjacency, and the contracted-determinant quotients, which the
packet verifier does not compute at all.

## Repairs applied to the note (2026-12-16)

* **R-S1 (Lemma 4.1).** Shared-vertex hypothesis added (counterexample
  `C = 01`, `Y = 23` at `L = 2` with `F = 0` recorded); proof replaced by
  the explicit full-lap construction with run-length recovery; the
  "power of `C` up to rotation" sentence withdrawn.
* **R-S2 (Remark 4.2).** Unsubstantiated "quotients can be `1`"
  parenthetical deleted.
* **R-S3 (Theorem 4.3).** Item (1) cites connectivity for the shared vertex;
  item (3) restated under triple balance; "(and then all higher degrees up
  to `L`)" and "exactly" deleted (all 336 `B(2,5)` degree-4 pairs separate
  at degree 5).
* **R-S4 (Conjecture 5.1).** Parenthetical corrected: triple-balanced
  singleton two-petal truth with `min(m,m2) = 1`, no "`r0 >= 5`" conflation.
* **R-S5 (Conjecture 5.2 / conditional reduction / `t_w`).** Strengthened
  Conjecture 5.2+ stated (all multiplicities); the conditional reduction
  assumes 5.1 + 5.2+; the `t_w` supersession narrowed to `m, m2 >= 2`
  throughout (verdict table, Sec. 5, ledger).
* **R-S6 (Sec. 6.1).** Distinct-cycle tested counts `1232` / `5126`
  replace the parallel-arc tallies `15292` / `30678`; convention stated.
* **R-S7 (Sec. 6.2).** `B(2,5)`: 32 vertices (not 1024); quotient minima
  stated as exact values `4` / `2048`.
* **R-S8 (Sec. 3 / verifier `[D]`).** Packet `[D1]` is containment only
  (equality holds and is checked in the audit); `[D2-D3]` witnesses are the
  `L = 4` pair, not `p = 401` (whose degree-3 witness is offsets `(0,1,3)`,
  pattern `ACA`, counts `1` vs `2`).

Overall for merge into `optimal-noisy`: **PASS with repairs** R-S1-R-S8 (applied on this branch to [x10-o1-share-506.md](x10-o1-share-506.md); every packet item passes after the repairs, the finite evidence reproduces exactly on the independent verifier [verify_506_x10_o1_share_audit.py](verify_506_x10_o1_share_audit.py) (139 checks), and O1 stays OPEN)
