# Independent audit of `x10-o4-k4-506.md`: the exact reduction, the order-4 deck searches and the unit-class separation (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O4, E22)

Status: **independent audit; PASS with repairs R-O4K-1--R-O4K-11**
(ten applied to the note on this audit branch, R-O4K-10 recorded; the
repaired note is unaudited). O4 stays **OPEN**, E22 stays **OPEN**,
`(Info-Upper)` stays a **conjecture**, no leaf is upgraded and milestone 2 is
not complete. Exactly `eps = 1/20` symmetric substitution; no other noise rate
is considered.

Session 50, 2026-12-21, branch `research/506-s50-o4k4audit-20261221`, on
`origin/research/506-s50-o4k4-20261221` at `9d50d323`. `origin/optimal-noisy`
(`a8d890e8`) is already an ancestor through the merge `277836ef`, and this
audit session merges `origin/optimal-noisy` at `86c20c2c`. I did not write the
audited note and I did not reuse its verifier code: my verifier is

[verify_506_x10_o4_k4_audit.py](verify_506_x10_o4_k4_audit.py)

(standard library only, exact integers and `Fraction`s; my own anchored decks,
difference multisets, polynomial gcd/rank routines, word profiles and exact
whole-line note pins, with `17` built-in statement-level mutations).

Audit target: [x10-o4-k4-506.md](x10-o4-k4-506.md) at
`origin/research/506-s50-o4k4-20261221` (`9d50d323`, earlier commits
`4f50b385` and the merge `277836ef`), companion verifier
[verify_506_x10_o4_k4.py](verify_506_x10_o4_k4.py), and the O4/E22 entries of
[m2-gap-map-506.md](m2-gap-map-506.md).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506;
milestone 2; exactly `epsilon = 1/20`; primitive circular singleton own-length
`L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching allowed;
`n` iid uniform-start oriented reads of common length `L`; the estimator gets
neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`, including
preprocessing and output). The packet works in the slice `B = L` (`h = L`) and
touches only the `B = L` decoder remainder E22 of leaf O4.

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | Lemma 3.1 split: a unit is aperiodic; the converse fails (`{0,1}` in `Z_8`) | **PASS with repair R-O4K-3** (wording of the (ii) proof). Both statements are exact and re-derived: for every subset of `Z_8` and `Z_10`, a unit is aperiodic (checked exhaustively); `{0,1}` in `Z_8` is aperiodic, is not a unit, and `x^8 - 1 = (x+1)(x-1)(x^2+1)(x^4+1)`; there are aperiodic non-units in both groups. The repaired (ii) proof states the factorization instead of the garbled "at `x = -1` vanishes while `1 + x` does too". |
| 2 | Theorem 3.1 and Proposition 3.4 assuming a unit letter class: every use covered, nothing else broke | **PASS with repairs R-O4K-1, R-O4K-4** (and R-O4K-5 for the witness remark). The two theorem statements are correct and their proofs use only the unit hypothesis (the `m_c <= 4` pinning needs only the order-4 deck; `A_c^{-}` is a unit; `A_b` aperiodic follows from Lemma 3.1(i)). But six summaries still asserted the old, false aperiodic hypothesis: the title, the Result bullet, which also cited a nonexistent "Lemma 3.2" for "aperiodic is equivalent to invertible", the Section 3 heading, the Section 5 summary, the split-shift failed-approach bullet and the ledger Result. All are narrowed to the unit hypothesis. No other use broke. |
| 3 | The exact reduction and the exhaustive searches: ranges, counts, small-class separation; recompute a meaningful part | **PASS with repairs R-O4K-2** (Lemma 2.3's missing disjointness hypothesis), R-O4K-9 (Definitions 1.1 size condition) and R-O4K-11 (the `L = 8` census sentence). Theorems 2.1, Lemma 2.2 and the marker mechanism are re-derived; Lemma 2.3 as stated is ill-defined when `P cap (P + sigma) != empty`, and the repaired statement adds both disjointness conditions (my verifier checks the overlap at `sigma = 1` and the lift at `sigma = 8`, which is `2`-homometric, non-congruent and not `3`-homometric). The searches are recomputed independently: all `63` rows of Section 4.1 (`691134` translation classes, `0` non-congruent pairs), the `m = 5` extension to `R = 40` quoted in Conjecture 3.3 (`615504` more classes, `0`; the packet verifier does not run it), the word censuses (`65532`, `59046`, `177144` words in non-singleton order-2 classes, `0` pairs) and the split-shift search (`108`/`946`/`2460` `s`-periodic shifts at `L = 10, 12, 14`, all congruences, `0` non-congruent candidates, `0` real hits). My own brute-force code (full `4`-deck over all subsets, no pruning) also finds `0` non-congruent pairs for the sets `(R,m) = (10,5), (12,6), (16,8)` and for the words `(L,q) = (6,3), (8,2), (8,4)`. The small-class separation steps are checked exactly: the `k`-deck pins a `k`-set for `k <= 4`, the pair-count map is injective exactly for unit classes, and no small word at the tested sizes has a non-congruent `4`-homometric partner with a unit class. |
| 4 | The primitive word `C A^6 G` with non-unit `A`-class | **PASS**. `C A^6 G` (length `8`) is primitive, its `A`-class is `{1,...,6}`, which is aperiodic and not a unit (`1 + x` divides `x + ... + x^6`), so the unit hypothesis of Theorem 3.1 is genuinely stronger than aperiodicity even for primitive `H_10` words. My verifier checks primitivity, aperiodicity, non-invertibility and the exact division. This is the witness Remark 3.5 now records (R-O4K-5 replaced the wrong explanation "the other letters break the word's period"). |
| 5 | The one-defect mechanism recorded as a failed route, not used | **PASS**. It is recorded only in Section 6 ("Limitations and failed approaches"); no theorem, ledger Result or search uses it. I did not treat it as a theorem: the audited `x10-o4-ho-506.md` refuted its unconditional rigidity form (R-O4H-1), and the bullet is a heuristic, not a proved statement. Its `NP1-home` sentence is correct: `COVER_anchor = (H_V u H_ACAG^bal) u NP1-home`, so `RES cap NP1-home = empty` (x10-decoder §2). |
| 6 | Every exact computation: rerun the verifier (`3422` default, `3433 --long`), counts pinned, blocks fatal | **PASS with repair R-O4K-10** (verifier deficiencies recorded). Both modes rerun green at exactly `3422` and `3433` checks (`67`-`94` s default, `24` MB peak RSS, `454` s with `--long`); my independent verifier reruns at `49082` default (`128`-`153` s, `32` MB peak) and `49148` with `--long` (`903` s), everything under a `1.5` GB cap. The total is asserted, every block failure is fatal, and the census counts are pinned. But `[C]` contains two vacuous checks (`scanned >= 0`, `total >= 0`) and does not run the full Section 4.1 table, and `[H]` is substring-based (see item 9). My independent verifier recomputes the claimed ranges and counts. |
| 7 | Imports: every imported statement at its audited scope, in repaired form; no removed claim reintroduced | **PASS with repair R-O4K-1** (the reintroduced aperiodic reading). The five imports are the merged statements with their repairs in force: `(I-PV)` composition3 §1/§1.2/§3.2, `(I-SPEC)` §1.1 (verified: at `h = L` the fibre is the rotation class, so `C_506(L) = H_10(L)` is the primitive length-`L` words), `(I-DEF)` and `(I-PIECE)` from x10-decoder §2/§6.2 (the piece decomposition matches the source verbatim), `(I-RESID)` the order-`3` collision with order `k >= 4` open, whose repaired note is explicitly labelled unaudited. The one reintroduced claim was the note's own pre-repair conflation "aperiodic is equivalent to invertible", refuted by its Lemma 3.1(ii); it is removed from every summary. No claim from the earlier list of removed claims reappears in the five imports. |
| 8 | Scope: O4 and E22 OPEN, `(Info-Upper)` a conjecture, milestone 2 not complete, exactly `eps = 1/20`, no new axiom/`sorry`/`admit` | **PASS**. O4 and E22 stay `LABEL: OPEN`, `(Info-Upper)` stays a conjecture, milestone 2 is not claimed, exactly `eps = 1/20` is used, and no `axiom`, `sorry` or `admit` occurs in the note or in the packet verifier (the audit verifier only searches for their absence). No `k >= 4` collision is claimed. |
| 9 | The verifier: exact parsing (not substring), non-vacuous; at least 10 further mutations including statement-level ones | **PASS with repair R-O4K-10**. The blocks are fatal and mostly non-vacuous, but `[H]` is normalized-substring pins (`norm(text).count(pin) == 1`), not exact parsing, and two `[C]` checks are tautologies. Of `18` further statement-level mutations that I tried on the packet verifier (beyond its own `10`, all of which it catches) `6` are caught and `12` survive: for example "Milestone 2 is complete.", the `Z_11` range `|A| < 9`, the negated Lemma 2.3 disjointness, the `L = 8` word count, the check count `3423` and `R = 40 -> 39`. My audit verifier catches all `18` with exact whole-line block pins. The survivors are mostly prose or verifier descriptions, plus the mathematical range/count/disjointness edits, none of which the packet's substring pins cover. |
| 10 | The gap-map update: accurate, labelled unaudited, no label upgraded | **PASS with repair R-O4K-6** (its pointer to the verifier's ranges is narrowed in the note; the paragraph itself states only verified numbers). The paragraph is labelled **unaudited**, cites the note, keeps O4/E22 **OPEN** and upgrades no label; I recomputed every number it states (`3422`/`3433`, the set ranges and `92378`, the word counts, the split-shift range) and all are accurate. My own `AUDIT-STATUS` is appended below it. |

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-O4K-1-R-O4K-11 (applied on this audit branch); every packet item passes after the repairs, the repaired note is unaudited, and O4 stays **OPEN**.>>

## 1. What I read, what I imported, what I re-derived

I read the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md), the O4 and
E22 entries of [m2-gap-map-506.md](m2-gap-map-506.md), the target note and its
verifier, and the merged sources it cites or that constrain it:
[composition3-promise-506.md](composition3-promise-506.md) §1-§3.2,
[x10-decoder-506.md](x10-decoder-506.md) §2 and §6.2,
[x10-o4-resid-506.md](x10-o4-resid-506.md) with
[x10-o4-resid-506-review.md](x10-o4-resid-506-review.md), and the other merged
O4 notes with their reviews (`pcomp`, `adm`, `np1`, `ho2`, `ho`, `dec`,
`decoder`, `fisher`, `grow`, `hguard`, `info`, `lagpl`, `law*`, `next`,
`nonloc`, `reg`, `sep2`, `seq`, `slice`, `upper`, `wide`). I did not reopen any
of their proofs; I used their audited verdicts as the import boundaries.

Imported: the definitions of `C_506`, `H_10`, `N*`, Definition P/V
(composition3), and the E22 piece decomposition (x10-decoder). Everything
specific to this packet I re-derived or recomputed: the deck/correlation
equivalence, Theorems 2.1 and Lemma 2.2, the marker mechanism, the unit
ring facts, the pinning and forcing steps, and every census.

## 2. Repairs (each applied to the note on this branch)

- **R-O4K-1 (the unit hypothesis, not aperiodicity).** The note's own Lemma
  3.1(ii) says the converse fails, but six summaries still asserted or implied
  "aperiodic". Narrowed in the title; in the Result bullet (`A_c` is "a unit of
  `Q[x]/(x^L - 1)`", and the false parenthetical "Lemma 3.2: aperiodic is
  equivalent to invertible" replaced by "Lemma 3.1: a unit is aperiodic, and
  the converse fails"); in the Section 3 heading ("invertible" instead of
  "aperiodic"); in the Section 5 summary; in the Section 6 split-shift bullet
  ("`C` a unit"); and in the ledger Result. Dated repair note: 2026-12-21,
  independent audit of `9d50d323`.
- **R-O4K-2 (Lemma 2.3).** Added `P cap (P + sigma) = empty` and
  `P' cap (P' + sigma) = empty`; without them the marker word is not defined.
  The proof now says the union `M = P u (P + sigma)` is disjoint.
- **R-O4K-3 (Lemma 3.1(ii) proof).** "`x^8 - 1 = (x+1)(x-1)(x^2+1)(x^4+1)` at
  `x = -1` vanishes while `1 + x` does too" replaced by the exact statement
  "`x^8 - 1 = (x+1)(x-1)(x^2+1)(x^4+1)`, so `1 + x` divides `x^8 - 1`".
- **R-O4K-4 (Theorem 3.1 proof, `m_c = 1`).** The `m_c <= 2` sentence covered
  only `m_c = 2`; `m_c = 1` is now stated (every singleton is a translate of
  every other).
- **R-O4K-5 (Remark 3.5).** "(the other letters break the word's period)" is
  not the reason a class can be non-unit; replaced by the exact witness
  `C A^6 G` at `L = 8`, whose `A`-class is aperiodic and divisible by `1 + x`.
- **R-O4K-6 (Section 7[C], and the `R = 40` sentence).** "a subset by default,
  the full table with `--long`" is false: `--long` adds only `(13,6)`,
  `(14,7)`, `(16,8)`, and the full Section 4.1 table is not run by the packet
  verifier at all (it was checked by this audit instead). The `R = 40`, `m = 5`
  sentence of Conjecture 3.3 is likewise not run by the packet verifier; my
  verifier confirms it (`615504` classes, no pair).
- **R-O4K-7 (Section 7[F]).** "every class in `Z_11` is a unit" narrowed to
  "every nonempty class with `|A| < 10`" (the verifier checks `|A| = 1..9`; in
  fact every nonempty proper class is a unit, including the size-`10` ones,
  while the empty and the full classes are not - I checked all sizes).
- **R-O4K-8 (Section 7[H]).** "exact sentence pins" narrowed to "normalized
  substring pins" (this is what the verifier does).
- **R-O4K-9 (Definitions 1.1).** "equality of `M_k` alone already implies the
  lower ones" needs `|A| = |B| >= k` (for `|A| < k`, `M_k` is empty); the
  Section 4 use has `m >= 5 > k`.
- **R-O4K-10 (verifier deficiencies recorded, not applied to the packet
  verifier).** The packet verifier's `[C]` has two vacuous checks
  (`scanned >= 0`, `total >= 0`), does not run the full Section 4.1 table and
  not the `R = 40` extension, and `[H]` is substring-based; `12` of my `18`
  further statement-level mutations survive it. These are recorded here rather
  than edited because the verifier's total (`3422`/`3433`) is pinned by the
  note; the exact-parsing evidence is the independent verifier, which catches
  all `18`.
- **R-O4K-11 (Remark 3.2).** "the `L = 8` census finds no `4`-homometric word pair
  at all" is false literally (every word is `4`-homometric to itself); the
  census finds no non-congruent pair, which is what the sentence now says.

## 3. Evidence, item by item

**The reduction.** `Theorem 2.1` is the definition of separation on rotation
classes. `Lemma 2.2`: the all-`a` pattern count at `D` is the number of copies
of `D` in `A_a`, and the copy-count function is exactly the anchored `j`-deck,
so equal word profiles give equal letter-class decks. `Lemma 2.3`: with `M`
disjoint, inclusion-exclusion over the `A`-conditions leaves only correlations
of `P` of order at most `j <= k`, equal for `k`-homometric `P, P'`. Checked on
the `Z_8` pair lifted to `L = 16` with `sigma = 8`.

**The small-class separation.** For `k <= 4`, `k`-subsets of `Z_L` (`L = 8..12`)
with equal `k`-decks are translates (exhaustive). For a `4`-set, copy counts
equal iff the sets are congruent (`L = 8..10`, all pairs). For every
`C subset Z_L` with `|C| <= 4` and `L = 8..11`, the pair-count map
`E |-> (N_d(C,E))_d` is injective exactly when `C` is a unit (exact rational
rank of the circulant), which is the algebraic content of Theorem 3.1. As a
falsification of Theorem 3.1, all words for `(L,q) = (4,4), (5,3), (5,4),
(6,2), (6,3), (7,2), (8,2)` were grouped by their exact order-4 profile: there
is no non-congruent pair at all, so a fortiori none with a unit class. Positive
controls: the `Z_8` set pair is `2`-homometric and not `3`; the `Z_12` pair is
`3`-homometric and not `4`; the `k = 3` set census recovers the `Z_12` pair.

**The searches.** Section 4.1: every row reproduced, with the class count
asserted as `binom(R-1,m-1)` and `0` non-congruent `4`-homometric pairs. The
per-row class counts are in my run log; the totals are `691134` for the table
and `615504` for the `R = 25..40`, `m = 5` extension, all with `0` pairs.
Section 4.2: `scanned` counts equal to the number of words in non-singleton
order-2 classes (`65532`, `59046`, `177144`) and `0` non-congruent
`4`-homometric pairs; the positive control at order `3` (the `Z_12` marker
pair) shows the machinery is not blind. Section 4.3: at `L = 10, 12, 14` there
are `108`/`946`/`2460` `s`-periodic cross-difference shifts, every one already
a congruence (no invalid overlapping shift occurs), so no non-congruent
candidate and no real `4`-homometric split shift.

**The packet verifier.** `python3 verify_506_x10_o4_k4.py` -> `OK: 3422 exact
checks passed` (`67`-`94` s, `24` MB peak); `--long` -> `OK: 3433 exact checks
passed (--long)` (`454` s). My independent verifier is
`python3 verify_506_x10_o4_k4_audit.py`: default `OK: 49082 exact checks
passed` (pinned total, `128`-`153` s, `32` MB peak, standard library only);
`--long` `OK: 49148 exact checks passed (--long)` (`903` s). Both `--long`
totals were observed in a single process in this session, under a `1.5` GB
virtual-memory cap.

**The note's Result bullets and ledger rows.**

| Note part | Claim | Verdict |
|---|---|---|
| Result 1 | the exact reduction (Theorem 2.1, Lemmas 2.2, 2.3) | **PASS with R-O4K-2** (Lemma 2.3 needs the disjointness hypothesis) |
| Result 2 | the separation theorem (Lemma 3.1, Theorem 3.1) | **PASS with R-O4K-1, R-O4K-3, R-O4K-4** |
| Result 3 | the exhaustive searches | **PASS with R-O4K-6, R-O4K-11** (descriptions only; every number reproduced) |
| Result 4 | what remains | **PASS** |
| Ledger Question | a `k >= 4` collision in the piece, or a proof that none exists | **PASS** |
| Ledger Result | neither obtained; the proved and computed parts listed | **PASS with R-O4K-1** |
| Ledger Epistemic class | analytical note, exact bounded computation, not Lean-checked, unaudited | **PASS** |
| Ledger Assumptions | the scope lock, slice `B = L`, Definition P/V, the imports in repaired form, no removed claim reintroduced | **PASS** (the five imports checked; see item 7) |
| Ledger Evidence | Sections 2-3 and verifier blocks `[A]`-`[H]` | **PASS with R-O4K-10** (`[H]` is substring-based) |
| Ledger Failed approaches | products, unions, swaps, doublings, complements, Legendre pairs, split shifts, census ranges, order `3` | **PASS** |
| Ledger Recommended next packet | decide D4 / a whole-read certificate / the `B > L` slice half | **PASS** |
| Ledger Branch and commit | packet branch, `origin/optimal-noisy` (`125ad215`), signed, ssh URL | **PASS** with a remark: `125ad215` is the original base; the packet branch also merged `a8d890e8` at `277836ef` |

## 4. Scope and labels

O4 and E22 stay **OPEN**; no leaf is upgraded; `(Info-Upper)` stays a
**conjecture**; milestone 2 is not complete; exactly `epsilon = 1/20`; there is
no `axiom`, `sorry` or `admit`. The note's finite searches are evidence only: a
finite census is not a theorem about all `L`, and whether a non-congruent
`4`-homometric pair exists remains **open**.

## Ledger

- **Question.** At exactly `eps = 1/20`, gap-map leaf O4, E22 at `B = L`, first
  piece `RES \ H_R1`: is there a `k >= 4` collision, or a proof that none
  exists; and is the order-`4` deck packet correct and correctly audited?
- **Result.** PASS with repairs R-O4K-1-R-O4K-11. The note's theorems are
  correct with the unit hypothesis; the searches are reproduced in full; the
  main defects were summaries still using the pre-repair aperiodic hypothesis,
  the missing disjointness hypothesis in Lemma 2.3, and a false description of
  the packet verifier's ranges. No `k >= 4` collision is constructed or
  refuted; O4 and E22 stay **OPEN**.
- **Epistemic class.** Independent audit of an unaudited research note:
  re-derived proofs, exact bounded computation as evidence, no Lean.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; the slice
  `B = L`; Definition P/V; the imports at their audited scopes with their
  repairs in force.
- **Evidence.** This review, the independent verifier
  [verify_506_x10_o4_k4_audit.py](verify_506_x10_o4_k4_audit.py), and the
  packet verifier rerun in both modes.
- **Failed approaches.** None new: the note's own failed approaches are
  recorded and unused (higher-order set homometry by products, unions, swaps,
  doublings, complements and Legendre pairs; split shifts; the one-defect
  mechanism). Censuses beyond the listed ranges remain environment-limited.
- **Recommended next packet.** Decide whether a non-congruent `4`-homometric
  pair exists (a new algebraic mechanism, or a proof that the `4`-deck
  determines a set up to translation and hence order-`4` separation of
  `H_10`); or a whole-read certificate for `RES \ H_R1`; or the `B > L` slice
  half (O5).
- **Branch and commit.** `research/506-s50-o4k4audit-20261221`, on
  `origin/research/506-s50-o4k4-20261221` (`9d50d323`) with
  `origin/optimal-noisy` merged (`86c20c2c`); signed commits per `AGENTS.md`.

Overall for merge into `optimal-noisy`: **PASS with repairs R-O4K-1-R-O4K-11; the repaired note is unaudited, O4 and E22 stay OPEN, `(Info-Upper)` stays a conjecture, and milestone 2 is not complete.**
