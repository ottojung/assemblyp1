# Independent audit of `x10-o4-sep2-506.md`: an order-5 family on a three-letter subclass, the homometry reduction and the exact censuses (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O4, E22)

Status: **independent audit; PASS with repairs R-O4S2-1--R-O4S2-6**
(applied on this audit branch; the repaired note is not re-audited). O4 stays
**OPEN**, E22 stays **OPEN**, `(Info-Upper)` stays a **conjecture**, no leaf is
upgraded and milestone 2 is not complete. Exactly `eps = 1/20` symmetric
substitution; no other noise rate is considered.

Session 50, 2026-12-21, branch `research/506-s50-o4sep2audit-20261221`, based
on `origin/research/506-s50-o4sep2-20261221` at `207977cb` (the signed target
commit `acf467c9` plus the merge of `origin/optimal-noisy`) with
`origin/optimal-noisy` (`0e052c9a`) merged first (it is an ancestor of the
target). I did not write the audited note and I did not reuse its verifier
code: my verifier is

[verify_506_x10_o4_sep2_audit.py](verify_506_x10_o4_sep2_audit.py)

(standard library only, exact integers and `Fraction`s, written from the
definitions; exact whole-line pins of the note, statement-level note
mutations, and a mutation block that runs the packet verifier on copies).

Audit target: [x10-o4-sep2-506.md](x10-o4-sep2-506.md) at
`origin/research/506-s50-o4sep2-20261221` (`207977cb`, packet commit
`acf467c9`), companion verifier
[verify_506_x10_o4_sep2.py](verify_506_x10_o4_sep2.py), and the O4 entry of
[m2-gap-map-506.md](m2-gap-map-506.md).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506;
milestone 2; exactly `epsilon = 1/20`; primitive circular singleton
own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length
`L`; the estimator gets neither `h` nor `B`; `N_A <= C N*(B,L,delta)`
uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)`).

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | Theorem 4.1: for every `k >= 2` the full order-`k` profile separates every circular DNA word with at most three letters, two letters of multiplicity `<= k` and aperiodic cross-difference multiset; hypotheses exactly what the proof uses, none missing or vacuous | **PASS with repair R-O4S2-1**. The proof is correct: Lemma 4.1 recovers each small-multiplicity position set from its `m_z`-deck, Lemma 4.2 pins the relative translation from the two-point `(a,b)` entries, and three letters make the rest the complement. Every hypothesis is used: `k >= 2` (two-point entries), `at most three letters` (complement), `m_a, m_b <= k` (the `m_z`-deck), aperiodicity (relative translation). None is vacuous: the corollary's `S` satisfies all of them. Two hypotheses were missing: `k <= L` (the theorem is false without it: `L = 2`, `k = 5`, `X = AC`, `Y = AA`) and `a != b` (Lemma 4.2 uses the `(a,b)` pair entries). Exhaustive checks at 9 default and 5 long small cases found no violation of the repaired statement. |
| 2 | Corollary 4.2: at `k = 5` this covers the audited `L = 2000` collision pair; the instance satisfies every hypothesis exactly | **PASS**. `S` uses `A, C, G` only; `m_C = m_G = 4 <= 5`; `P - P` has `0` with multiplicity `4` and the twelve nonzero differences once, so `Delta = 50 + (P - P)` has a unique multiplicity-`4` element and is aperiodic (checked for every `t in Z_2000`); `k = 5 <= 2000 = L`. |
| 3 | Theorem 2.1: separation of a class is exactly the absence of non-congruent `k`-homometric pairs | **PASS with repair R-O4S2-2**. The first sentence is correct (and is the form the Result and ledger use). The "more generally" clause was **false**: at `L = 5`, `K = {AAAAC, AAACC}` has no `2`-homometric pair, yet the single entry `T_{(0,1)}(A,C)` gives `1` in both and does not separate `K`. Narrowed to the true implication. |
| 4 | Theorem 3.3: a `k`-homometric pair of finite sets would inherit to `k`-homometric `H_10` words | **PASS with repairs R-O4S2-3, R-O4S2-4**. The inheritance argument is correct in outline (Lemma 3.1 -> marker correlations -> Lemma 3.2), and I checked it end to end at `k = 2` with the classic homometric pair `{0,1,4,10,12,17}` / `{0,1,8,11,13,17}`: at `L = 101` the two words are primitive, in distinct classes, with equal counts and equal labelled pair counts at every lag. But Lemma 3.1 is false for non-direct sums (at `C = {0,7}` the set correlations differ, `4` vs `3` at `(-8,-7)`, while the multiset correlations agree), so directness is now a hypothesis; and the marker disjointness needed for the word `S` to exist was implicit. |
| 5 | Every exact computation: verifier rerun (default, `--mutations`, `--long`, both); the order-5 pattern `(C,C,C,A,A)` at `(0,100,400,500,700)` with margin exactly `1`; the dilation family not blind; the exhaustive censuses; recompute a meaningful part with own code | **PASS**. The packet verifier reruns at `2083` / `2096` / `2087` / `2100` checks. My independent implementation reproduces every count: `T = 1` vs `0` (margin `1`), `CCCC` `1` vs `0`, `CCCCC` `0` vs `0`, the projection identity; all `31984` pair counts, `D_9 = D_10`, `19` distinct 9-mers with minimum `4`; the dilation family with differing lags `22, 20, 24, 24` and first lag `50`; the censuses `(1024,0)`, `(16384,0)`, `(4096,0)`, `(16384,0)`, `(262144,0)`, `(35,0)`, `(5005,0)`, `(19448,0)` and the pair-deck base case `(29,7)`. No discrepancy. |
| 6 | Imports: every imported statement at its audited scope, in repaired form; no claim removed by an earlier audit reintroduced | **PASS with repair R-O4S2-6**. Each of the ten imports is a named merged statement with its review, used at the repaired scope: slice Theorem 5.1 (R-O4SL-1--7), ho2 Theorem 2.3 (R-O4H2-1--6), ho Theorem 2.5 (R-O4H-1--9), x10-res Section 7 (F10/F12), the anchor/decoder definitions, composition3 P/V, `Psi_long` SG-ALL (E20), E23 open. No removed claim reappears. The `(I-SPEC)` row mis-cited the section defining `H_10`; corrected. |
| 7 | Failed approaches recorded, not used; none retried as stated | **PASS**. Pair-only, `10`-mer plus fixed lags, order-3 as a whole-piece closure, order-5 refutation by search and dilation are recorded in Section 9 and used only as refutations/context. The dilation computation is a documented failure, and I independently confirmed its conclusion (`N_d(S^(a)) = N_{ad}(S)` differs at `22, 20, 24, 24` lags), so it is no blind pair. |
| 8 | Scope: O4 and E22 OPEN, whole-piece order-5 separation neither proved nor refuted, milestone 2 not complete, exactly `eps = 1/20`, no new axiom, sorry or admit | **PASS**. Every scope statement is in the note, no label is upgraded, exactly `eps = 1/20`, no Lean file and no `axiom`/`sorry`/`admit` in the note or either verifier. |
| 9 | The verifier: counts pinned, block failures fatal, exact parsing (not substring), non-vacuous; at least 10 further mutations including statement-level ones | **PASS with repair R-O4S2-5**. Counts are asserted and fatal blocks are real. But `[I]` is a list of substring pins: all `17` statement-level note mutations I tried survive it (e.g. `at most three` -> `four` letters, `aperiodic` -> `periodic`, `16 x 1999 = 31984` -> `32000`, `E22 stays OPEN` -> `CLOSED`, a census range). The `[H]` "fabricated pair" base case compares a word with itself (vacuous). Of `9` parameter mutations of the verifier, all are caught; `2` weakening mutations (a shortened period list, a dropped primitivity conjunct) survive, as expected for checks that are true. Exact parsing is supplied by my verifier. |
| 10 | The gap-map update: accurate, labelled unaudited, no label upgraded | **PASS**. The paragraph is labelled **unaudited**, cites the note and keeps O4/E22 **OPEN**. Its `k >= 2` and `p <= 14` / `p <= 9` ranges are corrected to the exact statements (`2 <= k <= L`; the listed lengths, no monotonicity). This audit appends its paragraph and the `AUDIT-STATUS` below. |

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-O4S2-1-R-O4S2-6 (applied on this audit branch); every packet item passes after the repairs, the repaired note is unaudited, and O4 stays **OPEN**.>>

## 1. What I read, what I imported, what I re-derived

I read the scope lock, the O4 and E22 entries of the gap map, the target note
and verifier, and the merged sources it cites or that constrain it: the
O4 slice note and review (R-O4SL-1--7), the O4 order-3 note and review
(R-O4H2-1--6), the O4 higher-order note and review (R-O4H-1--9), the anchor
note with its reaudit, the x10-decoder note (Section 2 and 6.2), the x10-res
note with its audit (F1-F15), composition3-promise Sections 1-3 and 6.4, the
guard-long note with its audit (SG-LONG, SG-2L, SG-ALL), and the earlier O4
notes with their reviews. I re-derived every new statement from the read law
or from the quoted imports; no unaudited statement is used as a premise in my
checking.

Labels used here: **proved here** (a new argument in this review), **PASS**
(the target's claim is correct at the stated scope), **repaired** (the claim
was wrong or incomplete as stated and is narrowed to what is proved),
**computed exact** (exact bounded computation, evidence only).

## 2. The Result, claim by claim

| Result claim | Verdict | Detail |
|---|---|---|
| Goal 1: Theorem 4.1 / Corollary 4.2, `k >= 2`, three letters, two small multiplicities, aperiodic `Delta` | **PASS with R-O4S2-1** | Correct after `2 <= k <= L` and `a != b`; `S` is an instance (item 2). |
| Goal 1: Theorem 2.1, separation = absence of homometric pairs | **PASS with R-O4S2-2** | First sentence correct; the general clause is narrowed. |
| Goal 1: Theorem 3.3, set homometry inherits to `H_10` | **PASS with R-O4S2-3, R-O4S2-4** | Outline correct; directness and marker disjointness added. |
| Goal 1: censuses find no non-congruent `5`-homometric word/set in the ranges; not refuted | **PASS** (computed exact) | Every census reproduces, including the `(29,7)` base case showing the order-2 deck is weaker. |
| Goal 2: O4/E22 stay OPEN, no leaf upgraded, `(Info-Upper)` a conjecture | **PASS** | Matches the scope lock and the gap map. |

## 3. The Ledger, row by row

| Ledger row | Verdict | Detail |
|---|---|---|
| Question | PASS | Exactly the packet's question at `eps = 1/20`, O4/E22, first piece, `B = L`. |
| Result | PASS | It summarizes the actual content: the family theorem with its subclass, the two reductions and the computed obstructions; no closure is claimed. |
| Epistemic class | PASS | Analytical note, computed-exact evidence, not Lean-checked, unaudited - accurate at the target commit. |
| Assumptions | PASS | Exactly `eps = 1/20`; the scope lock; the slice; `u >= 3`; Definition P/V; the imports at audited scopes with repairs in force. |
| Evidence | PASS | Sections 2-4 are proofs, Sections 5-7 and the verifier blocks are computations. |
| Failed approaches | PASS | All five are real, recorded and not used as closures. |
| Recommended next packet | PASS | The audit it names is this one; the remaining alternatives (construct a 5-homometric pair, or prove none exists, or the `E <= 1` intersection, or O5 / `B > L`) are the right ones. |
| Branch and commit | PASS | The branch is `research/506-s50-o4sep2-20261221`; `origin/optimal-noisy` is its merge base. |

## 4. The mathematical audit

### 4.1 Theorem 4.1 (item 1) -- PASS with R-O4S2-1

**Statement (repaired).** Let `2 <= k <= L` and let `X` be a circular DNA word
of length `L` using at most three distinct letters with two distinct letters
`a, b` of multiplicity `<= k` and aperiodic `Delta = {beta - alpha}`. Then
every `Y` of length `L` with the same order-`k` profile is a rotation of `X`.

**What the proof uses.**
- Lemma 4.1 (`m_z-deck`): for each `j <= k` and each `j`-tuple `e`, fix a set
  `E` of `k - j` further offsets and sum `T_{e u E}(p; X)` over the letters
  `p` on `E`. Each `x` with `x + e subset Z` contributes exactly once (its
  letters on `E` are fixed), so the sum is `Corr_Z(e)`. This needs `k <= L` to
  have the offsets, and `m_z <= k` to have the deck.
- The `m_z`-deck determines `Z` up to translation: the sorted gaps `e` of `Z`
  give `Corr_Z(e) = 1`; a `Z'` with the same deck has `Corr_{Z'}(e) = 1`, so
  `Z'` contains a translate of `Z`, and the deck's total mass `m_z!` forces
  `|Z'| = m_z`.
- Lemma 4.2: the two-point entries with letters `(a,b)` at lag `d` give
  `|A cap (B - d)| = #{b - a = d}`; a translation by `t_b - t_a` is a period of
  `Delta`, and aperiodicity forces it to vanish. This needs `a != b` and
  `k >= 2` (project the order-`k` profile to order `2`).
- Three letters: the positions outside `A u B` are forced by the letter
  counts, so `Y = X + t_a`.

**Missing hypotheses.** `k <= L` and `a != b` (now added). The theorem is
**false** without `k <= L`: at `L = 2`, `k = 5`, the words `AC` and `AA` have
the same empty order-`5` profile (there are no `5` distinct offsets in `Z_2`),
`AC` satisfies the remaining hypotheses (`m_A = m_C = 1`, `Delta = {1}`
aperiodic in `Z_2`), and `AA` is not a rotation; the same happens at `L = 3`
with `AAC` and `ACC`.

**Non-vacuity.** `S` of Section 5 satisfies every hypothesis at `k = 5`.
Exhaustive verification of the repaired statement: the order-`k` deck groups
all `alpha^L` words, every group with a word satisfying the hypotheses must
be a single rotation class. Cases checked: `ACG` at `(L,k) = (4,2), (4,3),
(5,2), (5,5), (6,2), (6,3), (6,5)` and `ACGT` at `(5,2), (5,4)`, plus
`ACG (7,3), (8,2), (7,5)` and `ACGT (6,2), (6,5)` with `--long`: no violation.
The hypotheses are also satisfiable with a periodic `Delta` excluded: at
these sizes no non-rotation collision with a periodic `Delta` was found (a
search, not a claim of necessity).

### 4.2 Corollary 4.2 (item 2) -- PASS

`S` is built from Definition 5.1 at `L = 2000`: `C` at
`P = {0,100,400,600}`, `G` at `P + 50`, `A` elsewhere. Checked exactly:
three letters; `m_C = m_G = 4 <= 5`; `P - P` is `0` four times and each of
`+-100, +-200, +-300, +-400, +-500, +-600` once; `Delta = 50 + (P - P)` has
the unique multiplicity-`4` element `50`, so any period `t` fixes it and is
`0` mod `2000` (also checked directly for all `t in 1..1999`); `5 <= 2000`.
So `S` is an instance of the repaired Theorem 4.1 and its order-`5` deck is
injective on the class. This does not separate the whole piece (the note says
so).

### 4.3 Theorem 2.1 (item 3) -- PASS with R-O4S2-2

The full-profile statement is correct: equal full profiles is exactly
`k`-homometry, and separation is injectivity on classes. The general clause
was false as written; the counterexample is above (R-O4S2-2) and is checked
in block [H] of my verifier. The true implication ("a separating family
leaves no `k`-homometric pair") is what the note's later arguments use.

### 4.4 Theorem 3.3 (item 4) -- PASS with R-O4S2-3, R-O4S2-4

- Lemma 3.1: the expansion
  `1_{C+D} = sum_c 1_D(. - c)` is an identity of indicators only for direct
  sums; then the `k`-point correlation is a sum of `Corr_D` at shifted
  tuples. Without directness the identity computes the multiset correlation:
  at `C = {0,7}` the set correlations of the classic pair differ (148 tuples,
  e.g. `4` vs `3` at `(-8,-7)`) while the multiset correlations agree. The
  hypothesis is added and the counterexample is in block [I].
- Lemma 3.2: I checked the expansion identity for every profile entry
  exhaustively at `L = 13`, `k = 4` (every entry) and on a sample at
  `L = 101`, `k = 5`. Each expanded term is a labelled correlation, and
  `1_M = 1_{lambda=C} + 1_{lambda=G}` makes the unlabelled `in M` conditions
  label sums.
- The marker-set correlation step is inclusion-exclusion on
  `1_{P u (P+50)} = 1_P + 1_{P+50} - 1_P 1_{P+50}`, so each term is a
  correlation of `P` at shifted tuples; it is correct even with overlaps.
  But the labelled word `S` exists only when the `C` and `G` markers are
  disjoint; that hypothesis is added (R-O4S2-3).
- End-to-end instance (block [I]): `D = {0,1,4,10,12,17}`,
  `D' = {0,1,8,11,13,17}` (2-homometric, non-congruent, not 3-homometric),
  `C = {0}`, `L = 101`: the words are primitive, in distinct classes, with
  equal letter counts and equal labelled pair counts at every lag. This
  confirms the mechanism at `k = 2`.

### 4.5 The exact computations (item 5) -- PASS

Every displayed exact claim was recomputed from scratch (my own code, no
shared functions):

| Claim | Independent value |
|---|---|
| read law `19/20 + 3/60 = 1`, `19/20 - 1/60 = 28/30` | exact |
| `S`, `S'` counts `(1992, 4, 4, 0)`; `D_9 = D_10`; `19` distinct 9-mers, min `4`, `A^9` `1928` | exact |
| all `16 x 1999 = 31984` labelled pair counts equal at every lag; primitive; distinct classes | exact |
| `T_{(0,100,400)}(CCC) = 1/0`, `GGG = 1/0`, `CCG = 0/0` | exact |
| `T_{(0,100,400,500,700)}(CCCAA) = 1/0`, margin `1`; `CCCC = 1/0`; `CCCCC = 0/0` | exact |
| projection: sum over the two extra letters equals the triple count | exact |
| `Delta = 50 + (P-P)` aperiodic in `Z_2000` | exact |
| dilation `a = 3,7,9,11`: unit, distinct class, equal 9-mer spectrum, non-loop out `8`, no unique 9-mer, fold defects `16`, differing lags `22,20,24,24`, first `50` | exact |
| censuses (default and `--long`) | `(1024,0)`, `(16384,0)`, `(4096,0)`, `(16384,0)`, `(262144,0)`, `(35,0)`, `(5005,0)`, `(19448,0)`, pair deck `(29,7)` |

### 4.6 Imports (item 6) -- PASS with R-O4S2-6

The ten rows are used at their repaired scopes (see the verdict table). I
checked each source: composition3 Sections 1.1, 1.2, 3.2 and 4 (Definitions
P/V, `C_506`, `H_10`, `N*`; `H_10` is defined in Section 4, not 1.1, so the
`(I-SPEC)` source is now "Sections 1.1 and 4"); the anchor Sections 2/5.2 with
the reaudit; x10-decoder Sections 2 and 6.2; x10-res Section 7 with F10/F12;
slice Theorem 5.1 with R-O4SL-1--7; ho2 Theorem 2.3 with R-O4H2-1--6 (in
particular the `10`-mer-plus-pairs scope of R-O4H2-4 is respected in Section
9); ho Theorem 2.5 with R-O4H-1--9 (R-O4H-3's enlarged `p` choice); SG-LONG
and SG-2L with their audits; E23 open with R-GATE-1. No claim removed by an
earlier audit is reintroduced (no `Psi_U` route, no general `10`-mer clause,
no `M = O(1)`, no one-defect rigidity).

### 4.7 Failed approaches (item 7) -- PASS

All five are recorded and none is used as a premise. The dilation route is
retried only as recorded: I reproduced `N_d(S^(a)) = N_{ad}(S)` and the
differing-lag counts, so the family is broken by pair counts and yields no
blind pair. The family theorem is explicitly not a closure.

### 4.8 Scope (item 8) -- PASS

O4 and E22 stay **OPEN** in the tree, the E22 entry, the O4 entry and the
note; whole-piece order-`5` separation is neither proved nor refuted;
milestone 2 is not claimed; exactly `eps = 1/20`; no new axiom, `sorry` or
`admit` (there is no Lean change at all), and no general lower bound.

### 4.9 The verifier (item 9) -- PASS with R-O4S2-5

Reruns: `2083` default (16.6 s), `2096` with `--mutations` (19.0 s), `2087`
with `--long`, `2100` with both. The totals are asserted before `OK` is
printed and every block failure calls `fail` (non-zero exit). The computed
blocks `[A]`-`[G]` are genuine exact computations and the hash bucketing is
sound (a 64-bit digest followed by an exact split of every bucket with two or
more members cannot create or hide a group).

Defects: `[I]` is substring matching after whitespace normalization, not exact
parsing; all `17` statement-level note mutations I tried survive it (they are
caught by my exact line pins). The `[H]` self-comparison
`circular_deck("AACCAC", 3) == circular_deck("AACCAC", 3)` is vacuous, and
`[H]` mixes real mutations with base cases that are asserted *not* to be
caught (the `CCG` pattern, the shifted fifth offset). Of `9` parameter
mutations of the verifier all are caught (`19/20 + 3/6`, `DELTA = 49`,
`P0` moved, census count, `19 -> 18` distinct 9-mers, first lag, counts,
dropping `a = 11`, the pinned total); `2` weakening mutations survive (a
shortened period list and a dropped primitivity conjunct), which is expected
because the weakened checks remain true.

### 4.10 The gap map (item 10) -- PASS

The added paragraph is labelled **unaudited**, cites the note, keeps O4 and
E22 **OPEN** and upgrades nothing. After R-O4S2-1 its `k >= 2` is corrected to
`2 <= k <= L`, and its `p <= 14` / `p <= 9` to the listed lengths (the note
claims no monotonicity in `p`). The counts, the margin, the dilation summary
and the census summary match my computations. This audit appends its own
paragraph and `AUDIT-STATUS`; no label is upgraded.

## 5. Repairs applied to the note

- **R-O4S2-1.** Lemma 4.1 and Theorem 4.1: add `L >= k` / `2 <= k <= L`, and
  Theorem 4.1: `a, b` distinct. Without `k <= L` the theorem is false
  (`L = 2`, `k = 5`, `AC` vs `AA`). Corollary 4.2 is unaffected
  (`5 <= 2000`).
- **R-O4S2-2.** Theorem 2.1: the general clause "`F` separates iff every
  `k`-homometric pair differs on `F`" is false
  (`L = 5`, `K = {AAAAC, AAACC}`, `F = {T_{(0,1)}(A,C)}`); narrowed to the
  true implication. The full-profile sentence is unchanged.
- **R-O4S2-3.** Theorem 3.3: add the disjointness of the `C` and `G` marker
  sets (otherwise the word is not defined).
- **R-O4S2-4.** Lemma 3.1: add directness of the sums; without it the lemma
  is false (`C = {0,7}` with the classic homometric pair). Theorem 3.3
  inherits the hypothesis.
- **R-O4S2-5.** Verifier: `[I]` is a list of substring pins, not exact
  parsing; the `[H]` base case is self-comparison. The computed blocks and
  pinned totals are sound.
- **R-O4S2-6.** The `(I-SPEC)` source row now cites composition3 Section 4
  for `H_10` (Section 1.1 does not define it).

## 6. Evidence from my verifier

[verify_506_x10_o4_sep2_audit.py](verify_506_x10_o4_sep2_audit.py) (standard
library only; exact integers/Fractions; no randomness; no floating point;
every block fatal; per-block counts pinned; peak memory checked to be under
`1.5` GB):

| Mode | Checks | Time | Peak |
|---|---|---|---|
| default | `18799` | about `48` s | `22` MB |
| `--mutations` | `18906` | about `7` min | `22` MB |
| `--long` | `18813` | about `5.5` min | `84` MB |
| `--mutations --long` | `18920` (exact sum `18813 + 51 + 56`) | not completed as one process in this session (about `13` min requested; the harness ended the call in `[K]`); both modes pass separately | `84` MB |

Blocks: `[A]` read law; `[B]` the displayed pair rebuilt and checked;
`[C]` triple/five-point counts with the projection identity; `[D]` the
cross-difference multiset; `[E]` dilation; `[F]` censuses with independent
engines; `[G]` Theorem 4.1 (exhaustive small cases and the `k > L`
counterexample); `[H]` Theorem 2.1; `[I]` Lemmas 3.1/3.2 and Theorem 3.3;
`[J]` exact whole-line parsing of the note (with a statement-level mutation
block under `--mutations`); `[K]` the packet verifier's mutations and its
pinned statement-level survivors; `[L]` scope pins.

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O4S2-1-R-O4S2-6 (applied on this audit branch); every packet item passes after the repairs, the repaired note is unaudited, and O4 stays **OPEN**.
