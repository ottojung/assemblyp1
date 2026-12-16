# Independent audit of the two-petal fibre packet: Theorem 2.1, the `L = 3, 4` shared-one exclusion and the exact universes (#506, milestone 2, leaf O1)

Status: **independent audit; PASS with repairs R-F1-R-F2, applied on this
branch to [x10-o1-fibre-506.md](x10-o1-fibre-506.md); no Lean; no
manuscript change.** Session 50, 2026-12-16, branch
`research/506-s50-o1fibreaudit-20261216`, based on
`origin/research/506-s50-o1fibre-20261216` at `f504a93f` with
`origin/optimal-noisy` at `33044be5` merged first (already an ancestor).
Audited object: [x10-o1-fibre-506.md](x10-o1-fibre-506.md) with
[verify_506_x10_o1_fibre.py](verify_506_x10_o1_fibre.py),
[verify_506_x10_o1_fibre_search.go](verify_506_x10_o1_fibre_search.go) and
the O1 entry of [m2-gap-map-506.md](m2-gap-map-506.md), against the scope
lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(exactly `epsilon = 1/20`; primitive circular singleton own-length
`L`-spectrum fibre truths, unknown `h >= L >= 2`; `n` iid uniform-start
reads of length `L`; estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L`, `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` including preprocessing and output).
Audited imports: [x10-o1-share-506.md](x10-o1-share-506.md) with
[x10-o1-share-506-review.md](x10-o1-share-506-review.md) (repairs
R-S1-R-S8), [x7-o1-r0-506.md](x7-o1-r0-506.md) with
[x7-o1-r0-review-506.md](x7-o1-r0-review-506.md) (repairs R-r0-1-R-r0-6),
[x7-o1-arm-506.md](x7-o1-arm-506.md) with its review, and
[x10-euler-506.md](x10-euler-506.md) with
[x10-euler-audit-506.md](x10-euler-audit-506.md).

The audit verifier is
[verify_506_x10_o1_fibre_audit.py](verify_506_x10_o1_fibre_audit.py),
written from the definitions for this audit with no code imported from the
packet verifier or the Go searcher (3508 exact checks, all passing, about
37 s): fibre sizes from an Euler-tour enumeration written here, cycles of
`B(2,k)` from a distinct-vertex DFS, normalized marginals from integer
rotation signatures, necklaces from explicit rotation classes of all
binary strings, arborescences from exact rational Gaussian elimination on
a Laplacian cofactor, and the Theorem 2.1 circuits on every edge-disjoint
`k >= 2` pair of `B(2,3)` and `B(2,4)`. The packet verifier was rerun:
`OK 114 checks passed` (about 37 s); the Go searcher was rerun at its
documented cap (Sec. 4).

## 0. Verdicts

| # | Packet claim | Audit verdict |
|---|---|---|
| 1 | Theorem 2.1 (Conjecture 5.2+ proved): `F(m 1_C + m2 1_Y) >= 2` for all `m, m2 >= 1`, edge-disjoint `C, Y` sharing `k >= 2` vertices | **PASS** (proof correct; circuits checked on 488 pairs, 1464 instances) |
| 2 | Corollaries 4.1 and 4.2: two-petal reduction conditional on Conjecture 5.1 alone; unconditional non-triple-balance at `k >= 2` | **PASS with repair** R-F1 (both statements lacked the edge-disjoint hypothesis their proofs use) |
| 3 | Theorem 3.2: Conjecture 5.1 proved for `L = 3, 4` for every alphabet | **PASS** (both cases correct; alphabet-independent) |
| 4 | Finite evidence: complete `B(2,k)`, `k <= 5`; partial `B(2,6)` to length 24 (Python) and 33 (Go) | **PASS** (all numbers reproduced independently to length 24; the committed Go searcher reruns exactly to 33) |
| 5 | Scope: Conjecture 5.1 OPEN for `L >= 5`, O1 OPEN, no other leaf upgraded, imports at audited scopes | **PASS** (one citation repaired, R-F2) |
| 6 | The packet verifier (114 checks) | **PASS** (reruns green; checks non-vacuous for the claims they name, with one coverage remark in Sec. 6) |

The honest summary: the mathematical content of the packet is correct.
Theorem 2.1 is a genuine proof of Conjecture 5.2+ at all multiplicities,
Theorem 3.2 settles the shared-one exclusion at `L = 3, 4`, and every
finite number I could recompute reproduces exactly on independent code.
The only substantive repair is that Corollaries 4.1-4.2 inherited the
edge-disjoint hypothesis from their proofs but not from their statements;
the shared-edge two-petal case is not covered by them. O1 stays **OPEN**
and nothing is upgraded.

## 1. Theorem 2.1 — PASS

**Statement.** For two distinct simple cycles `C, Y` of one directed graph
with disjoint edge sets, sharing at least two vertices, and `m, m2 >= 1`,
`F(m 1_C + m2 1_Y) >= 2`.

**Case split.** `m, m2 >= 2`, or `min(m,m2) = 1`: this covers every
`m, m2 >= 1`.

**`m, m2 >= 2`.** The petals share a vertex (indeed two), so repaired
Lemma 4.1 of [x10-o1-share-506.md](x10-o1-share-506.md) applies at its
audited scope (edge-disjoint plus a shared vertex, repair R-S1). Its
conclusion `F >= N(m,m2)` and `N(m,m2) >= 2` for `m, m2 >= 2` is what the
proof uses; the verifier checks `N` by explicit rotation classes for
`1 <= m, m2 <= 6`.

**`min(m,m2) = 1`.** I checked every step of the construction, not only
the two examples of the packet verifier:

* the arcs `P, Q` of `C` and `R, T` of `Y` between two shared vertices
  `u != v` are nonempty (simple cycles, distinct endpoints);
* `W1 = (P Q)^m R T` and `W2 = P T R Q (P Q)^{m-1}` are closed trails at
  `u`, and their edge multiset is exactly `m 1_C + 1_Y` (each `C` edge `m`
  times, each `Y` edge once): I check `Counter(edges) == m 1_C + 1_Y` and
  that the reconstructed word has that window multiset;
* they are distinct cyclic words: the last edge of `T` is the unique
  `Y`-type occurrence of that edge in the multiset, and its successor is
  the first edge of `P` (`W1`, a `C`-edge) versus the first edge of `R`
  (`W2`, a `Y`-edge); edge-disjointness makes these types different, so
  the cyclic type sequences differ, and a word is determined by its
  window sequence.

I ran this on **every** edge-disjoint pair sharing `k >= 2` vertices of the
complete binary universes `B(2,3)` (`L = 4`, 12 pairs) and `B(2,4)`
(`L = 5`, 476 pairs) for `m = 1, 2, 3` (1464 instances), with all four
arcs nonempty, both circuits Euler circuits of the right multigraph, both
words in the fibre and the two words distinct. No instance failed.

**Sharpness and the `k = 1` boundary.** Reproduced exactly: the `L = 4`
pair `001 / 00011` (`k = 2`, edge-disjoint) has `F(1,1) = 2`,
`F(2,1) = F(1,2) = 3`, `F(3,1) = F(1,3) = 4`, `F(2,2) = 10`; the `L = 2`
bouquet `01 / 02` has `F(1,1) = F(2,1) = F(1,2) = 1`, `F(2,2) = 2`; the
vertex-disjoint `01 / 23` has `F(1,1) = 0`. So the bound is attained and
`k >= 2` cannot be relaxed. The `k = 1` equality `F = N(m,m2)` is the
audited bouquet statement of [x7-o1-r0-506.md](x7-o1-r0-506.md) Theorem
3.5(1) (R-F2 below).

**Euler-fibre quotient (Sec. 2.3).** Recomputed with `t_w` by exact
rational elimination on a Laplacian cofactor: `Q(m,1) = m + 1` on the
`L = 4` pair and `Q(m,1) = (m+1)(m^2+1)` on the `L = 6` mechanism for
`m = 1..4`, and `F(m,1) = Q(m,1)` in both rows. Since
`Q = sum_{T in fibre} 1/per(T) <= F`, `F = Q` does imply that every fibre
word is aperiodic, as the note says.

## 2. Corollaries 4.1 and 4.2 — PASS with repair R-F1

**Corollary 4.1.** Assume Conjecture 3.1. Let `S in PB1` have two-petal form
with `F(c_S) = 1` and be triple-balanced. Connectivity of the spectrum of
the single word gives a shared vertex; Theorem 2.1 rules out `k >= 2`, so
`k = 1`; Theorem 4.3(2) of [x10-o1-share-506.md](x10-o1-share-506.md) (as
repaired R-S3) then gives equal normalized degree-`2,3` marginals of the
petals, contradicting Conjecture 3.1. This is correct: Theorem 4.3(2) is
applied only after `k = 1` is known, so the shared-one hypothesis of the
r0 Theorem 3.5 algebra is satisfied and the import stays at its audited
scope. The `gcd > 1` hypothesis of Conjecture 3.1 is automatic from equal
degree-1 marginals (summing the degree-2 equality), as in
[x7-o1-r0-review-506.md](x7-o1-r0-review-506.md) §2.3; I re-derived it
(if `gcd(p,w) = 1` then `p = w = 1`, i.e. both petals are loops at the
shared vertex, hence equal).

**Repair R-F1.** Both statements omitted the edge-disjoint hypothesis,
which both proofs use (Theorem 2.1 and Theorem 4.3 assume disjoint edge
sets). Two-petal form alone does not give it: `S = 0011001` at `L = 3`
has `c_S = 1_C + 1_Y` with `C = 0011`, `Y = 010`, singleton fibre, three
shared vertices and two shared edges (my own code: the window sums agree
exactly; the `Y = 0010` of the r0 note's parenthetical has an extra window
`000` not in `c_S`, and shares the same three vertices and two edges). So
the shared-edge two-petal case is genuinely outside the argument, and
Corollary 4.2 in particular is not unconditional as stated. The note now
carries "edge-disjoint petals" in Corollary 4.1, Corollary 4.2, the
verdict table, the "what changes" bullet and the ledger, with a dated
repair note. I did not find a counterexample in the shared-edge case
(`0011001` is not even pair-balanced against `0011`), but it is not
proved.

## 3. Theorem 3.2 — PASS

**`L = 3`.** `A = (0,1,2)` is the full window, so `T_A` is the window
multiset. Equality of normalized marginals gives `1_C/|C| = 1_Y/|Y|` with
`1_C, 1_Y` 0-1 vectors (a repeated window of a simple cycle repeats its
`(L-1)`-mer prefix), hence equal supports, `|C| = |Y|` and `1_C = 1_Y`.
A circular word with all windows distinct is determined by its window
multiset: the spectrum graph is connected (support of the word), every
vertex has in-degree = out-degree = 1, so the Euler circuit is unique up
to rotation. Hence `C = Y`, contradicting distinctness.

**`L = 4`.** `A = (0,1,2)` is a vertex. A simple cycle has each vertex
exactly once, so `T_A(C)(X) = T_A(Y)(X) = 1` at the shared vertex `X`;
normalization forces `|C| = |Y|` and then `T_A(C) = T_A(Y)` exactly. Equal
multisets have equal supports, i.e. `V(C) = V(Y)`, contradicting exactly
one shared vertex.

**Alphabet independence.** Every step is symbolic in the letters: no
binary or size-specific step is used, and the argument works for any
alphabet (and any cycle lengths, including loops).

**Scope.** This proves Conjecture 3.1 (Conjecture 5.1 of the share note)
without needing its `gcd` hypothesis, at `L = 3, 4`; the note correctly
leaves `L >= 5` open, and correctly explains why the pinning argument
cannot generalize (a triple spans three positions, a shared vertex
`L-1 >= 4` letters).

## 4. Finite evidence — PASS

Everything was recomputed with my own code; no shared code with the
packet verifier or the Go searcher.

**Complete universes `B(2,k)` (`L = k+1`).** Cycles of length `1..2^k`
with distinct `k`-mers, each once from its minimum vertex:

| `k` | cycles | equal-`2,3` pairs (`gcd > 1`) | shared-vertex histogram | shared-one |
|---|---|---|---|---|
| 1 | 3 | 0 | - | 0 |
| 2 | 6 | 0 | - | 0 |
| 3 | 19 | 0 | - | 0 |
| 4 | 179 | 12 | `12(1), 13(2), 14(3), 15(4), 16(2)` | 0 |
| 5 | 30176 | 29384 | minimum 4 | 0 |

This reproduces the audited `B(2,5)` data of
[x10-o1-share-506-review.md](x10-o1-share-506-review.md) Sec. 4
(30176 cycles, 29384 pairs, minimum 4 shared vertices) and the `(5,2,18)`
pair table; `B(2,4)` has 16 vertices, so the r0 packet's `nmax = 18` search
was already complete, as the note says.

**Partial `B(2,6)` (`L = 7`), Python, lengths `<= 24`.** 163225 cycles,
386 equal-`2,3` pairs, **none** sharing exactly one vertex (the
shared-vertex histogram is `{0:1, 2:1, 4:6, 5:2, 6:5, 8:18, 9:4, 10:13,
11:18, 12:36, 13:6, 14:14, 15:14, 16:16, 18:1, 19:2, 20:8, 21:12, 22:29,
23:62, 24:118}`; no key 1).

**Auxiliary Go searcher, lengths `<= 33`.** The searcher is committed with
its convention. I read its marginal accumulation: for offsets `s < t` it
counts every triple exactly once (non-wrapping positions during the DFS,
wrapping ones at closure, with the same modulo convention as the Python
verifier), so `cnt3[s][t]` is the exact degree-3 marginal, and the hashes
are a deterministic function of the exact normalized data, so **equal
marginals always give equal hashes**: no false negatives. Hash collisions
could only merge groups and inflate the pair count. I reran
`go run verify_506_x10_o1_fibre_search.go 6 32` (maxlen 32, length
`<= 33`): `cycles=5054722`, `colliding groups=87638 maxgroup=6
totalPairs=95017 sharedOne=0` in 2 m 9 s, exactly the note's numbers. It
agrees with the Python side at caps 17 (6377 cycles, 8 pairs), 21 (42826,
64) and 24 (163225, 386). So the length-33 row is reproducible auxiliary
evidence; it is not a complete universe and the note says so.

## 5. Scope — PASS

O1 stays **OPEN**, Conjecture 5.1 stays open for `L >= 5`, and no other
leaf is upgraded: the gap-map entry is progress only. No selector,
branch or constant changes; milestone 2, Lean and the manuscript are
untouched. Imports are used at audited scopes: repaired Lemma 4.1 (R-S1)
at `m, m2 >= 2`; the Euler-fibre identity from
[x7-o1-r0-506.md](x7-o1-r0-506.md) Theorem 3.4; Theorem 4.3(2) of the
share note after `k = 1` is established; the bouquet statement from r0
Theorem 3.5(1). One citation was imprecise (R-F2): the general bouquet
equality `F = N(m,m2)` is r0 Theorem 3.5(1), not
[x7-o1-arm-506.md](x7-o1-arm-506.md) Theorem 2.4, which is the `p = 401`,
`m2 = 1` singleton instance. The statement itself is audited, so this is
a citation repair only.

## 6. The packet verifier — PASS

Rerun: `OK 114 checks passed` (about 37 s). Inspection:

* `[A]` (36): necklace counts by Burnside against `N = 1` iff
  `min = 1` and `N >= 2` otherwise - non-vacuous.
* `[B]` (fibre values on the bouquet, the vertex-disjoint pair, the
  `L = 4` pair and the `L = 6` mechanism): every value reproduces on my
  independent enumeration.
* `[C]` (the two circuits on the two examples, `m = 1, 2, 3`): non-vacuous;
  my audit extends it to all `B(2,3)`/`B(2,4)` pairs.
* `[D]` (quotients): reproduces with an independent determinant.
* `[E]`: for `k <= 3` the exclusion check `1 not in hist` is vacuous,
  because there are no equal-`2,3` pairs at all (0 pairs); it is
  substantive at `k = 4, 5`. The cycle and pair counts are substantive at
  every `k`.
* `[F]`: substantive.

No check is false or tautological in a way that matters; the one remark
is the vacuity of the exclusion check on the empty small universes, which
my verifier complements by recording the nonempty shared-vertex
histograms.

## Repairs applied to the note (2026-12-16)

* **R-F1 (Corollaries 4.1-4.2, verdict table, Sec. 4 bullet, ledger).**
  "Edge-disjoint petals" added to the statements; the shared-edge case
  (`S = 0011001` at `L = 3`, singleton fibre, shared edges) is recorded as
  not covered.
* **R-F2 (Remark 2.3).** The general bouquet equality `F = N(m,m2)` is
  attributed to [x7-o1-r0-506.md](x7-o1-r0-506.md) Theorem 3.5(1); the arm
  theorem is the `p = 401` singleton instance.

Overall for merge into `optimal-noisy`: **PASS with repairs** R-F1-R-F2 (applied on this branch to [x10-o1-fibre-506.md](x10-o1-fibre-506.md); every packet item passes after the repairs, the finite evidence reproduces exactly on the independent verifier [verify_506_x10_o1_fibre_audit.py](verify_506_x10_o1_fibre_audit.py) (3508 checks) and the committed Go searcher reruns to its stated length-33 numbers, and O1 stays OPEN)
