# Two-petal fibres at all multiplicities: the `k >= 2` bound proved, and the shared-one exclusion at low window length (#506, milestone 2, leaf O1)

Status: **research note; new proofs here modulo the audited imports named
below; exact finite searches as evidence; no Lean; no manuscript change;
independently audited 2026-12-16 (PASS with repairs R-F1-R-F2;
[x10-o1-fibre-506-review.md](x10-o1-fibre-506-review.md); repairs applied
in place below).** Session 50, 2026-12-16, branch
`research/506-s50-o1fibre-20261216`, based on `origin/optimal-noisy` at
`44bdfb90` with `origin/research/506-s50-o1shareaudit-20261216` (`52fbf1f1`)
merged first. Exactly `epsilon = 1/20` symmetric substitution; no other
noise rate. Milestone 2 is **not** claimed, no general lower bound is
proved, and leaf O1 stays **OPEN**.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; estimator gets neither `h` nor `B`;
target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`, including preprocessing and
output).

Inputs read on `origin/optimal-noisy` (with the share-audit branch merged):
the O1 entry of [m2-gap-map-506.md](m2-gap-map-506.md);
[x10-o1-share-506.md](x10-o1-share-506.md) with its audit
[x10-o1-share-506-review.md](x10-o1-share-506-review.md) (repairs
R-S1-R-S8); [x7-o1-r0-506.md](x7-o1-r0-506.md) with
[x7-o1-r0-review-506.md](x7-o1-r0-review-506.md) (repairs R-r0-1-R-r0-6);
and the Euler-fibre / BEST material of
[x10-euler-506.md](x10-euler-506.md) (audited in
[x10-euler-audit-506.md](x10-euler-audit-506.md)).

Companion finite check:
[`verify_506_x10_o1_fibre.py`](verify_506_x10_o1_fibre.py) (standard
library only; exact integers; no floating point in any decision; 114
checks). It checks the necklace counts, the fibre examples, the two Euler
circuits of the proof of Theorem 2.1 on explicit petals, the
Euler-fibre quotients quoted in Sec. 2.3, and the complete de Bruijn
universes `B(2,k)`, `k <= 5`, plus a partial `B(2,6)` run. It checks no
analytical proof, and the exhaustive statements are complete only for the
stated bounds.

Labels: **proved here** (argument below from the Sec. 1 imports),
**imported audited**, **verified finite** (exact bounded computation),
**open**, **conjecture** (labelled), **refuted** (for the named method
only).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Conjecture 5.2+ of [x10-o1-share-506.md](x10-o1-share-506.md): edge-disjoint simple cycles sharing `k >= 2` vertices have `F(m 1_C + m2 1_Y) >= 2` for **all** `m, m2 >= 1` | **PROVED here** (Theorem 2.1) |
| 2 | Conjecture 5.1 of [x10-o1-share-506.md](x10-o1-share-506.md) (shared-one exclusion) | **OPEN** in general; **PROVED here for `L = 3` and `L = 4`** (every alphabet, Theorem 3.2); no counterexample in the exact searches of Sec. 3.4 |
| 3 | The conditional reduction of [x10-o1-share-506.md](x10-o1-share-506.md) Sec. 5 (no two-petal truth is triple-balanced) | now conditional on **Conjecture 5.1 alone**, for edge-disjoint petals (Corollary 4.1, as repaired R-F1; Conjecture 5.2+ is Theorem 2.1) |
| 4 | Unconditional consequence: a two-petal singleton-fibre truth with `k >= 2` shared vertices is **not** triple-balanced | **PROVED here** for edge-disjoint petals (Corollary 4.2, as repaired R-F1) |
| 5 | O1 / Milestone 2 / Lean / manuscript | **OPEN / NOT CLAIMED / NOT DONE / NOT CHANGED** |

The honest summary: the `k >= 2` half of the two-petal reduction is now a
theorem, at every multiplicity (previously it was Conjecture 5.2+ for
`min(m,m2) = 1`, the `m, m2 >= 2` case being Lemma 4.1). The shared-one
exclusion is settled only at `L = 3, 4`; at `L >= 5` it stays open, with no
counterexample in exact searches. O1 is not closed and nothing else is
upgraded.

## 1. Setting and imports

### 1.1 Benchmark and notation

Exactly as in [x10-o1-share-506.md](x10-o1-share-506.md) Sec. 1.1 (which
follows [x7-o1-r0-506.md](x7-o1-r0-506.md) Sec. 1.1): `epsilon = 1/20`,
`K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`, `lambda = 14/15`,
`alpha = 59/56`; `C_506` the primitive circular DNA truths of length
`h >= L >= 2` with singleton own-length `L`-spectrum fibre; `n` iid
uniform-start oriented length-`L` reads; the estimator sees `n, L, delta`
and the reads, never `h` or `B`. Regimes `R0`-`R4`, `V = 3307/3136`,
`D = 4^L`, `R3 = {K <= h < K4}`, `c_B = 1/52500`, `X5(2)`:
`N*(B,L,2^-u) >= c_B B^4 u/L` for `B > L`.

For a circular word `X` of length `N` and offsets `A` (a set of positions
in `[0, L-1]`) write `T_A(X)(phi) = #{x mod N : X_{x+a} = phi(a) for every
a in A}`; `M_t(X) = T_{0,t}(X)`. **`r`-balance** of `S` against `C` means
`T_A(S) = (h/p) T_A(C)` for every `A` with `|A| = r`; equivalently every
degree-`r` numerator `N_P = |p d_h(P) - e_P h|` vanishes. `PB1` and `Res*`
are as in [x7-o1-tag0-506.md](x7-o1-tag0-506.md) Sec. 4.1; `TB = PB1 \ A3*`
is the triple-balanced remainder. The **minimal separating degree**
`r0(S, C)` is the least `r >= 1` for which `S` is not `r`-balanced against
`C`.

A **simple cycle** of a spectrum graph is a circular word all of whose
`(L-1)`-mers are distinct; its length is its number of edges. A
**two-petal form** of a truth is a window multiset `c_S = m 1_C + m2 1_Y`
with `m, m2 >= 1` and `C, Y` distinct simple cycles of its spectrum graph
([x7-o1-r0-506.md](x7-o1-r0-506.md) Sec. 3.4). The **fibre** of `c` is the
set of circular words whose length-`L` window multiset is `c`; `F(c)` is
its size. For two simple cycles define `k = |V(C) cap V(Y)|`, the number of
shared `(L-1)`-mer vertices, and call the petals **edge-disjoint** when the
two cycles share no `L`-window (edge) type.

Two words in the searches are compared by their **normalized
marginals**: `T_A(C)/|C| = T_A(Y)/|Y|` for every offset set `A`,
`|A| = r`, pattern by pattern.

### 1.2 Imports (each at its audited scope)

| Import | Statement used | Source |
|---|---|---|
| Necklace bound | for `C, Y` edge-disjoint simple cycles sharing a vertex, `F(m 1_C + m2 1_Y) >= N(m,m2)` (binary necklaces), so `m, m2 >= 2` gives `F >= 2` | [x10-o1-share-506.md](x10-o1-share-506.md) Lemma 4.1, repaired R-S1, audited |
| Euler-fibre identity | `t_w prod_v (out(v)-1)! = prod_e c(e)! sum_{T in Fibre(c)} 1/per(T)`; in particular `F(c) >= t_w prod(out-1)! / prod c!` | [x7-o1-r0-506.md](x7-o1-r0-506.md) Theorem 3.4 (elementary BEST), audited |
| Two-petal reduction | `r0(S,C)` is the minimal separating degree of `(Y,C)`; triple balance of `S` is equality of the normalized degree-`2,3` marginals of `Y` and `C` | [x7-o1-r0-506.md](x7-o1-r0-506.md) Theorem 3.5 and [x10-o1-share-506.md](x10-o1-share-506.md) Theorem 4.3 (as repaired), audited |
| Bouquet fibre | a two-petal multiset whose petals share exactly one vertex and has `min(m,m2) = 1` has a singleton fibre | [x7-o1-arm-506.md](x7-o1-arm-506.md) Theorem 2.4, audited |

No import is used outside its audited scope. The proof of Theorem 2.1 below
uses only the definition of the fibre and of edge-disjoint simple cycles;
Lemma 4.1 is used for the `m, m2 >= 2` case.

## 2. The `k >= 2` fibre bound

### 2.1 Main theorem

**Theorem 2.1 (proved here; Conjecture 5.2+ of
[x10-o1-share-506.md](x10-o1-share-506.md) is true).** Let `C, Y` be two
distinct simple cycles of one directed graph with disjoint edge sets,
sharing at least two vertices, and let `m, m2 >= 1`. Then

```
F(m 1_C + m2 1_Y) >= 2.
```

*Proof.* Let `u != v` be shared vertices.

**Case `m, m2 >= 2`.** The petals share a vertex, so the audited
Lemma 4.1 gives `F >= N(m,m2) >= 2` (the binary necklace count is `1`
exactly when `min(m,m2) = 1`).

**Case `min(m,m2) = 1`.** By symmetry in the two petals assume `m2 = 1`
(the other case exchanges `C` and `Y`). Split `C` at `u` and `v` into the
two arcs `P` (from `u` to `v`) and `Q` (from `v` to `u`), and `Y` into the
arcs `R` (from `u` to `v`) and `T` (from `v` to `u`). All four arcs are
nonempty because `u != v` and the cycles are simple. Consider the two
cyclic edge sequences

```
W1 = (P Q)^m R T,          W2 = P T R Q (P Q)^{m-1}.
```

Each is a closed trail at `u` (the arcs are concatenated at their common
endpoints) using every `C`-edge `m` times and every `Y`-edge once, i.e. an
Euler circuit of the edge multiset `m 1_C + 1_Y`; hence both are fibre
elements. They are distinct: the last edge of `T` is a `Y`-edge, so it
occurs exactly once in the multiset, and its successor in the cyclic
sequence is the first edge of `P` in `W1` (a `C`-edge) but the first edge of
`R` in `W2` (a `Y`-edge); edge-disjointness makes these two types
different, so the cyclic type sequences -- and therefore the words --
differ. Hence `F >= 2`. `[]`

### 2.2 Sharpness and the `k = 1` boundary

**Remark 2.2 (verified finite; sharp).** At the `L = 4` pair
`A = 001`, `B = 00011` (`k = 2`, edge-disjoint) the fibre at `(1,1)` has
exactly `2` words, so the bound `2` of Theorem 2.1 is attained. The
verifier checks `F(1,1) = 2`, `F(2,1) = F(1,2) = 3`, `F(3,1) = F(1,3) = 4`
and `F(2,2) = 10` there.

**Remark 2.3 (`k = 1` gives no such bound; imported).** At one shared
vertex the two petals are a bouquet, and the audited bouquet argument
([x7-o1-r0-506.md](x7-o1-r0-506.md) Theorem 3.5(1), general;
[x7-o1-arm-506.md](x7-o1-arm-506.md) Theorem 2.4 for the `p = 401`
singleton) gives
`F(m 1_C + m2 1_Y) = N(m,m2)`, which is `1` whenever `min(m,m2) = 1`.
[Audit repair R-F2 (2026-12-16): the general `F = N` statement is Theorem
3.5(1) of the r0 note; the arm theorem is the `p = 401`, `m2 = 1`
singleton instance and does not by itself give it.] The
verifier checks this at `L = 2` (`C = 01`, `Y = 02`): `F(1,1) = F(2,1) =
F(1,2) = 1` while `F(2,2) = 2`. So `k >= 2` is exactly what Theorem 2.1
needs, and it cannot be relaxed.

### 2.3 The Euler-fibre quotient on the verified instances

The Euler-fibre identity bounds the fibre by the quotient
`Q(c) = t_w prod(out-1)! / prod c!`. On the two audited examples, at
`(m,1)`, exact computation of `t_w` (matrix-tree) gives the finite values

| petals | `Q(m,1)` | `F(m,1)` |
|---|---|---|
| `L = 4` pair `001 / 00011` (`k = 2`) | `m + 1` | `m + 1` |
| `L = 6` mechanism (`k = 4`) | `(m+1)(m^2+1)` | `(m+1)(m^2+1)` |

for `m = 1..4` (verified finite; verifier `[D]`). In both rows
`F = Q`, i.e. every fibre word is aperiodic. The quotient alone does not
give Theorem 2.1 uniformly (`Q` depends on the arborescence count of the
actual pair), which is why the proof above constructs the two words
directly; the identity is quoted here only to record the exact values and
the consistency `F >= Q`.

## 3. The shared-one exclusion

### 3.1 Statement

**Conjecture 3.1 (Conjecture 5.1 of [x10-o1-share-506.md](x10-o1-share-506.md); open).**
There is no pair of distinct simple cycles `C, Y` of a spectrum graph with
`gcd(|C|,|Y|) > 1`, equal normalized degree-`2` and degree-`3` marginals,
and exactly one shared vertex. (Equivalently, combining Sec. 1.2: no
two-petal truth with singleton fibre, edge-disjoint petals sharing exactly
one vertex and `min(m,m2) = 1` is triple-balanced. The `gcd` condition is
automatic for `|C|, |Y| >= 2`; see [x10-o1-share-506.md](x10-o1-share-506.md)
Sec. 5.)

### 3.2 The exclusion at `L = 3` and `L = 4`

**Theorem 3.2 (proved here; Conjecture 3.1 at `L <= 4`, every alphabet).**
Let `L in {3, 4}` and let `C, Y` be distinct simple cycles of a spectrum
graph sharing exactly one vertex. Then `C` and `Y` do not have equal
normalized degree-`2` and degree-`3` marginals.

*Proof.* Let `X` be the shared `(L-1)`-mer; it occurs exactly once in each
word (the cycles are simple). Write `T` for the marginal at the full
consecutive offset set `A = (0, 1, ..., L-1)`.

`L = 3`: `A = (0,1,2)` is the whole `L`-window, so `T_A` is the window
multiset. Equality of normalized marginals gives
`1_C/|C| = 1_Y/|Y|` as rational vectors (with `1_W` the window multiset of
`W`). A simple cycle has all windows distinct (a repeated window repeats
its prefix `(L-1)`-mer), so `1_C` and `1_Y` are 0-1 vectors: their supports
are equal, hence `1_C = 1_Y`, `|C| = |Y|`, and `C = Y` because a circular
word is determined by its window multiset. Contradiction.

`L = 4`: the triple `A = (0,1,2)` is exactly the shared vertex `X`. Since
`X` occurs once in `C`, `T_A(C)(X) = 1`; likewise `T_A(Y)(X) = 1`.
Equality `T_A(C)(X)/|C| = T_A(Y)(X)/|Y|` gives `|C| = |Y|`, hence the exact
marginal equality `T_A(C) = T_A(Y)` at `A`. But `T_A` is the vertex
multiset, and the vertex sets of the two simple cycles agree in exactly
one element, while equal multisets have equal supports: contradiction.
`[]`

The `L = 4` step is exactly the "exact count at the shared vertex" form:
the triple through the shared vertex is the vertex itself, its count is
`1` on both sides, and normalization forces equal lengths, after which the
vertex multisets cannot agree.

### 3.3 What remains at `L >= 5`

At `L >= 5` a degree-3 pattern spans at most three positions, while the
shared vertex `X` has `L - 1 >= 4` letters; a pattern can therefore never
pin `X`, and the count of `X` itself is invisible to degree 3. Support
containment (Corollary 3.2 of [x10-o1-share-506.md](x10-o1-share-506.md))
is compatible with sharing exactly one vertex: it only says that every
triple of `Y` occurs somewhere in `C`. The `L = 4` pinning argument
therefore does not generalize, and I have neither a proof nor a
counterexample for `L >= 5`. Status: **open**.

### 3.4 Exact searches

Every search below is over exact integer data, no floating point in any
decision, complete only for the stated bounds. A simple cycle of length
`n` in `B(2,k)` is a circular binary word with `n` distinct `k`-mers; all
lengths `n >= 1` are included (loops are simple cycles of length 1), which
is the convention of the audited `B(2,5)` universe of
[x10-o1-share-506-review.md](x10-o1-share-506-review.md) Sec. 4.

Complete de Bruijn universes `B(2,k)` (`L = k+1`), verifier `[E]`:

| `k` | `L` | simple cycles | equal-`2,3` pairs | shared-vertex histogram | shared-one |
|---|---|---|---|---|---|
| 1 | 2 | 3 | 0 | - | 0 |
| 2 | 3 | 6 | 0 | - | 0 |
| 3 | 4 | 19 | 0 | - | 0 |
| 4 | 5 | 179 | 12 | `12(1), 13(2), 14(3), 15(4), 16(2)` | 0 |
| 5 | 6 | 30176 | 29384 | minimum 4 | 0 |

The `k = 4` row reproduces the `(5,2,18)` pair table of
[x10-o1-share-506.md](x10-o1-share-506.md) Sec. 6.2 exactly (`nmax = 18`
exceeds the 16 vertices of `B(2,4)`, so that search was already complete),
and the `k = 5` row reproduces the audited complete `B(2,5)` data
(30176 cycles, 29384 equal-`2,3` pairs, minimum shared vertices 4). No
equal-`2,3` pair in any complete universe shares exactly one vertex.

Partial `B(2,6)` universe (`L = 7`), verifier `[F]`: simple cycles of
length `<= 24`: 163225 cycles, 386 equal-`2,3` pairs, **none** sharing
exactly one vertex. The complete `B(2,6)` universe is out of reach in the
committed script (the cycle count grows from 179 at `k = 4` and 30176 at
`k = 5` to tens of millions by length 41), so this run is partial and is
evidence only.

An auxiliary exact Go searcher
([verify_506_x10_o1_fibre_search.go](verify_506_x10_o1_fibre_search.go))
extends the same scan to cycles of length `<= 33`: 5054722 cycles, 95017
equal-`2,3` pairs, **none** sharing exactly one vertex.  It groups by
64-bit hashes of the exact normalized degree-`2,3` data (equal marginals
always give equal hashes, so there are no false negatives), and agrees
with the Python verifier at length caps 17 (6377 cycles, 8 pairs) and 21
(42826 cycles, 64 pairs).  A first attempt to extend this run to length
41 was killed (SIGKILL) without output and is not used; the complete
`B(2,6)` universe remains unenumerated.

Finite checks are evidence for the named instances only. The general
exclusion at `L >= 5` remains open.

## 4. What this changes

**Corollary 4.1 (conditional reduction; sharpened form of
[x10-o1-share-506.md](x10-o1-share-506.md) Sec. 5; edge-disjoint petals).**
Assume Conjecture 3.1 (shared-one exclusion). Then no two-petal `PB1`
truth with edge-disjoint petals is triple-balanced. [Audit repair R-F1
(2026-12-16): the edge-disjointness hypothesis was in the proof but not in
the statement. It is needed: Theorem 2.1 and [x10-o1-share-506.md](x10-o1-share-506.md)
Theorem 4.3 both assume it, and a two-petal truth can have petals sharing
an edge (the example `S = 0011001` at `L = 3` of [x7-o1-r0-506.md](x7-o1-r0-506.md) Sec. 3.3 has singleton fibre and petals sharing edges). The shared-edge case is not covered.]

*Proof.* Let `S in PB1` have two-petal form with edge-disjoint petals and
`F(c_S) = 1`, and suppose `S` is triple-balanced. The spectrum graph of
the single word `S` is connected, so the petals share a vertex. If they
shared `k >= 2` vertices, Theorem 2.1 would give `F(c_S) >= 2`, a
contradiction; so `k = 1`. Then
[x10-o1-share-506.md](x10-o1-share-506.md) Theorem 4.3(2) gives equal
normalized degree-`2,3` marginals of `Y` and `C` (hence also equal
degree-`1` marginals, so the `gcd(|C|,|Y|) > 1` hypothesis of Conjecture 3.1
is automatic for the primitive `C, Y`), contradicting Conjecture 3.1. `[]`

**Corollary 4.2 (unconditional; edge-disjoint petals).** A two-petal
`PB1` truth with singleton fibre, edge-disjoint petals sharing `k >= 2`
vertices is not triple-balanced. [Audit repair R-F1 (2026-12-16):
edge-disjointness added to the statement; it is what Theorem 2.1
requires.]

This is the same argument up to the contradiction with Theorem 2.1.

What changes precisely:

* **Conjecture 5.2+ of [x10-o1-share-506.md](x10-o1-share-506.md) is now a
  theorem** (Theorem 2.1), so the conditional "no two-petal truth is
  triple-balanced" reduction for **edge-disjoint** petals depends on
  **Conjecture 5.1 alone**;
* the previous conditional also needed the `t_w` estimate / Conjecture
  5.2+ at the truth's own multiplicities; that requirement is gone;
* **O1 does not change status**: it stays **OPEN**. No selector change, no
  branch change, no constant change; the multi-petal case
  ([x10-o1-share-506.md](x10-o1-share-506.md) Sec. 6.5) is untouched, and
  the shared-one exclusion at `L >= 5` is still open, so the two-petal
  reduction is still not a proof.

## 5. Verifier

`python3 docs/research/verify_506_x10_o1_fibre.py` (114 checks) checks:

* `[A]` the binary necklace counts `N(m,m2)` for `1 <= m,m2 <= 6` by
  Burnside: `N = 1` exactly when `min(m,m2) = 1`;
* `[B]` exact fibre sizes by Euler-circle enumeration: the `L = 2`
  bouquet (`F(1,1) = F(2,1) = F(1,2) = 1`, `F(2,2) = 2`), the `L = 2`
  vertex-disjoint pair (`F = 0`), the `L = 4` pair (`F(1,1) = 2`,
  `F(2,1) = F(1,2) = 3`, `F(3,1) = F(1,3) = 4`, `F(2,2) = 10`) and the
  `L = 6` mechanism (`F(1,1) = 4`, `F(2,1) = F(1,2) = 15`, `F(2,2) = 164`);
* `[C]` the two Euler circuits `W1 = (P Q)^m R T` and `W2 = P T R Q (P Q)^{m-1}`
  of the proof of Theorem 2.1 on the `L = 4` pair and the `L = 6`
  mechanism, `m = 1, 2, 3`: both have window multiset `m 1_C + 1_Y`, both
  lie in the fibre, and they are distinct cyclic words;
* `[D]` the Euler-fibre quotients of Sec. 2.3 (`Q = m+1` and
  `Q = (m+1)(m^2+1)`, `m = 1..4`) with `F >= Q`;
* `[E]` the complete universes `B(2,k)`, `k <= 5`, of Sec. 3.4: cycle and
  pair counts, and no equal-`2,3` pair sharing exactly one vertex;
* `[F]` the partial `B(2,6)` universe of Sec. 3.4 (lengths `<= 24`):
  163225 cycles, 386 equal-`2,3` pairs, none sharing exactly one vertex.

## Ledger

**Question.** At exactly `epsilon = 1/20` (scope lock; estimator knows
neither `h` nor `B`; `N_A <= C N*` uniformly in `B >= L`, `0 < delta <= 1/8`;
worst-case `O(nL)`), settle the two open combinatorial statements left by
the O1 shared-one packet: Conjecture 5.2+ (`k >= 2` shared vertices force
fibre `>= 2` at all multiplicities) and Conjecture 5.1 (no pair of simple
cycles with equal normalized degree-`2,3` marginals shares exactly one
vertex), and extend the pair search towards the complete binary `L = 7`
universe.

**Result.** Conjecture 5.2+ is **proved** (Theorem 2.1): for edge-disjoint
simple cycles sharing `k >= 2` vertices, `F(m 1_C + m2 1_Y) >= 2` for all
`m, m2 >= 1`. The proof is direct: for `m, m2 >= 2` the audited necklace
bound applies; for `min(m,m2) = 1` two explicit Euler circuits
`(P Q)^m R T` and `P T R Q (P Q)^{m-1}` are constructed and shown distinct.
This makes the "no two-petal truth is triple-balanced" reduction for
edge-disjoint petals conditional on Conjecture 5.1 alone (Corollary 4.1
as repaired R-F1), and gives unconditionally that a two-petal
singleton-fibre truth with edge-disjoint petals and `k >= 2` shared
vertices is not triple-balanced (Corollary 4.2 as repaired R-F1). Conjecture 5.1 is **proved for `L = 3, 4`**
for every alphabet (Theorem 3.2) and stays **OPEN** for `L >= 5`; exact
searches find no counterexample, now including the complete universes
`B(2,k)` for `k <= 5` (reproducing the audited `B(2,5)` data) and a partial
`B(2,6)` run to cycle length 24. O1 stays **OPEN**.

**Epistemic class.** New analytical proofs (Theorem 2.1, Theorem 3.2,
Corollaries 4.1-4.2) modulo the audited imports of Sec. 1.2; exact finite
computations ([verify_506_x10_o1_fibre.py](verify_506_x10_o1_fibre.py),
114 checks, and the searches of Sec. 3.4, complete only for the stated
bounds); explicitly labelled open conjecture at `L >= 5`. Not an audit,
not a Lean result; nothing is upgraded.

**Assumptions.** The #506 benchmark and scope lock; exactly
`epsilon = 1/20`; the audited branch assembly and constants at their stated
scopes; fixed `Q <= 1021` with `C = 2^4149`.

**Evidence.** Proofs in Secs. 2-4; the exact searches of Sec. 3.4 and the
fibre computations of the verifier (114 checks, all passing). The complete
`B(2,6)` universe was not enumerated; the committed runs are partial (length
`<= 24` in the Python verifier, length `<= 33` in the auxiliary Go searcher
[verify_506_x10_o1_fibre_search.go](verify_506_x10_o1_fibre_search.go), both
with zero shared-one equal-`2,3` pairs).

**Failed approaches.** (i) Proving the shared-one exclusion at `L >= 5` by
pinning the shared vertex with a degree-3 pattern: impossible, since a
triple spans three positions and the shared vertex has `L-1 >= 4` letters;
the `L = 4` pinning does not generalize. (ii) Settling Conjecture 5.2+ with
the Euler-fibre quotient alone: on the verified instances the quotient
equals the fibre, but it depends on the exact arborescence count of the
pair and is not uniformly `>= 2`; the direct construction is what proves
the theorem. (iii) Completing the `B(2,6)` universe: the cycle count grows
from 179 (`k = 4`) and 30176 (`k = 5`) and already exceeds 163000 cycles of
length `<= 24` (committed verifier; length `<= 33` in the auxiliary
searcher), so exhaustiveness is not attainable in the time bound; the
search was capped and is labelled partial.  A run to length 41 was killed
(SIGKILL) without output and contributed nothing.  An early version of the
auxiliary searcher had a transposed degree-3 index; it was caught by
cross-validation against the Python verifier and fixed before any number
from it was used.

**Recommended next packet.** (a) The shared-one exclusion at `L >= 5` --
the only remaining ingredient of the conditional two-petal reduction --
e.g. by a propagation argument at the shared vertex using all gapped
triples, or an explicit counterexample at larger `L`; (b) the multi-petal
case via the Euler-fibre identity (`t_w` of graphs with several branch
vertices); (c) if a shared-one equal-`2,3` pair is ever found, Theorem 4.3
of [x10-o1-share-506.md](x10-o1-share-506.md) gives the triple-balanced
two-petal truth and the degree-4 arm's remainder question changes.

**Branch and commit.** `research/506-s50-o1fibre-20261216`, based on
`origin/optimal-noisy` at `44bdfb90` with
`origin/research/506-s50-o1shareaudit-20261216` merged first; this note,
its verifier, the auxiliary search program and the O1 gap-map update are
committed on it (signed).
