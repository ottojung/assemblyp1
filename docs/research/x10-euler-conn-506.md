# The labelled Eulerian swap graph: the low-degree case proved, the excursion lemma, and the status of `(H_conn)` (#506 milestone 2, exactly `eps = 1/20`, Goal B)

Status: **research note; partial result; `(H_conn)` is neither proved nor
refuted here in general.** Proved here: the low-degree
(`indeg = outdeg <= 2`) uniqueness theorem (Theorem D2), the excursion lemma
in corrected form (Lemma X1, with the false strong form refuted), the trivial
parity invariant (Lemma Q1) and the bouquet case (Proposition B1). The general
connectivity of the labelled swap graph remains **open**; the exact finite
census of Section 7 finds no counterexample. **Independently audited (PASS
with repairs: [x10-euler-conn-audit-506.md](x10-euler-conn-audit-506.md));
the audit's repairs are applied (repair log below); not Lean-checked.**
Session 50, 2026-12-13, repair branch
`research/506-s50-eulerconnfix-20261213`, based on the audit branch
`origin/research/506-s50-eulerconnaudit-20261213` at `30fefb0c` (lineage:
`origin/research/506-s50-eulerconn-20261213` at `1e11b20f`, from
`origin/optimal-noisy` at `21743dd1`). This packet follows [x10-euler-506.md](x10-euler-506.md)
(Theorem U and Theorem E conditional on `(H_conn)`) and its audit
[x10-euler-audit-506.md](x10-euler-audit-506.md) (PASS with repairs; R2
load-bearing).

**No milestone is completed, no decoder is proved, and no general lower
bound is claimed.** Exactly `eps = 1/20` symmetric substitution; no other
noise rate is considered. No Lean, no manuscript change.

Companion finite verifier:
[`verify_506_x10_euler_conn.py`](verify_506_x10_euler_conn.py) (standard
library only; integers only; deterministic; no floating point in any
decision or printed value; about one second). Recorded output is in
Section 7.

Labels: **proved here**, **imported** (from a named note at its scope),
**verified finite** (exact bounded computation; evidence only), **external
standard**, **open**, **conjecture** (labelled).

## 0. Result

Throughout, `G` is a directed Eulerian multigraph (indeg = outdeg at every
vertex, weakly connected on its support), edges are labelled copies, and
`r_v = indeg(v) = outdeg(v)`. Definitions of occurrences, excursions,
adjacent excursion swap, adjacent pair swap and the labelled swap graph are
those of [x10-euler-506.md](x10-euler-506.md) Section 2 (quoted in
Section 1 below).

**Hypothesis `(H_conn)`** is, verbatim from the note:

> *For every labelled Eulerian circuits `C` (primitive type) and `D'` in the
> same graph, iterating Lemma Move from `C` towards `D'` (recomputing a
> shortest cycle excursion at each step) reaches `D'` in finitely many steps.
> Equivalently, the labelled swap graph is connected.*

**What this packet establishes.**

1. **Theorem U needs only connectivity, not the iteration** (Section 1):
   the proof of Theorem U uses a swap *path* from `C` to a lift of `D'`; it
   never uses that the specific Lemma Move iteration terminates. So
   connectivity of the labelled swap graph is a sufficient form of
   `(H_conn)`, and the "equivalently" in the note is an assertion about the
   iteration which this note does not prove.
2. **Theorem D2 (low-degree case, proved here).** If `r_v <= 2` at every
   vertex and a circuit `C` has no interleaved pair of vertices, then `G`
   has exactly one Eulerian circuit up to rotation. Consequently, if `G`
   has at least two Eulerian circuits up to rotation, every circuit has an
   interleaved pair.
3. **Lemma X1 (excursion lemma, proved here).** If `C` is primitive and
   every adjacent excursion swap of `C` is a rotation of its type sequence,
   then every vertex has at most two distinct excursion contents. The
   stronger conclusion "`r_v <= 2` for every `v`" is **false** (Section 5,
   explicit counterexample).
4. **Lemma Q1 (parity invariant, proved here and trivial).** In the
   low-degree case pair swaps flip exactly two pairings and excursion swaps
   none, so the switch-vector parity is invariant; it is trivially constant
   (always even) and cannot obstruct connectivity.
5. **Proposition B1 (bouquet case, proved here).** If exactly one vertex
   has `r_v >= 2`, the labelled swap graph is connected.
6. **Finite census** (Section 7, evidence only): the labelled swap graph is
   connected on all 1,422 balanced weakly connected directed multigraphs on
   `1..4` vertices in the listed multiplicity ranges, and every non-unique
   type class in the low-degree census exhibits an interleaved pair.

**What remains open.** General connectivity of the labelled swap graph
(equivalently, by this packet's reading, `(H_conn)` in the form Theorem U
uses). Theorem U and Theorem E therefore remain conditional exactly as in
the repaired note; the status lines of `x10-euler-506.md` are **not**
changed, because the proof did not close. No counterexample to connectivity
was found.

## 1. The statement and what Theorem U uses

From [x10-euler-506.md](x10-euler-506.md) Section 2 (imported verbatim in
substance): for a circuit `C` and a vertex `v`, the *occurrences* of `v` are
the positions `i` with `tail(e_i) = v`; the *excursions* at `v` are the
blocks of `C` between consecutive occurrences of `v` (cyclically). An
*adjacent excursion swap* swaps two consecutive excursions at some `v`.
For distinct vertices `v,w` whose occurrences are consecutive for their
vertices and interleaved cyclically (`v,w,v,w`), the *adjacent pair swap*
recombines the four arcs `S0,S1,S2,S3` between the cuts as `S0 S3 S2 S1`.

**Theorem U** (primitive form; conditional in the note on `(H_conn)`):
*Let `C` have primitive type sequence. Then `C` is the unique Eulerian
circuit of `G` up to rotation (as a type sequence) if and only if no
adjacent excursion swap and no adjacent pair swap produces a cyclic type
sequence different from that of `C`.*

The `(=>)` direction of the note's proof is: if `D'` is another circuit of
non-rotation type, take a labelled lift; by `(H_conn)` there is a swap path
from `C` to that lift; the path lemma then exhibits an adjacent swap of `C`
with non-rotation type. **Only the existence of a swap path is used.** Thus:

**Lemma 1.1 (proved here).** *If the labelled swap graph of every directed
Eulerian multigraph is connected, then `(H_conn)` holds in the form used by
Theorem U.*

*Proof.* Immediate from the preceding paragraph: the path lemma
([x10-euler-506.md](x10-euler-506.md) Section 2, proved there) consumes a
path, and connectivity supplies one for every pair `(C, D')`. The specific
iteration of Lemma Move is not used. ∎

*Remark.* The converse implication (the iteration terminates) is the other
half of the note's "equivalently"; it is not addressed here. Since
connectivity is what the proof needs, this packet treats connectivity as
the target.

## 2. Transition systems

Let `E` be the labelled edge set. A *transition system* is a family
`P = (P_v)` of bijections `P_v : In(v) -> Out(v)`. It defines a permutation
`tau_P` of `E` by `tau_P(e) = P_{h(e)}(e)` (`h(e)` the head). A *circuit* is
a transition system whose `tau_P` is a single cycle; its cyclic sequence of
edges is the Eulerian circuit, and two circuits are equal up to rotation
exactly when they have the same `tau_P` ([x10-euler-506.md](x10-euler-506.md)
Section 2, imported).

At a vertex `v` with `r_v = r`, the excursions of a circuit are the `r`
segments between consecutive `v`-occurrences; the pairing `P_v` is the
induced cyclic order of those segments. Reordering the excursions as blocks
of the cyclic sequence always yields another circuit (it is a single closed
trail using every edge once), and adjacent swaps generate every permutation
of the blocks. Hence:

**Lemma 2.1 (proved here).** *At `v`, the reachable transitions `P_v` by
sequences of adjacent excursion swaps at `v` (all other `P_w` fixed) are
exactly the `r_v`-cycles on the current arcs.*

*Proof.* Every permutation of the blocks is reachable by adjacent swaps and
every intermediate sequence is a circuit, so every cyclic order, i.e. every
`r_v`-cycle, is reachable; conversely a circuit requires the arc
permutation to be a single cycle. ∎

Two further immediate facts, used below.

**Fact 2.2 (proved here).** *Rotating a circuit does not change `P`.* Hence
two circuits with different `P` are not rotations of each other.

**Fact 2.3 (proved here).** *A transposition at a single vertex always
disconnects a circuit:* if `tau` is a single cycle and `beta` a transposition
of two edges, then `tau beta` has an even number of cycles (`sign(tau beta)
= sign(tau) sign(beta) = (-1)^{L-1}(-1) = (-1)^L`, and a permutation with `c`
cycles has sign `(-1)^{L-c}`), in particular not one. This is why the
single-vertex move is an `r_v`-cycle (an even permutation) and why an odd
change at `v` is only realizable together with an odd change at another
vertex.

## 3. The low-degree case

This section assumes `r_v <= 2` for every vertex. At `r_v = 2` there are two
bijections `In(v) -> Out(v)`, differing by a transposition; at `r_v = 1`
there is one. By Lemma 2.1 the two `r_v = 2` bijections are both `2`-cycles
on their own arcs, but an adjacent excursion swap at `v` is a rotation of the
whole circuit (it swaps the two blocks), so it changes nothing. The only
non-trivial moves are adjacent pair swaps.

**Lemma 3.1 (interleaving; proved here).** *Let `r_v <= 2` everywhere. Let
`v, w` be interleaved in the circuit `C` (`v,w,v,w` around the circle), with
the four cuts as in the note's pair-swap definition. Then the adjacent pair
swap `S0 S3 S2 S1` is a legal move and produces a circuit `C'` with
`P'_v != P_v` and `P'_w != P_w`; in particular `C'` is not a rotation of
`C`.*

*Proof.* The endpoint check of the note shows `S0 S3 S2 S1` is a closed trail
using every copy once; it is a single circuit because `S0,S1,S2,S3` are
consecutive segments of the single circuit `C`. Equivalently, in the
transition-system picture, the swap changes `P_v` and `P_w` by the
transpositions determined by the cuts: preceding `S0` at `v` came from the
end of `S3` and now comes from the end of `S1`, and dually at `w`; both
bijections on two elements are replaced by the other one. Since a rotation
preserves `P` (Fact 2.2), `C'` is not a rotation of `C`. ∎

**Theorem D2 (laminar uniqueness; proved here).** *Let `r_v <= 2` at every
vertex. If a circuit `C` has no interleaved pair of vertices, then `G` has
exactly one Eulerian circuit up to rotation.*

*Proof.* By induction on the number of vertices with `r_v = 2`.

*Base:* if `r_v = 1` everywhere, `G` is a single directed cycle (balanced,
weakly connected), so its circuit is unique.

*Step:* suppose some `r_v = 2`. In `C`, `v` has two occurrence positions and
two excursions `E, F` (the segments between them). Among all `r = 2`
vertices choose `v` and an excursion `E` of `v` minimal (innermost) in the
laminar family of occurrence intervals; by minimality no occurrence of an
`r = 2` vertex lies strictly inside `E`. Hence every vertex whose tail
occurs inside `E` has `r = 1`. Therefore `E` is a closed trail at `v` which
every Eulerian circuit must traverse contiguously (at a vertex with `r = 1`
the outgoing edge is forced). In any circuit, `E` is followed by `E` or by
the first edge of the other `v`-excursion `F`; followed by `E` would make
`E` a closed sub-circuit separated from the nonempty remainder, so `E` is
followed by `F`, and dually `F` by `E`: the pairing `P_v` is the same in
every circuit. Delete `E` from `G` to obtain `G'` (still balanced and weakly
connected: the internal vertices of `E` have no other edges, since they
have `r = 1`, and `E, F` share only `v`). Circuits of `G` biject with
circuits of `G'` (insert `E` at the unique visit to `v`, which now has
`r_v = 1`). The cyclic order of the remaining `r = 2` occurrences is
unchanged, so `C` restricted to `G'` has no interleaved pair; by induction
`G'` has one circuit, hence `G` does. ∎

**Corollary 3.2 (proved here).** *In the low-degree case, if `G` has at least
two Eulerian circuits up to rotation, then every circuit has an
interleaved pair.*

*Proof.* Contrapositive of Theorem D2. ∎

**Lemma Q1 (parity invariant; proved here, and trivial).** *Let `r_v <= 2`.
Any adjacent pair swap flips the pairing at exactly two vertices (at `r = 2`
the two bijections differ by a transposition), and no adjacent excursion swap
changes any pairing (it is a rotation). Hence, for a fixed reference
circuit `C0` and any circuit `C`, the number
`#{v : P_v(C) != P_v(C0)}` changes by `0` or `+-2` along every swap, so its
parity is invariant. Since it is `0` at `C0`, the parity is always even: the
invariant is trivially constant and cannot obstruct connectivity.* (The
single parity class observed in the census of Section 7 is therefore
automatic, not evidence.)

*Proof.* At `r_v = 2` the two bijections `In(v) -> Out(v)` differ by a
transposition, so a pair swap changes exactly the two pairings at its two
vertices; an excursion swap is a rotation of the circuit and changes no
`P_v` (Fact 2.2). Hence the count changes by `0` or `+-2` and its parity is
constant along the swap graph; it is `0` at `C0`. ∎

## 4. The excursion lemma in corrected form

**Lemma X1 (excursion lemma; proved here).** *Let `C` be a circuit of
primitive type. Suppose every adjacent excursion swap of `C` produces a
cyclic type sequence that is a rotation of the type sequence of `C`. Then at
every vertex `v` there are at most two distinct excursion contents.*

*Proof.* Fix `v` and let `E_1,...,E_r` be its excursions in cyclic order,
with contents (type sequences) `s_i`, indices mod `r`. For each `i`, let
`C_i` be the circuit obtained from `C` by the adjacent excursion swap of
`E_i` and `E_{i+1}`. By hypothesis the type sequence of `C_i` is a rotation
of that of `C`. A rotation preserves tails, hence `v`-occurrences and the
segmentation into `v`-excursions, and only shifts the cyclic order of the
blocks. Reading the `v`-excursion contents of `C_i` therefore gives the
cyclic word obtained from `s = (s_1,...,s_r)` by transposing `s_i` and
`s_{i+1}`. Hence

> for every `i`, the cyclic word `tau_i(s)` is a cyclic shift of `s`,
> where `tau_i` transposes positions `i` and `i+1`.   (★)

We prove: *a cyclic word satisfying (★) for every `i` has at most two
distinct letters.* For `r <= 2` this is clear, so let `r >= 3` and suppose
for contradiction that at least three distinct letters occur. Choose `i`
with `s_i != s_{i+1}` (such an `i` exists, since otherwise all letters
would be equal). By (★) there is `k`, not `0` mod `r`, with
`tau_i(s)(j) = s(j-k)` for every `j` (indices mod `r`). Since
`tau_i(s)(j) = s(tau_i(j))`, this says `s(tau_i(u+k)) = s(u)` for every
`u`, i.e. `s` is invariant under `pi = tau_i o rho_k` (`rho_k` the rotation
`j |-> j+k`).

Let `d = gcd(k,r)`. The cycles of `rho_k` are the `d` residue classes mod
`d`, each of length `r/d`. If `d = 1`, then `rho_k` is a single `r`-cycle;
composing a single cycle with a transposition gives a permutation with
exactly two cycles, so a `pi`-invariant word takes at most two values,
contradicting the three distinct letters. If `d >= 2`, then `i` and `i+1`
lie in different cycles of `rho_k`; the transposition `tau_i` merges
exactly those two cycles, so `i` and `i+1` lie in one cycle of `pi`, and
invariance forces `s_i = s_{i+1}`, contradicting the choice of `i`. In both
cases the contradiction shows that at most two distinct contents occur. ∎

*Remark.* If `r_v >= 2` and **all** excursions at `v` have the same content
`E`, then `C = E^{r_v}` as a cyclic sequence, so `C` is imprimitive; since
`C` is primitive this cannot happen. So under the hypothesis of Lemma X1
every vertex has `r_v = 1` or exactly two distinct excursion contents.

## 5. The strong form of the excursion lemma is false

The tempting conclusion "`r_v <= 2` for every `v`" is **false**. Counterexample
(exact): `G` with vertices `0, 1` and edges

```
e0 : 0 -> 1,  e1 : 1 -> 0,  e2 : 1 -> 1,  e3 : 1 -> 1
```

and the circuit `C = (e0, e3, e2, e1)`. Its type sequence is
`A B B C` with `A = (0,1)`, `B = (1,1)`, `C = (1,0)`, which is primitive
(`BBAC` is not a power: no divisor `d in {1,2}` gives a period). Vertex `1`
has `r_1 = 3`; its excursions are `[B], [B], [C A]`, so there are exactly two
distinct contents and every excursion swap is a rotation (swapping the two
`B` blocks is invisible; swapping `B` with `[C A]` is a cyclic shift because
the cyclic word is `B B C A`). The graph has a unique type class. This is
recorded as a failed approach: the excursion argument alone cannot reduce
Theorem U to the low-degree case.

## 6. The bouquet case

**Proposition B1 (proved here).** *If exactly one vertex `v` has `r_v >= 2`
(all others `r = 1`), the labelled swap graph is connected.*

*Proof.* Every edge lies on a path from `v` to `v` (a vertex with `r = 1`
has one in- and one out-edge, and the graph is weakly connected), so the
arcs at `v` are determined by `G` alone, and a circuit is exactly a cyclic
order of the `r_v` arcs. Adjacent excursion swaps at `v` generate every
cyclic order, and every intermediate is a circuit (Lemma 2.1). ∎

## 7. Finite census

`python3 docs/research/verify_506_x10_euler_conn.py` (standard library
only; integers only; deterministic; no floating point in any decision or
printed value). It checks:

- [A] `AABABB` at order `3`: both circuits primitive, degree pattern
  `1,1,2,2`, every excursion swap of the first circuit is a rotation, the
  full swap graph is connected with the two circuits in one component;
- [B] the excursion lemma (Lemma X1): on the census, every primitive
  circuit all of whose excursion swaps are rotations has at most two
  distinct excursion contents at every vertex;
- [C] connectivity of the labelled swap graph on the census (evidence);
- [D] the low-degree case: `r <= 2` graphs, every primitive circuit with no
  interleaved pair lies in a unique type class (Theorem D2), and the parity
  invariant is trivial (always even);
- [E] the bouquet case (`0 -> 0` loops, and one branching vertex).

The census is: all balanced weakly connected directed multigraphs on
`1` vertex (multiplicities `<= 4`, at most `6` edges), `2` vertices
(`<= 3`, at most `8`), `3` vertices (`<= 2`, at most `7`), `4` vertices
(`<= 1`, at most `8`), with parallel copies sharing a type (as in de Bruijn
graphs, where the type of `u -> v` is the `15`-mer determined by `u, v`).
It is finite evidence, not a proof of connectivity. Recorded output
2026-12-13:

```
[ok] [A] AABABB: excursion swaps are rotations, pair swap reconnects
[ok] [B] excursion lemma on census (1422 graphs, 4877 circuits)
[ok] [C] swap graph connected on census (1422 graphs)
[ok] [D] laminar uniqueness + trivial parity (660 r<=2 graphs)
[ok] [E] bouquet case (24 and 6 circuits)
OK: all x10-euler-conn checks passed (7683 checks)
```

## 8. What this does to Theorem U and Theorem E

- **Theorem U** remains conditional on `(H_conn)` in the form of connectivity
  of the labelled swap graph. This packet proves it in the low-degree case
  (at the level of labelled circuits, Theorem D2, plus the type-level remark
  below), proves the excursion and parity lemmas, and records exact finite
  evidence. It does **not** close the general case.
- **Type level caveat.** Theorem D2 and Lemma 3.1 are statements about
  labelled circuits. With parallel copies of one type, two distinct labelled
  circuits can share a type class, so "different labelled circuit" does not
  by itself give a "non-rotation type swap". A concrete low-degree example
  (from the census): the graph with edges `0->2`, `1->0`, `1->2`, `2->1`,
  `2->1` has a primitive circuit with an interleaved pair (`2`,`1`) yet only
  one type class, because the interleaved pair consists of two copies of the
  same type `(2,1)`. The verifier checks that a non-unique type class always
  has an interleaved pair (the contrapositive of Theorem D2); the converse
  is false and the type-level step is **not proved here**.
- **Theorem E** is unchanged: it is conditional on Theorem U, hence on
  `(H_conn)`. No status line of [x10-euler-506.md](x10-euler-506.md) is
  changed, since no proof closed.

## 9. Limitations and failed approaches

- **General connectivity is open here.** No counterexample was found (the
  1,422 census graphs; and the independent audit's recorded exhaustive
  extended search on 2-5 vertices, 59,187 graphs, reproducible with
  `python3 docs/research/verify_506_x10_euler_conn_audit.py --extended`),
  but no proof is claimed. The general cases proved here are the low-degree
  case (Theorem D2) and the bouquet case (Proposition B1).
- **Failed: deriving `r_v <= 2` from the no-non-rotation hypothesis.**
  Refuted by the loop counterexample of Section 5 (two distinct excursion
  contents at an `r = 3` vertex with all excursion swaps rotations).
- **The parity invariant is trivial (Lemma Q1).** It is always even, so it
  cannot obstruct connectivity; the census's single parity class is
  automatic.
- **Failed: group-theoretic transposition accounting.** Single-vertex moves
  generate the even permutations at each vertex and pair swaps give odd
  changes at two vertices; the generated group is the full even-total kernel
  (no group obstruction), but keeping `tau` a single cycle at every
  intermediate step is exactly the unresolved constraint.
- **Not proved: the "equivalently" in `(H_conn)`.** Connectivity gives a
  path but not termination of the specific Lemma Move iteration.
- Exactly `eps = 1/20`. No Lean, no manuscript change, no milestone
  completion.

## Repair log

Repairs from the independent audit
[x10-euler-conn-audit-506.md](x10-euler-conn-audit-506.md), applied as
separate signed commits on this branch (oldest first); the audit's own note
and verifier are unchanged.

- **R1** (audit Section 4): Lemma X1's invalid induction over all block
  permutations is replaced by the audit's complete repair, written out in
  full in Section 4 (the transposition-shift relation (★) and the
  rotation/transposition cycle count). Commit `82075e1d`.
- **R2c** (audit Section 6): Lemma Q1 is restated as trivially constant
  (always even), and the "triviality open" claims are removed from
  Section 0, Section 9 and the ledger; the note's verifier [D] now asserts
  `parities == {0}`, with the check count unchanged at 7,683. Commit
  `16d5cce5`.
- **R2a** (audit Section 10): the status line's census reference is
  Section 7, not Section 6. Commit `8ba79165`.
- **R2b** (audit Section 10): Section 9 no longer says the low-degree case
  is the only general case; the bouquet case (Proposition B1) is named too.
  Commit `d67ea8c8`.
- **R2d** (audit Sections 9--10): the unrecorded "earlier working searches
  on 2-5 vertices" are replaced by the audit's recorded exhaustive extended
  search (59,187 graphs;
  `python3 docs/research/verify_506_x10_euler_conn_audit.py --extended`).
  Commit `c354936d`.

## Ledger

- **Question.** Prove or refute `(H_conn)` of the repaired
  [x10-euler-506.md](x10-euler-506.md) (connectivity of the labelled
  Eulerian swap graph under adjacent excursion swaps and adjacent pair
  swaps), exactly as stated, handling loops and parallel edges; if it is
  stronger than needed, prove what suffices
  (#506 milestone 2, exactly `eps = 1/20`, Goal B).
- **Result.** **Not closed in general.** Proved here: only a swap *path* is
  needed for Theorem U (Lemma 1.1); the low-degree uniqueness theorem
  (Theorem D2) and its corollary; the excursion lemma in corrected form
  (Lemma X1) with the false strong form refuted (Section 5); the trivial
  parity invariant (Lemma Q1); the bouquet case (Proposition B1). Connectivity of the
  labelled swap graph remains **open**; no counterexample exists in the
  exact census (1,422 graphs). `(H_conn)` is neither proved nor refuted.
- **Epistemic class.** Analytical research note, partial; independently
  audited (PASS with repairs; the repairs are applied, see the repair log),
  not Lean-checked. Theorems and lemmas are proofs; the census is exact
  finite computation, evidence only.
- **Assumptions.** The #506 scope lock (exactly `eps = 1/20`); the imported
  definitions of [x10-euler-506.md](x10-euler-506.md) Section 2 at their
  scope; `r_v <= 2` in Section 3; the recorded imports of that note are
  untouched here (this note proves nothing about `E_15`, `T_16` or `RES`).
- **Evidence.** Proofs in Sections 1--6; the verifier of Section 7
  (7,683 checks, exact integers).
- **Failed approaches.** See Section 9: `r_v <= 2` from the criterion
  (refuted); parity obstruction (invariant found; it is trivial, always
  even, so no obstruction); group-theoretic transposition generation
  (blocked by the single-cycle constraint).
- **Recommended next packet.** Prove connectivity in the remaining
  multi-excursion case, or find a counterexample by pushing the exact
  census to larger graphs; a second independent target is the type-level
  step of Section 8. Do not update the Theorem U/E status lines until the
  general proof closes.
- **Branch and commit.** `research/506-s50-eulerconnfix-20261213`, based on
  `origin/research/506-s50-eulerconnaudit-20261213` at `30fefb0c` (lineage:
  `origin/research/506-s50-eulerconn-20261213` at `1e11b20f`, from
  `origin/optimal-noisy` at `21743dd1`). Files:
  `docs/research/x10-euler-conn-506.md`,
  `docs/research/verify_506_x10_euler_conn.py` (the audit note and verifier
  are on the base branch).
