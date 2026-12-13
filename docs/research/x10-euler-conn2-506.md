# Swap-graph connectivity in general by contraction induction: `(H_conn)` proved in the form Theorem U uses, so Theorems U and E of `x10-euler-506.md` become unconditional modulo their recorded imports (#506 milestone 2, exactly `eps = 1/20`, Goal B)

Status: **research note; the connectivity form of `(H_conn)` is proved here
(Theorem C, Section 4); not independently audited; not Lean-checked.**
Session 50, 2026-12-13, branch `research/506-s50-eulerconn2-20261213`, based
on `origin/optimal-noisy` at `59dd9363`. This packet follows
[x10-euler-506.md](x10-euler-506.md) (Theorem U and Theorem E conditional on
`(H_conn)`), its audit [x10-euler-audit-506.md](x10-euler-audit-506.md),
[x10-euler-conn-506.md](x10-euler-conn-506.md) (low-degree case, bouquet
case, excursion lemma X1, parity invariant; general connectivity left open)
and its audit [x10-euler-conn-audit-506.md](x10-euler-conn-audit-506.md)
(no counterexample in 59,187 graphs). Per the packet instructions the status
lines of `x10-euler-506.md` are **not** changed here; Section 5 lists the
exact edits needed once this note is audited.

**No milestone is completed, no decoder on all of `T_16` is proved, and no
general lower bound is claimed.** Exactly `eps = 1/20` symmetric substitution;
no other noise rate is considered. No Lean, no manuscript change. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2).

Companion finite verifier:
[`verify_506_x10_euler_conn2.py`](verify_506_x10_euler_conn2.py) (standard
library only; integers only; deterministic; no floating point in any decision
or printed value; full run about 100 seconds on this machine). Recorded
output is in Section 6.

Labels: **proved here**, **imported** (from a named note at its scope),
**verified finite** (exact bounded computation; evidence only), **open**.

## 0. Result

Definitions (occurrences, excursions, adjacent excursion swap, adjacent pair
swap, labelled swap graph, pairings `pi_D`, cycle excursions) are those of
[x10-euler-506.md](x10-euler-506.md) Section 2, quoted in Section 1.

**Theorem C (connectivity; proved here).** *Let `G` be any directed Eulerian
multigraph (indeg = outdeg at every vertex, weakly connected on its support;
loops and parallel edges allowed). Then the labelled swap graph of `G`
(vertices: labelled Eulerian circuits; steps: adjacent excursion swaps and
adjacent pair swaps) is connected.*

**Corollary (status of `(H_conn)`).** `(H_conn)` holds in the form in which
Theorem U uses it: for every labelled circuits `C`, `D'` in the same graph
there is a swap path from `C` to `D'`. Indeed Theorem C gives such a path
for every pair; the proof of Theorem U in [x10-euler-506.md](x10-euler-506.md)
Section 2 consumes only a path (via its path lemma), as already observed in
[x10-euler-conn-506.md](x10-euler-conn-506.md) Lemma 1.1. Consequently:

- **Theorem U (primitive form) is unconditional** at exactly its stated
  scope (Section 5).
- **Theorem E is unconditional modulo exactly the imports its proof already
  records** — (I-P), (I-YARD), (I-FE15), (I-K14), (I-SPEC) and the recorded
  `REFL` reading — at unchanged scope (Section 5).

**Not proved here.** The literal first sentence of `(H_conn)` in
[x10-euler-506.md](x10-euler-506.md) — *iterating Lemma Move (recomputing a
shortest cycle excursion at each step) reaches `D'`* — is not proved, and
the note's word "Equivalently" is still an unproved assertion about that
specific iteration. Theorem U's proof never uses the iteration, only a
path, so this does not affect Theorems U/E. Termination of the Lemma Move
iteration remains open and is not needed (Section 7).

The proof is by induction on `|E|` (Section 4). One target pairing
`e -> f` is imposed using the imported Lemma Move (Section 1.3), the pair
`ef` is contracted to one edge, the induction hypothesis connects the
contracted circuits, and each move of the contracted graph is lifted back
to a path in `G` (Lift Lemma, Section 3). This is the contraction induction
the previous audit found invalid in its earlier form; the lift is checked
case by case here, including the configuration where the contracted edge
lies inside the short side of a pair swap at the contraction vertex. That
configuration is exactly where the naïve one-step lift fails (Section 7);
the proof lifts it by one pair swap through `f`, followed by bubbling
excursions at the contraction vertex (Steps A–B, Section 3.4).

## 1. Preliminaries and imports

### 1.1 Definitions (imported)

From [x10-euler-506.md](x10-euler-506.md) Section 2: for a circuit `C` and
vertex `v`, the *occurrences* of `v` are the positions with tail `v`; the
*excursions* (here also called *v-arcs*) at `v` are the blocks between
consecutive occurrences. An *adjacent excursion swap* swaps two cyclically
consecutive excursions at some `v`. For distinct `v,w` with forward-
consecutive occurrence pairs interleaved cyclically (`v,w,v,w`), the
*adjacent pair swap* recombines the four arcs `S0,S1,S2,S3` between the cuts
(in cyclic order) as `S0 S3 S2 S1`. Both operations produce Eulerian
circuits (endpoint check there). A loop at `v` is always alone as a
`v`-excursion. Copies are labelled; `pi_D(e)` is the successor of `e` in
`D`; `pi_D` restricts at each `v` to a bijection `In(v) -> Out(v)`. A
`D`-excursion `F` at `v` is a *cycle excursion* for `(D,D')` if
`pi_{D'}(last(F)) != pi_D(last(F))` (equivalently `F` lies in a nontrivial
cycle of `pi_D^{-1} pi_{D'}` at `v`). The *labelled swap graph* has labelled
circuits as vertices and the two swap types as steps.

Circuits correspond to transition systems (families of bijections
`P_v : In(v) -> Out(v)`) whose successor permutation `tau_P` is a single
cycle; two circuits are equal up to rotation iff they have the same `P`
([x10-euler-conn-506.md](x10-euler-conn-506.md) Section 2, imported).

### 1.2 Two structural lemmas (proved here)

**Lemma A (v-arcs are determined outside `v`).** *Fix a vertex `v` and
pairings `P_x` for all `x != v`. Then the partition of the edge set into
`v`-arcs is the same for every circuit with those pairings outside `v`.*

*Proof.* A `v`-arc starts at an outgoing edge `g` from `v` and follows
`pi` until the first edge whose head is `v` (that edge is its last; the
next edge is the start of the next arc; a loop at `v` is an arc of length
1). For every edge except those with head `v`, `pi(e) = P_{h(e)}(e)` with
`h(e) != v` is fixed. Starting from each fixed `g`, the arc is therefore
generated inductively by fixed data. ∎

**Lemma B (reordering at one vertex).** *Fix pairings outside `v`. From any
circuit, adjacent excursion swaps at `v` alone reach every circuit with the
same pairings outside `v`; every intermediate is a circuit.*

*Proof.* By Lemma A the `v`-arcs are fixed blocks, each a closed trail
`v -> ... -> v`. Concatenating them in any order is a single circuit, and
the resulting pairing `P_v` is determined by the cyclic order of the
blocks. Adjacent excursion swaps swap cyclically adjacent blocks; adjacent
transpositions generate the full symmetric group on a list (linearize both
orders at a common block and bubble-sort to the target order; every swap
used is of cyclically adjacent blocks). Hence every cyclic order, i.e.
every circuit with the given outside pairings, is reached, with circuits
throughout. ∎

### 1.3 Lemma Move in pi-form (imported)

**Lemma Move (pi-form; imported from [x10-euler-506.md](x10-euler-506.md)
Section 2, proved there and audited there).** *Let `D != D'` be labelled
circuits in the same graph and `E` a shortest cycle excursion of `D` for
`(D,D')` at `v`. Then there is a sequence of allowed swaps from `D` to a
circuit `D1` with `pi_{D1}(e*) = pi_{D'}(e*)`, where `e* = last(E)` in the
clean case and `e* = pin` (the first interior copy of `E` where the
pairings differ) in the unclean case.*

The three cases of the imported proof give exactly this conclusion: clean
— bubbling the `D`-block starting with `a* = pi'(last(E))` to immediately
after `E` makes `pi(last(E)) = a*`; unclean with `g != wprev` — bubbling
the `D`-excursion at `w = h(pin)` starting with `g = pi'(pin)` to
immediately after the excursion ending at `pin` makes `pi(pin) = g`;
unclean with `g = wprev` — the adjacent pair swap at `(v,w)` with cuts
`s, f, vend, wprev` makes `pi(pin) = wprev = g`. (Notation as in the
imported proof.) A shortest cycle excursion exists whenever `D != D'`:
some `P_v` differs, so `pi_D^{-1} pi_{D'}` at `v` has a nontrivial cycle,
whose excursions are cycle excursions; the set is finite and nonempty.

## 2. Contraction of one imposed pairing

Fix distinct edges `e != f` with `h(e) = t(f) = v`; write `u = t(e)`,
`w = h(f)` (any of `u,w` may equal `v`, and `u = w` is allowed).
Let `S_{e,f}` be the set of circuits with `pi(e) = f`, and let `G'` be the
graph obtained by deleting `e,f` and adding one new edge `E : u -> w`
(the *contracted edge*). `G'` is balanced: `e` contributes out at `u`,
in at `v`; `f` contributes out at `v`, in at `w`; `E` restores out at `u`
and in at `w`, and `v` loses one in and one out.

**Lemma 2.1 (contraction bijection; proved here).** *Replacing the
consecutive block `ef` by `E` gives a bijection from `S_{e,f}` to the
circuits of `G'` (when `S_{e,f}` is nonempty, `G'` is weakly connected on
its support, so the induction hypothesis of Section 4 applies to it).*

*Proof.* If `C in S_{e,f}`, replacing `ef` by `E` is legal at the
junctions: `t(e) = u` precedes `E`, `E` ends at `w = h(f)` where `C`
continues, and all other adjacencies are unchanged; the result is a closed
trail using every edge of `G'` once, hence a circuit, and a spanning
closed trail makes the support weakly connected. Conversely expanding
`E` to `ef` in a circuit of `G'` is legal symmetrically. The two maps are
inverse. ∎

Pairings correspond under the bijection as follows: at `u`, outgoing `e`
is replaced by `E`; at `w`, incoming `f` is replaced by `E`; at `v`, the
pairing `e -> f` is deleted; elsewhere pairings are identical. Occurrences
correspond: `x`-occurrences for `x != v` are unchanged except that if
`x = u` the occurrence `E` corresponds to `e`; `v`-occurrences in `G'`
are those of `G` with the `f`-occurrence removed (if also `u = v`, the
`e`-occurrence, which then is a `v`-occurrence immediately before `f`,
likewise disappears as a separate occurrence, absorbed into the merged
arc below).

In a circuit `C in S_{e,f}`, let `P` be the `v`-arc ending with `e` and
`F` the `v`-arc starting with `f`; `P` and `F` are distinct unless
`r_v = 1` (then `P` followed by `F` is the whole circuit and `pi(e) = f`
is forced). In `G'`, `P` and `F` merge into one `v`-arc
`PF' = (P - e) E (F - f)`; all other `v`-arcs are unchanged.

## 3. The Lift Lemma

**Lemma 3.1 (lift; proved here).** *Let `C in S_{e,f}`, `C' = pi(C)` its
image in `G'`, and `N'` a neighbour of `C'` by one adjacent excursion swap
or adjacent pair swap in `G'`. Then `lift(N')` is reachable from `C` by a
sequence of allowed swaps in `G` (the sequence need not stay inside
`S_{e,f}`).*

Throughout, "forward-consecutive" means consecutive occurrences in the
forward cyclic direction, as in the pair-swap definition. A pair swap in
`G'` at `(x,y)` uses forward pairs with forward arcs: for the `x`-pair
the arc `x1 -> x2` contains no other `x`-tail; similarly for `y`.

### 3.1 Excursion swaps at `x != v`: one step

`x`-arcs of `C'` and `C` correspond by expanding `E` to `ef` in the unique
arc containing it: if `x = u` the arc starting with `E` corresponds to the
arc starting with `e`; if `x = w` the arc ending with `E` corresponds to
the arc ending with `f` (its successor is a `w`-tail in both graphs; if
`x = u = w` the arc `[E]` corresponds to `[e,f]`, consistent with both);
otherwise `E` is interior to its arc. Cyclic order and hence adjacency of
arcs are preserved, so swapping the corresponding two arcs in `C` is an
adjacent excursion swap at `x` and its image is `N'`. ∎

### 3.2 Excursion swaps at `v` in `G'`: one or two steps

By Section 2, `v`-arcs of `C'` are those of `C` with `P,F` merged to `PF'`
(so `r'_v = r_v - 1`; if `r'_v <= 1` there is no excursion swap at `v` in
`G'`). If the swapped pair does not involve `PF'`, it is a pair of
cyclically adjacent arcs in `C` as well (the merged slot expands to the
consecutive pair `P,F`), and the same swap in `C` lifts it in one step.
If `PF'` is swapped with a neighbouring arc `X`: in `C` the three arcs
are consecutive. If the order is `P,F,X`, swap `F,X` then `P,X`
(giving `X,P,F`); if `X,P,F`, swap `X,P` then `X,F` (giving `P,F,X`).
Each swap is an adjacent excursion swap at `v` in `G`, the composite is
`lift(N')`, and `pi(e) = f` may fail at the intermediate circuit; that is
allowed. ∎

### 3.3 Pair swaps at `(x,y)` with `v` not involved: one step

Occurrences of `x` (resp. `y`) in `C` correspond to those in `C'`:
unchanged edges, plus, when `x = u`, `E <-> e`. Forward-consecutive pairs
correspond: an inserted tail in the expanded circuit is `e` (tail `u`) or
`f` (tail `v`); since `v` is neither `x` nor `y`, `f` is never an
inserted `x`- or `y`-tail; and if `x = u`, an interior inserted `e` would
already be an interior `E`-tail in `C'`, contradicting consecutiveness in
`C'`, so inserted tails occur only at the boundary of the forward arc or
outside it. Interleaving order is preserved (expansion is inside one
segment, or at a segment boundary when the cut edge is `E` itself, which
then corresponds to `e`). The pair swap in `C` with the corresponding
cuts recombines the expanded segments exactly as `N'` recombines the
segments of `C'`, i.e. it produces `lift(N')`. ∎

### 3.4 Pair swaps at `(v,y)`: Steps A and B

Let the `G'` move have forward pairs `(v1,v2)` at `v` and `(y1,y2)` at
`y`, `y != v`, with cuts in cyclic order `v1,y1,v2,y2` and segments
`S0` (`v1->y1`), `S1` (`y1->v2`), `S2` (`v2->y2`), `S3` (`y2->v1`).
The `v`-forward arc is `S0+S1`; the `y`-forward arc is `S1+S2`. The edge
`E` lies in exactly one segment. In `C`, exactly one new `v`-tail appears
inside that segment, namely `f` (and, when `u = v`, also `e` immediately
before `f`; then `E` itself is a `v`-tail in `C'`, so `E` in `S0` forces
`E = v1` and `E in S1` is impossible, since `S1` lies in the interior of
the `v`-forward arc `v1->v2` except for its endpoints — in particular
`E in S1` implies `u != v`).

**Case `E in S2` or `S3` (outside the `v`-short side): one step.**
The `v`-pair is still forward-consecutive in `C` (no inserted `f` in
`S0+S1`). The `y`-pair is still forward-consecutive: the only inserted
tails on the `y`-forward arc `S1+S2` could come from `E in S2`; inserted
tails are `e` (tail `u`) and `f` (tail `v`); if `y` equals neither, there
is nothing to check; if `y = u`, an interior `E` in `S2` would be an
interior `y`-tail in `C'`, contradicting `y`-cuts consecutive in `C'`,
and `E` as the first edge of `S2` would force `u = v = y`, excluded.
The pair swap in `C` with the corresponding cuts (a `v`-cut equal to `E`
when `u = v` corresponds to `e`) expands the segment containing `E` and
recombines as in `G'`, giving `lift(N')`. ∎ (of this case)

**Case `E in S0` or `S1` (inside the `v`-short side): Steps A and B.**
Now `f` is a `v`-tail inside the `v`-forward arc, so the same cuts are
not a legal pair swap in `G`. Replace one `v`-cut by `f`:

- If `E in S0`, use in `C` the pair swap at `(v,y)` with forward `v`-pair
  `(f, v2)` and `y`-pair `(y1,y2)`. Legality: the forward arc
  `f -> v2` is the suffix of expanded `S0` followed by `S1`; it contains
  no `v`-tail (the suffix consists of old edges that were interior to
  `S0` in `C'`, and `S1` is unchanged, with no `v`-tail interior;
  inserted `e` when `u = v` precedes `f`, hence is not on this arc).
  The `y`-forward arc `S1+S2` contains no `E`, hence no inserted tail.
  Cyclic order `f,y1,v2,y2` is interleaved.
- If `E in S1` (so `u != v` by the remark above), use the pair swap with
  forward `v`-pair `(v1, f)` and `y`-pair `(y1,y2)`. Legality: the
  forward arc `v1 -> f` is `S0` followed by the prefix of expanded `S1`
  up to `e`; it contains no `v`-tail (`S0` and the prefix consist of old
  edges interior to the `v`-forward arc in `C'`, plus inserted `e` whose
  tail is `u != v`). On the `y`-forward arc `S1+S2`, inserted tails are
  `e` (tail `u`) and `f` (tail `v`); if `y notin {u,v}` (and `y != v`
  always) there is no new `y`-tail; if `y = u`, then `E` in `S1` would
  be a `y`-tail in the interior of the `y`-forward arc in `C'` unless
  `E` is the first edge of `S1` (the `y1` edge itself), in which case in
  `C` the inserted `e` sits at the `y1` boundary and `f` is not a
  `y`-tail, so consecutiveness is preserved. Cyclic order
  `v1,y1,f,y2` is interleaved. (Cut positions are distinct: a cut edge
  for `v` has tail `v` and a cut edge for `y` has tail `y != v`, so
  `f` resp. `e` cannot coincide with a `y`-cut.)

Let `R` be the result of this pair swap in `C` (**Step A**). A pair swap
at `(v,y)` transposes at `y` the successors of the two incoming edges
immediately preceding the `y`-cuts, and changes no pairing outside
`{v,y}` (endpoint check, imported). The last edges before `y1` and
`y2` in `C` are the same as the transposed pair in `N'` read back
through the contraction: segments ending at `y1` resp. `y2` end in `C'`
with some edge `beta` (possibly `E` itself, which under the bijection
corresponds to `f` when `y = w`, including the case `y = u = w`); the
expanded segment in `C` ends with the same old edge, resp. with `f` in
place of `E`. Hence `P_y(R) = P_y(lift(N'))`, and `R` and `lift(N')`
both differ from `C` only at `v` and `y`, so they agree on every
`P_x` with `x != v`. By Lemma A they have the same `v`-arcs. By Lemma B,
adjacent excursion swaps at `v` reorder `R`'s arcs to those of
`lift(N')` (**Step B**), reaching `lift(N')`. ∎ (of this case)

This completes Lemma 3.1. Note where the old induction failed and this
one does not: the hypothesis is *not* assumed to be inherited by an
arbitrary swapped circuit. Instead one pairing is imposed once
(Lemma Move), both endpoints of the remaining path lie in `S_{e,f}` by
construction, and every auxiliary circuit used in the lift (Step A
intermediates, `S`-violating excursion rotations in 3.2) is an ordinary
circuit of `G` reached by allowed swaps; no connectivity hypothesis is
needed for them.

## 4. Proof of Theorem C

Induction on `L = |E|`. For `L = 1` the graph is one loop and the circuit
is unique. For `L = 2` the possibilities are two loops at one vertex or a
2-cycle; in both cases there is one labelled circuit up to rotation
(the two loops `(a,b)` and `(b,a)` are rotations of each other).

Let `L >= 3` and `D != D'` be labelled circuits. By Lemma Move (pi-form,
Section 1.3) applied to a shortest cycle excursion, `D` reaches by allowed
swaps a circuit `D1` with `pi_{D1}(e*) = pi_{D'}(e*)` for
`e* = last(E)` (clean) or `e* = pin` (unclean). Put `f* = pi_{D'}(e*)`;
`e* != f*` because `pi_{D'}` is a single `L`-cycle with `L >= 3`. Also
`h(e*) = t(f*)` (both are the vertex of the pairing), say `= v`, and
`pi_{D1}(e*) = pi_{D'}(e*) = f*`, i.e. `D1, D' in S_{e*,f*}`.

Contract `e* f*` to `G'` as in Section 2; `G'` has `L-1` edges and, by
Lemma 2.1 applied to `D'`, is balanced and weakly connected. By the
induction hypothesis its swap graph is connected, so there is a swap path
in `G'` from `pi(D1)` to `pi(D')`. Lift each step by Lemma 3.1 and
concatenate: this gives a swap path in `G` from `D1` to `D'`. Prepending
the Lemma Move sequence `D -> D1` gives a swap path from `D` to `D'`.
Hence the swap graph of `G` is connected. ∎

## 5. Consequences for `x10-euler-506.md`, and edits needed there

**Theorem U becomes unconditional** (primitive form, exactly as stated
there): its proof uses (H_conn) only through the existence of a swap path
from `C` to a labelled lift of an alternative circuit, followed by the
path lemma proved there. Theorem C supplies the path for every pair of
labelled circuits in every directed Eulerian multigraph, loops and
parallel edges included. The primitivity hypothesis, and the type-level
reading (parallel copies share a type, circuits compared as cyclic type
sequences), are unchanged.

**Theorem E becomes unconditional modulo exactly its recorded imports**:
(I-P), (I-YARD), (I-FE15), (I-K14), (I-SPEC), and the recorded `REFL`
reading, at unchanged scope and parameters: (P-complete) on `E_15` for
every `B >= |S|`, (P-sound) on the slice `B = L`,
`T_eu(u,L) = T_inv(u+1,L)`, `C_eu = 5 * 10^18`, worst-case `O(nL)`
word-RAM (Theorem V there is untouched). The coverage statement
(`E_15 cap T_16` nonempty modulo `REFL`, strict in `T_16`) likewise
becomes unconditional modulo `REFL`; Theorem W is unchanged (it never
used Theorem U). Nothing else in that note changes: `T_16 \ E_15`
remains open, (P-sound) for `B > L` remains open, no milestone is
completed.

**Edits needed in [x10-euler-506.md](x10-euler-506.md) (not made here,
per packet instructions).** Once this note is audited, the integrator
should:

1. Status block at the top: replace "Theorem U (primitive form) and
   Theorem E are proved here conditional on the named hypothesis
   `(H_conn)`" by an unconditional statement modulo the recorded imports
   and `REFL` reading, citing this note (Theorem C); likewise the
   sentence "conditionally on `(H_conn)`" in the introduction of the
   enlargement.
2. Section 0, Theorem E heading: delete "conditional on `(H_conn)`
   (Section 2)"; Section 0 coverage paragraph: delete "conditional on
   `(H_conn)`".
3. Section 2: Theorem U statement "conditional on `(H_conn)` below" ->
   unconditional; the `(H_conn)` hypothesis paragraph -> replaced by a
   reference to Theorem C here (recording that connectivity is proved,
   and that termination of the specific Lemma Move iteration is neither
   proved nor needed); the proof of Theorem U: replace the appeal to
   `(H_conn)` by the appeal to connectivity.
4. Section 7: "By Theorem E (conditional on `(H_conn)`)" -> unconditional
   modulo `REFL`.
5. Section 9, first bullet: replace the conditional status of Theorem U
   by the proved connectivity statement.
6. Ledger (Result / Epistemic class / Assumptions): remove `(H_conn)`
   from the conditional clauses and assumptions; record
   [x10-euler-conn2-506.md](x10-euler-conn2-506.md) as the source.

No other statement of that note is affected.

## 6. Finite verifier

`python3 docs/research/verify_506_x10_euler_conn2.py` (standard library
only; integers only; deterministic). It checks:

- [A] the `AABABB` instance of [x10-euler-506.md](x10-euler-506.md)
  Section 2: both circuits, the Lemma Move pair-swap subcase
  (`g = wprev`) with pi-agreement, and connectivity;
- [M] Lemma Move in pi-form (Section 1.3) on all ordered circuit pairs of
  census graphs with at most 120 circuits (62,330 pairs): for every
  shortest cycle excursion, the imported construction reaches a circuit
  agreeing with the target at `last(E)` resp. `pin`, with strictly larger
  agreement from `first(E)`;
- [B] connectivity of the labelled swap graph on the census of
  [x10-euler-conn-506.md](x10-euler-conn-506.md) Section 7 (1,422 graphs,
  4,877 circuits: 1 vertex mult `<=4` edges `<=6`; 2 vertices `<=3`,
  `<=8`; 3 vertices `<=2`, `<=7`; 4 vertices `<=1`, `<=8`) and on targeted
  families (bouquet of five loops, two-vertex loops, the degenerate
  five-edge example of Section 7, `K_3` doubled, `K_3` with two loops at
  each vertex, theta, doubled figure-eight, bridge between blobs);
- [C] the Lift Lemma constructively: for every occurring pair `e -> f`
  (14,635 pairs), the contraction bijection of Lemma 2.1 (both
  directions, against independent transition-system enumeration of `G'`),
  and for every move of `G'` (1,186,172 move instances) the exact lift of
  Section 3 is built and asserted to land on `lift(N')`. Case counters
  record which proof cases occur: excursion swaps away from `v`
  (386,916), at `v` not involving the merged arc (50,448), merged-arc
  rotations (94,896), pair swaps not at `v` (249,720), pair swaps at
  `(v,y)` with `E` outside the short side (246,288), inside `S0`
  (78,952), inside `S1` (78,952). The verifier also asserts the
  impossibility used in Section 3.4 (`E in S1` with `u = v` never occurs,
  as proved there).

These are finite checks (evidence for the case analysis and for imported
Lemma Move on the tested instances); the proof is Sections 1–4.
Recorded output 2026-12-13 (full run):

```
[ok] [A] AABABB: Lemma Move pair subcase, pi agreement, connected
[ok] [M] Lemma Move pi-form on 62330 ordered pairs (clean=122840, unclean-bubble=5558, unclean-pair=6600)
[ok] [B] swap graph connected on census (1422 graphs, 4877 circuits), and on targeted families
[ok] [C] contraction lift constructive on census+targeted: pairs=14635, moves=1186172, exc-other=386916, exc-v-nonmerged=50448, exc-v-merged=94896, pair-other=249720, pair-v-outside=246288, pair-v-S0=78952, pair-v-S1=78952
OK: all x10-euler-conn2 checks passed (14856608 checks)
```

The pre-existing verifiers `verify_506_x10_euler.py` (17,013 checks),
`verify_506_x10_euler_conn.py` (7,683), `verify_506_x10_euler_conn_audit.py`
(39,736) and `verify_506_x10_euler_audit.py` (16,758) still pass.

## 7. Limitations and failed approaches

- **The literal Lemma Move iteration is not proved to terminate.** Theorem
  C gives a path, not termination of the greedy shortest-excursion
  iteration. Theorem U needs only the path; the "Equivalently" in
  `(H_conn)` as printed in [x10-euler-506.md](x10-euler-506.md) remains an
  unproved assertion about that iteration (see x10-euler-conn-506.md
  Lemma 1.1 and its audit). If a future packet wants the iteration itself,
  it is open.
- **The naïve one-step lift is false.** In the graph with edges
  `(0,1),(0,1),(1,0),(1,0),(1,1),(1,1)`, contracting `e = (0,1)` (first
  copy) with `f` a loop at `1`, a pair swap of `G'` at `(1,0)` with `E`
  inside the short side has no lift by the same cuts in `G`, because `f`
  is a `1`-tail inside the segment; Section 3.4 repairs exactly this by
  Step A (pair swap through `f`) + Step B (bubble at `v`). Finite
  exploration also produced instances needing three moves in the worst
  case over two-vertex graphs; the proof's Step B bubble takes finitely
  many excursion swaps (unbounded as `r_v` grows, but finite), so no
  uniform bound is claimed.
- **Excursion swaps alone do not connect.** E.g. the doubled digon
  `(0,1),(0,1),(1,0),(1,0)` has two labelled circuits, no excursion swap
  between them (each is isolated under excursion swaps alone); pair swaps
  are essential. (Finite observation, consistent with
  [x10-euler-conn-506.md](x10-euler-conn-506.md).)
- **No external connectivity theorem is used.** BEST is used in
  [x10-euler-506.md](x10-euler-506.md) only for the count interpretation,
  and no published Kotzig/transposition-connectivity statement for the
  directed case is cited here: the induction above is self-contained
  modulo the imported Lemma Move.
- **Scope unchanged.** Theorem U is proved only in its primitive form
  (the form the branch uses, with an explicit primitivity check);
  Theorem E inherits exactly its recorded imports and the `REFL`
  reading; `T_16 \ E_15` and full (P-sound) for `B > L` remain open.
- Exactly `eps = 1/20`. No Lean, no manuscript change, no milestone
  completion, no general lower bound.

## Ledger

- **Question.** Prove or refute `(H_conn)` in the remaining
  multi-excursion case (#506 milestone 2, exactly `eps = 1/20`), exactly
  as [x10-euler-506.md](x10-euler-506.md) uses it (a path in the labelled
  swap graph suffices): induction on branching vertices / contracting an
  excursion or imposed pairing with a checked lift, or a BEST/Kotzig
  argument with the missing moves identified; if proved, state which of
  Theorems U/E become unconditional without changing their status lines.
- **Result.** **Proved in the form used.** Theorem C: the labelled swap
  graph of every directed Eulerian multigraph (loops, parallel edges) is
  connected, by induction on `|E|`: impose one target pairing via the
  imported Lemma Move, contract it, apply the induction hypothesis, and
  lift each contracted move (Lift Lemma, Section 3, including the
  short-side pair-swap case by Step A + Step B). Hence Theorem U
  (primitive) is unconditional, and Theorem E is unconditional modulo
  exactly its recorded imports (I-P), (I-YARD), (I-FE15), (I-K14),
  (I-SPEC) and the `REFL` reading, at unchanged scope. The specific
  Lemma Move iteration's termination is not proved and not needed.
  Status lines of [x10-euler-506.md](x10-euler-506.md) are not changed;
  the needed edits are listed in Section 5.
- **Epistemic class.** Analytical research note; Theorem C proved here
  from the imported Lemma Move (proved in x10-euler-506.md, audited) and
  Lemmas A/B and the Lift Lemma proved here. Not independently audited,
  not Lean-checked. Finite census/lift checks are exact computation,
  evidence only (Section 6).
- **Assumptions.** The #506 scope lock (exactly `1/20`); definitions of
  [x10-euler-506.md](x10-euler-506.md) Section 2; Lemma Move (pi-form) as
  imported in Section 1.3; for Theorem E, the imports and `REFL` reading
  recorded in [x10-euler-506.md](x10-euler-506.md) Section 1.1.
- **Evidence.** Proof in Sections 1–4; verifier
  `verify_506_x10_euler_conn2.py` (14,856,608 checks: [A] AABABB, [M]
  Lemma Move pi-form on 62,330 ordered pairs, [B] connectivity on 1,422
  census graphs + targeted families, [C] constructive lift on 14,635
  contraction pairs / 1,186,172 moves with case counters); pre-existing
  verifiers rerun green.
- **Failed approaches.** One-step lift of contracted moves (false in the
  short-side configuration; repaired by Steps A–B); excursion swaps alone
  (disconnected already on the doubled digon); termination-of-iteration
  potentials based on `M` alone (the pair-swap subcase of Lemma Move does
  not decrease `M`); invoking a published Kotzig connectivity theorem
  (not needed, and no exact directed statement was verified against the
  allowed move set).
- **Recommended next packet.** Independent audit of this note (in
  particular Lemma 3.1 case analysis and the pi-form reading of Lemma
  Move); if it passes, apply the Section 5 edits to
  [x10-euler-506.md](x10-euler-506.md). Separately, the type-level
  refinement noted in [x10-euler-conn-506.md](x10-euler-conn-506.md)
  Section 8 and the Lemma Move iteration termination remain open, neither
  is needed for Theorems U/E.
- **Branch and commit.** `research/506-s50-eulerconn2-20261213`, based on
  `origin/optimal-noisy` at `59dd9363`. Files:
  `docs/research/x10-euler-conn2-506.md`,
  `docs/research/verify_506_x10_euler_conn2.py`.
