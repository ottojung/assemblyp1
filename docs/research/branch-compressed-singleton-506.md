# Linear-time recognition of primitive singleton spectra by branch compression

Issue #506, 2026-12-08 UTC. Analytical theorem and bounded reference
checks, not kernel-checked. This strengthens the count-one and
heavy-cycle lemmas. It replaces the determinant/factorial membership
test in the research algorithms by a linear graph reduction. No
manuscript or formal claim is promoted by this note alone.

## Statement

Let c be a nonzero integer L-read spectrum, L>=2, of total G>=L.
Suppose its positive de Bruijn edge-type graph is balanced and
strongly connected. These conditions ensure a circular Eulerian
spelling of length G. Then it has precisely one circular spelling
up to rotation, and that spelling is primitive, if and only if:

* In the absence of an out-branching vertex, all counts are one.
* Otherwise, every out-branching vertex has exactly two outgoing
  edge types, at least one of count one. Compress deterministic
  successor paths from these outgoing edges to the next out-branching
  vertex. Keep distinct arcs distinct even when their endpoints
  coincide. The resulting strongly connected directed multigraph H
  is a directed cactus: every arc belongs to exactly one simple
  directed cycle, and the bipartite vertex/cycle incidence graph
  is a tree. Self-loops are simple cycles of length one; oppositely
  directed parallel arcs may constitute a length-two cycle.
  Every nonloop arc of H has count one (the arc count is the
  original multiplicity of its initial branching edge).

Equivalently, in the branching case check each compressed vertex has
two incoming and two outgoing arcs and all nonloops have count one.
Then repeatedly remove a self-loop at a vertex with more than one
vertex left, and suppress that vertex by replacing its other incoming
and outgoing arcs by one directed arc. Accept iff the process reaches
one vertex with two loops. At each suppression the new arc has count
one. If there is no loop before the final vertex, reject.

This recognition algorithm uses O(|V|+|E|) graph operations after the
de Bruijn vertices are identified. It is uniform in L and G. On an
explicit list of distinct length-L words and their counts (bounded by
G), deterministic alphabet tries identify vertices in O(|E| L)
word operations. Counts require O(log(G+2)) bits. The whole validation
therefore costs O(|E| L+G) in the explicit-input word-RAM model,
including an optional Eulerian output spelling. No exact determinant,
factorial arithmetic, or enumeration of rotation classes is required.

## 1. Compressing forced successors is an orbit bijection

An out-branching vertex means a vertex with at least two positive
outgoing edge types, ignoring copies. Let R be their set. If R is empty,
strong connectivity and outdegree one give a simple directed support
cycle, with all multiplicities equal by balance. Its spelling is a
repetition of that cycle, and is primitive iff counts are one.

Assume R is nonempty. Every nonbranching vertex has a unique successor
type; following such successors reaches R, since a closed directed
cycle avoiding R would otherwise have no escape. For each outgoing
edge type at a vertex v in R, follow its head and then forced successors
until first reaching w in R. This gives a distinct compressed arc v->w
with count equal to that of the first edge. Arc paths may share suffixes;
we do NOT assume they are internally disjoint, and we do not identify
distinct arcs with the same endpoints.

Compress an Eulerian circular edge-type spelling by recording only
its departures from R. Conversely expand each compressed arc by its
fixed path. Every original edge occurs with the correct multiplicity:
this holds on initial branching edges by definition and on each
nonbranching edge because its count in any expansion equals the sum
of compressed arc counts whose fixed path includes that edge. The
same equality follows from any one Eulerian spelling of the original
balanced graph. The compressed graph is balanced and strongly
connected because such a spelling traverses every arc.

Cutting a circular spelling at a branching departure gives a
linearization of its compressed cyclic arc word. Two expansions are
rotations exactly when the compressed arc words are rotations; a
rotation carrying one edge sequence to another carries branching
departures to branching departures. Thus this is a bijection on
rotation classes. It also preserves the repetition exponent: a
repeated compressed word expands to a repeated word, and a repetition
of an original word repeats the branching-departure sequence. Circular
de Bruijn edge-type words and circular genome words have the same
rotation equivalence and repetition exponent, by their consecutive
window interpretation.

## 2. Necessity from the existing weighted BEST identity

At each out-branching vertex, permute successive first-return
excursions of an Eulerian spelling. Three distinct outgoing types
allow two different cyclic orders of their grouped blocks. Two
types both occurring at least twice allow different numbers of
cyclic runs of one type (group or interleave). Either gives two
nonrotational spellings. Thus singleton spelling forces outdegree
two and counts a,1 at every branching vertex. In particular the
compressed counts have gcd one (indeed one count is one).

The gcd-one BEST orbit formula on the compressed graph (the multigraph spelling form of the existing SpectrumBEST.weightedCount_best and GenomeSpectrumFibre.gcd_one_weightedCount identities) is
\[
 N_H(c)=\tau_r(c)\prod_v
        \frac{(d_v-1)!}{\prod_{a:\mathrm{tail}(a)=v}c_a!},
\]
with directed in-tree sum \(\tau_r\), each tree weighted by the
product of its arc multiplicities. It applies also to parallel arc
types and self-loops with the conventions in the existing exact
fibre-count result: loops never appear in an in-tree. Here every
factor is one because the outgoing counts are a,1. Consequently
singleton spelling is equivalent to \(\tau_r=1\) at every root r.
Every type tree contributes a positive integer, hence there is
exactly one type tree at each root, and its chosen arcs all have
weight one.

Any simple directed path from u to r (u != r) extends to a rooted
type tree: retain the chosen outgoing arcs along the path and
at every outside vertex choose an arc decreasing shortest distance
to the path. Thus there is exactly one simple directed path from
u to r, with parallel arc identities distinguished. For each nonloop
arc u->v, its simple return path v->u exists and is unique, so the
arc belongs to exactly one simple directed cycle. A loop itself
has exactly one simple cycle. Distinct cycles are arc-disjoint;
if two shared distinct vertices x,y, the directed x-to-y path along each cycle would be a different simple directed path.

The vertex/cycle incidence graph is connected. If it had a simple
cycle, list its alternating distinct cycle nodes and vertex nodes.
In each listed directed cycle follow the proper directed path
from the preceding shared vertex to the next shared vertex.
Concatenation is a nonempty closed directed walk with no repeated arcs, because the listed cycles are arc-disjoint. Every closed walk decomposes into simple directed cycles, but no such cycle can be present: the listed paths contain only a proper subset
of the arcs of each listed cycle, and arcs of distinct cycles
are disjoint. Contradiction. Thus the incidence graph is a tree.

Every nonloop arc u->v can be included in an in-tree rooted at v
by the path-extension argument for the one-arc path. Its count
must be one. This proves necessity.

## 3. Sufficiency

For a directed cactus as above, any u!=r has exactly one simple
directed path to r: the vertex/cycle incidence tree specifies the
unique chain of cycles between them, and inside each directed
cycle the route between entry and exit is unique. A path cannot
make an excursion into a cycle off this chain and then return,
because it would repeat the attachment vertex. Equivalently,
orient each vertex's choice of successor towards r along the
chain; this constructs the unique in-tree. All selected arcs are
nonloops and have count one, so \(\tau_r=1\).
The outgoing-count factor is one, and gcd-one holds because
at each compressed vertex at least one arc has count one.
The BEST formula gives N_H=1. All spellings are primitive since
one arc type has count one. The expansion bijection gives
the claimed primitive singleton fibre.

## 4. Linear-time cactus reduction

In a directed cactus every arc belongs to one cycle and each
cycle contributes one incoming and one outgoing arc at each
of its vertices. As H has outdegree two at every vertex,
indegree is two as well, and every vertex belongs to exactly
two cycles. If H has b vertices and C cycles, the incidence
tree has b+C nodes and 2b edges, so C=b+1. In particular
at least one cycle is a loop: otherwise the number of arcs
2b would be at least 2C>2b.

If b>1, a vertex with a loop has exactly one loop, and the
other incoming and outgoing arcs lie on its other cycle.
Delete the loop and suppress the vertex, replacing those two
arcs by one arc. It stays a directed cactus, with the other
cycle possibly becoming a loop. Its nonloop weights remain
one because both merged arcs had distinct endpoints before
suppression and hence count one. The operation preserves
strong connectivity and two-in/two-out degrees at the
remaining vertices.

Conversely, reversing this operation subdivides a directed arc
into two consecutive arcs (possibly subdividing a loop into a
two-vertex cycle) and attaches a loop at the new vertex.
It preserves the arc-cycle partition and the incidence-tree
property. The terminal graph of one vertex and two loops
is a directed cactus. Induction proves equivalence of
the reduction test. Original arc counts are checked before
reduction; merged arcs have weight one. There is no ambiguity
in the choice of removable loop: every such choice works for
a cactus, and acceptance on any sequence implies cactus by
reversing it.

Store adjacency lists of arc IDs with predecessor/successor
links, and a queue of vertices incident with loops. Each
suppression removes one vertex and three arcs and inserts one
arc; updates a constant number of endpoints. Each new loop
enqueues its vertex, stale queue entries can be skipped.
The total number of queue operations is O(b). Forced terminal
branch labels at nonbranching vertices can be computed by
memoizing successor walks (each vertex is visited at most
once), so the compression also takes linear graph time.
An Eulerian spelling if desired is produced by Hierholzer
on counts in O(G+|E|) operations without copying word labels
at every traversal; write one base per output edge.

The algorithm can validate candidate spectra without a known
G: sum their supplied counts and check the length bound used
by the reconstruction procedure, then use the above graph test.

## 5. Consequence: the heavy cycles are precisely repeated self-loop arcs

In the necessity direction, every compressed nonloop arc has
count one. A compressed self-loop of count >=2 expands to
a directed simple cycle of heavy edge types (the forced path
has no repeated internal vertices before first return to its
branching vertex). Conversely, every heavy cycle in the
original graph must contain a branching vertex, since a
closed nonbranching component would equal the whole support,
contrary to primitivity. At most one of its vertices branches:
otherwise the heavy path from one branching vertex to the
next would compress to a nonloop arc of count >=2.
Consequently it compresses to a repeated self-loop arc.
This is a second proof of the unique entrance/exit structure
in heavy-cycle-runs-506.md, which also proves the packing bound
of at most G/L cycles and the lap-edit bijection.

Importantly, the original support graph need not itself be a
cactus: two deterministic successor paths can merge before
reaching a branching vertex, so simple cycles may share an
entire forced suffix. It is the branch-compressed graph that
has the exact cactus characterization. For example, a branch
with two return paths sharing a forced suffix compresses to
two loops at one vertex.

## Status

The graph-theoretic argument uses the repository's existing
gcd-one BEST identity and excursion lemma. The reference test
checks the new criterion against enumerated binary and DNA
spelling fibres, including nonprimitive competitors, and tests
positive lap edits separately. These are bounded checks, not
a substitute for the proof. No claim that this structural
characterization itself solves noisy minimax or that it is
novel relative to every existing Eulerian uniqueness theorem.

The exact bounded census passed 114,595 fibres (106,324 primitive singletons and 8,271 rejected spectra), including binary lengths through 16 and DNA lengths through 7. It checked 7,716 heavy runs and 30,864 lap edits, of which 994 were independently checked using the determinant formula.


## Independent audit clarifications (round 7)

The necessity proof uses the uniqueness of the simple cycle
containing each arc. If two distinct cycles share two vertices,
their directed paths between those vertices differ in at least
one direction; in fact shared arcs are already excluded by the
unique-cycle property. In the incidence-cycle contradiction,
the constructed closed trail uses a proper directed subpath of
each listed simple cycle. Any simple cycle in its decomposition
must equal the unique cycle containing any one of its arcs;
that is impossible since not all arcs of that cycle occur in the
trail. The terminal reduction retains the invariant that each
remaining vertex has an outgoing arc of count one, since the
merged arc replaces a count-one nonloop by a count-one arc.
For formalization the BEST adapter for arc copies in a general
compressed multigraph is needed, not just the specialized spectrum
theorem. The graph-theoretic cactus/unique-cycle partition core
is established prior art (Cooper and Okur, arXiv:2504.08083;
Obscura Acosta and Tomescu, arXiv:2208.08522).
The independent reviewer found no fatal flaw and reran the
114,595-fibre census. We do not adopt their suggested claim
that forced paths are edge-disjoint: shared suffixes are
explicitly permitted by the actual compression definition.
