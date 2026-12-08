# Heavy cycles of primitive singleton spectra are single-run components

Issue #506, 2026-12-08 UTC. Analytical structural lemma, not yet
kernel-checked or independently audited. Strengthens the heavy-degree
lemma of unknown-length-minimax-506.md. The quantitative implication
below concerns the exact uniform-start circular model.

## Theorem

Let \(c\) be the length-L read count spectrum of a primitive circular
genome of length \(G\ge L\ge2\), and suppose its own-length complete
spectrum fibre consists of one rotation class. Consider its directed
de Bruijn support graph of positive edge types, and call a type heavy
if its multiplicity is at least two. Let \(C_1,\ldots,C_m\) be the
directed simple cycles in the heavy-edge subgraph, with lengths
\(p_1,\ldots,p_m\).

1. Each heavy cycle has exactly one incoming edge type from outside
   the cycle edges and exactly one outgoing edge type outside them,
   both of multiplicity one. The entrance and exit vertices may
   coincide. Here outside refers to the cycle edge set, not necessarily its vertices;
   a light internal chord can serve as both entrance and exit.
2. In any circular Euler spelling, all occurrences of the edges of
   a heavy cycle form one contiguous run of starts, of length at
   least \(2p_i\). The genome on the extended interval consisting
   of those starts and the following L-1 letters is p_i-periodic.
   Counts on the cycle are m_i or m_i+1, with the extra one
   precisely on the directed entrance-to-exit path.
3. There are at most \(\lfloor G/L\rfloor\) heavy cycles.
   More precisely, in their cyclic order of occurrence, if \(t_i\)
   is the run length and \(s_i\ge1\) the number of starts between
   runs i and i+1 (indices cyclic), then for distinct successive
   cycles
   \[
      t_i\ge2p_i,\qquad s_i\ge L-p_i-p_{i+1}.
   \]
4. Inserting any nonnegative number of complete laps into any of
   these cycles preserves the singleton-fibre and primitive
   properties. Deleting laps while preserving positive multiplicities
   also preserves uniqueness and primitivity, provided the resulting
   length is at least L. The proof does not require all resulting
   cycle edges to remain heavy.

These are structural statements about the promise class, not
about arbitrary Eulerian graphs.

## 1. Local degree restriction

The previous excursion lemma yields outdegree/indegree in *edge
types* at most two. Indeed split an Euler circuit at a vertex into
successive first-return excursions. If there are three distinct
outgoing types, place all excursions of each type in one cyclic
block, then exchange two blocks with the third fixed as anchor.
The cyclic sequences of outgoing labels are not rotations. If
two outgoing types both have multiplicity >=2, group each type
in one block or interleave two blocks of each type; the number
of cyclic runs of a given label changes. Either contradicts
singleton spelling. Reverse edges for the indegree assertion.

Therefore every branching vertex has two outgoing types, at
least one with count one; similarly for incoming. Heavy edges
form vertex-disjoint directed paths and simple cycles. The
previous count-one lemma implies gcd of all counts is one.

## 2. At most one out-branching vertex on a heavy cycle

Use the existing gcd-one weighted BEST formula
\[
 N(c)=\tau_v(c)\prod_u \frac{(d_u-1)!}
                          {\prod_{e:\operatorname{tail}(e)=u}c_e!},
\]
where \(N(c)=1\), \(d_u\) is total outgoing multiplicity and
\(\tau_v(c)\) is the weighted count of spanning directed
in-trees rooted at v (choose one outgoing edge copy at every
nonroot vertex, with every path reaching v).

A nonbranching vertex contributes the factor \(1/d_u\).
A branching vertex contributes exactly one: its outgoing
counts have form a,1, so the factorial ratio is a!/(a!1!).
Every heavy cycle must have at least one out-branching
vertex, since otherwise strong connectivity would force
the entire support to be that cycle. In that latter case
equal multiplicities >=2 contradict primitivity.

Choose a branching vertex v on a heavy cycle C as root.
For every other vertex of C choose its heavy successor
edge; these paths reach v. For every outside vertex choose
an edge decreasing its shortest directed distance to C.
Such edges exist by strong connectivity and give an in-tree.
Its contribution to τ is the product of the chosen edge
multiplicities. Every nonbranching vertex is nonroot and
must choose its unique outgoing type; those weights cancel
the 1/d_u factors exactly. What remains is the product of
the chosen multiplicities at nonroot branching vertices.
Each is at least one; any second branching vertex of C
chooses a heavy successor, giving a factor >=2. This
would imply N(c)>=2, contradiction.

Thus C has exactly one out-branching vertex, with one
non-cycle outgoing edge of count one. The same proof in
the reversed graph gives exactly one in-branching vertex,
with a non-cycle incoming edge of count one. If the
unique non-cycle outgoing edge were an internal chord
landing on a vertex of C, it would also consume the
unique non-cycle incoming edge; there would be no
connection to other support. Strong connectivity would
then imply all vertices lie on C, with the chord as the
only other type. In that exceptional situation the
chord still separates the heavy-cycle traversals into a
single run, by cutting the circular Euler spelling at
that sole chord. Thus statement 1 means "outside the
cycle **edge set**", not necessarily outside its vertices;
no assumption that internal chords are impossible is
needed. (This clarification overrides a literal reading
of "from outside" as vertex-disjoint.)

## 3. Contiguous runs and packing

For C, there is exactly one non-cycle departure and one
non-cycle arrival in a whole Euler circuit, each used once.
If these are distinct edges, every cycle edge occurrence
must belong to the single run between arrival and
departure. If they are the same chord, cutting at that
chord gives the same conclusion. The run follows the
deterministic heavy successor at each step, hence consists
of full laps followed by the unique partial path from
entrance to exit. Since every cycle type occurs at least
twice, the run length t is at least 2p. Each length-L
window along the run is a window of the same bi-infinite
p-periodic sequence, so their overlapping union has this
periodic description. This follows directly from the
de Bruijn shift: the next edge appends the next letter
of the periodic cycle.

Different heavy cycles have disjoint edge types and
vertex sets. Their runs are disjoint, and between any two
successive runs there is at least one non-cycle edge
(a run cannot directly transition into another cycle
without a shared vertex). For m>=2, choose integer
representatives of the cyclic start coordinates, unwrapping
one circle if needed. If run i begins at a, its periodic
letter interval is [a,a+t_i+L-2]. The next starts at
a+t_i+s_i. The common interval of the two periodic
extensions has length max(0,L-1-s_i). If this is at least
p_i+p_{i+1}, the elementary periodic agreement lemma
from the clean proof forces equality of their bi-infinite
periodic extensions (with the corresponding phase).
They would then have the same set of length-L cycle
windows, contrary to distinct heavy cycles. Therefore
s_i>=L-p_i-p_{i+1} (trivial if RHS<=0).
Summing over i gives
\[
 G=\sum_i(t_i+s_i)
 \ge2\sum_i p_i + mL-2\sum_i p_i=mL.
\]
For m=1 use G>=L by the model; m=0 is trivial.

## 4. Lap insertion/deletion bijection

For any positive resulting multiplicities on C after adding or
subtracting complete laps, the support graph and its unique
non-cycle entrance and exit remain unchanged, each of count
one. Every Euler spelling of the modified graph has the same
single-run property by the entrance/exit argument (not by an
assumption of uniqueness of the modified graph). Replacing the
run with the original number of laps, leaving its endpoints
and all other traversals untouched, is a well-defined bijection
on circular Euler edge-type sequences up to rotation. One can
canonicalize at the unique departure edge of C, which occurs
once in both graphs; there is no ambiguity from cyclic shifts.
Thus singleton spelling persists. For several cycles repeat
the argument, since the other cycles' counts and non-cycle
entrances/exits are unchanged (the heavy subgraph has disjoint
vertices). The same unchanged count-one edge ensures primitivity
after any modifications. A positive length-L closed de Bruijn
walk spells a circular genome; retain length>=L to stay in
our model.

## 5. Why this matters for the statistical problem

The clean close-count proof implies that any sufficiently
close length competitor differs by a nonnegative circulation
supported on heavy edges of the truth, hence by laps around
the cycles above. This lemma identifies those competitors
as length edits of disjoint periodic runs, not arbitrary
rearrangements or arbitrary sparse distribution perturbations.
The number of independent repeated regions that can account
for such edits is at most G/L. In particular if G<2L there
is at most one heavy cycle. The common-lag noisy test then
applies to every close candidate increment whose changed
cycle has period <=L/2 (a fortiori length difference <=L/2).
For larger periods or far clean laws a separate noisy argument
is still needed. This is a structural improvement, not a
general noisy minimax theorem.

The lemma also makes the heavy-cycle increment census stronger:
it can check singleton membership of *every* positive lap edit,
not just clean Hellinger separation. See companion verifier.


## Sharper packing from independent audit

Apply Fine--Wilf to adjacent distinct heavy cycles with periods
p_i,p_next: agreement on p_i+p_next-gcd(p_i,p_next) consecutive
positions would make their periodic extensions identical. Thus
the number s_i of intervening starts satisfies
s_i>=L-p_i-p_next+gcd(p_i,p_next). With t_i>=2p_i,
for m>=2 this gives G>=m L+sum_i gcd(p_i,p_next)>=m(L+1).
For m=1, a heavy edge implies repeated length-(L-1) windows,
which cannot occur in a primitive full-length read (G=L).
Hence always m<=floor(G/(L+1)). GGGTTT at L=2 attains
the bound. The independent audit checked the improved inequalities
on its extended bounded census. These are analytical results.

## Round 15 verification update

HeavyCycleExit.genome_unique_exit proves existence and uniqueness of
a count-one non-cycle departure from every simple heavy cycle of an
actual primitive singleton DNA spectrum. This permits a shorter proof
of contiguity that does not require reversal: whenever a cycle window
is followed by a non-cycle window, the latter is the unique exit.
Cutting at its sole occurrence gives a terminal interval of cycle
starts. HeavyCycleRun.genome_single_run verifies this interval, its
exact length (the sum of the cycle edge multiplicities), its lower
bound of two laps, and the periodic letter formula on the entire
overlapping interval, including the last L-1 letters. The proof
uses the additive ZMod model and transports the actual spectrum
through mult_zWord, preserving all edge types. The incoming dual,
packing bound, and lap modification invariance are separate obligations.
