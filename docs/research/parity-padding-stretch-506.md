# Parity-cactus extension: composite read lengths, arbitrary padding, and long reads

Issue #506 / #505, 2026-12-07. Analytical construction and bounds,
not a uniform noisy minimax formula or a computational hardness result.
The existing #505 parity-cactus pair was proved for odd prime read length.
Here we extend it using a published symmetric-chain theorem, add arbitrary
common length padding while preserving singleton fibres, and construct
stretched-read pairs with the same high-degree hidden information.

## 1. Perfect matching for every odd d

Let d>=3 be odd and put k=d-1. Binary words use letters A,C,
identified with bits 0,1. On binary k-window vertices define the two
permutation graphs that append the unique bit making the length-d edge
even or odd parity and shift one position. Each cycle corresponds exactly
to a rotation class (necklace) of binary length-d words of that parity:
consecutive d-windows along the cycle are rotations, and the cycle length
is the minimal period of the d-word. This holds whether d is prime or not.

Make the bipartite multigraph between even and odd cycles with one edge
per shared k-window vertex. Its underlying simple graph is exactly the
even/odd adjacency graph of the binary necklace poset: two d-necklaces
are adjacent iff representatives differ in one coordinate. Rotating that
coordinate to the final position yields a common k-prefix; conversely
the two extensions of a common k-prefix differ in their final coordinate.

Use the published symmetric chain decomposition of the necklace poset
for arbitrary d:
Vivek Dhand, *Symmetric chain decomposition of necklace posets*,
Electronic Journal of Combinatorics 19(1), P26 (2012),
https://arxiv.org/abs/1104.4147 ;
building on the prime-length result of Griggs, Killian and Savage,
and K. Jordan’s all-length result (2010). See Dhand, §1, for the
history of the independent generalizations.
Every saturated symmetric chain spans ranks r,...,d-r, hence has
d-2r+1 even cardinality since d is odd. Pair successive members of
each chain. This gives a perfect matching in the even/odd necklace
adjacency graph. Choose one shared k-prefix per matched pair.
These anchors are distinct because each vertex belongs to just
one cycle on each side. Exactly one anchor lies on each even and
each odd cycle. This invokes an established combinatorial theorem;
the SCD itself is not a new result.

Let M_d be the number of even necklaces (equal to odd by complement).
Because the smallest possible nontrivial period of an odd d is >=3,
\[
 M_d\le 1+(2^{d-1}-1)/3.
\]
More precisely by the binary necklace count,
\[
 M_d=\frac1{2d}\sum_{r\mid d}\varphi(r)\,2^{d/r}
 =\Theta(2^d/d).
\]
For the asymptotic upper bound, r>=3 for each nontrivial divisor,
and \(\sum_{r\mid d}\varphi(r)=d\), so the nonleading sum
is at most \(d2^{d/3}\). The lower is the r=1 term.

## 2. Realizable singleton pair and freely pad its length

Use the marker alphabet G,T. Choose a binary mask a of length k and
map binary vertices v to marker vertices m(v) by coordinatewise XOR
with a followed by A->G,C->T. There is a choice of mask such that
neither all-G nor all-T marker vertex is an image of an anchor.
Indeed the anchors number M_d<=2^{k-1}; at d=3, the two singleton
cycles force both constant binary anchors, leaving the complementary
pair AC,CA unused. At d>=5, \(2M_d<2^k\), so some complementary
pair of binary vertices is entirely unselected. Take a to be one of
that pair; its image is all-G and its complement maps to all-T.

As in #505 take a directed binary de Bruijn Hamilton cycle on all
marker k-vertices. For each anchor v add the 2k-edge detour from m(v)
to v and back, obtained by appending v then m(v). A mixed-alphabet
vertex on this detour uniquely determines its anchor and its position:
its alphabet pattern specifies orientation and split; its binary part
and marker part decoded by the appropriate known mask coordinates
reconstruct all of v. Therefore detours are mutually disjoint except
at their own designated pure vertices. Each parity cycle attaches
at exactly one anchor; each detour attaches at exactly one distinct
marker vertex. The graph of cycles is a tree and every junction lies
on exactly two cycles. Consequently each of the two edge-count spectra
has a unique Eulerian spelling up to rotation: recursively insert each
leaf cycle at its unique junction, where the parent cycle visits once.
All edges initially have count one, so both spellings are primitive.

The common marker Hamilton cycle does not use the loop \(T^d\) at
\(T^k\), because it has length >1, and that vertex is not a detour
attachment by the chosen mask. Add \(r\ge0\) copies of this loop to
both spectra. The resulting graphs are still uniquely spellable: the
loop repetitions must be consecutive in the circular traversal between
the single arrival from and departure to the rest of the marker cycle.
This is a new leaf at a previously unshared junction; no existing
attachment order is altered. Other edges still have count one, so
primitivity persists for every r. The resulting distinct spectra have
equal total length
\[
 G=G_d+r,\qquad G_d=2^d+2(d-1)M_d=\Theta(2^d).
\]
Their signed count difference is +1 on all even binary d-words,
-1 on all odd binary d-words, zero elsewhere. In particular all
proper-coordinate marginals agree at every padded length.

This is arbitrary **common** padding by a leaf loop, not repetition
of an entire scaffold cycle (which can introduce multiple spellings),
and not multiplying the whole genome (which destroys primitivity).

## 3. Noisy bounds, including maximal substitution

For any informative symmetric substitution rate \(0<\varepsilon<1\),
\(\varepsilon\ne3/4\), let \(K_x\) be the channel row for base x,
\(u=(K_A+K_C)/2,\ v=(K_A-K_C)/2\),
\(\lambda=1-4\varepsilon/3,\ a_0=1-2\varepsilon/3\),
\(\theta=|\lambda|/a_0<1,\ \kappa=\lambda^2/a_0\).
Then the noisy law difference is
\[
 q_+-q_-=(2^d/G)v^{\otimes d}.
\]
The odd parity part alone implies
\(q_-\ge(2^{d-1}/G)(1-\theta^d)u^{\otimes d}\).
Since \(\sum_y v(y)^2/u(y)=\kappa\),
\[
 D(q_+\Vert q_-)\le
 \frac{2^{d+1}}{G(1-\theta^d)}\kappa^d.
\]
The same bound holds in reverse. Thus the unrestricted minimax
sample complexity for B>=G_d (choose r=B-G_d) obeys
\[
 N^*(B,d,\varepsilon,\delta)
 \ge c\,\frac{B(1-\theta^d)}{2^d}\kappa^{-d}\log(1/\delta)
\]
with an absolute c and δ<=1/8.

If r>0, the common T-loop gives a second useful denominator
\(q_-\ge(r/G)K_T^{\otimes d}\).
On the support of the difference, every output coordinate is A or C,
so \(K_T(y)=\varepsilon/3>0\), even when ε=1.
With \(\kappa_T=3\lambda^2/(2\varepsilon)\), this yields
\[
 D(q_+\Vert q_-)\le\frac{4^d}{Gr}\kappa_T^d,\qquad
 N^*(B,d,\varepsilon,\delta)
 \ge c B(B-G_d)(4\kappa_T)^{-d}\log(1/\delta)
\]
for every fixed \(0<\varepsilon\le1\), ε≠3/4, B>G_d.
Outside the difference support terms in chi-square are zero
(including 0/0 interpreted as zero). No absolute continuity
failure arises because the loop dominates all nonzero
differences. This extra bound captures quadratic dilution
when the common loop is very long. It is not always stronger
than the first bound or the adjacent-length lower bound.

## 4. Stretch the read length without revealing more distinguishing bits

For integer spacing s>=3, transform each original base x into a
block of length s consisting of x at coordinate 0, G at positions
1,...,s-2, and T at position s-1. Use transformed genomes of length
\(H=sG\) and read length
\[
 L=s(d-1)+1.
\]
Every clean length-(L-1) read contains at least a full spacing
period. Its phase modulo s is uniquely recognizable even when
the variable bases may themselves be G or T: two distinct phases
of the fixed-marker constraints disagree in a fixed/fixed position.
Indeed the unique fixed T position of either phase is compared
with a fixed G of the other, unless it coincides with the other's
variable position; in that exceptional shift the reverse comparison
is T versus G (s>=3). Thus the two periodic constraints cannot both
hold on s consecutive positions.

At phase 0 a length-(L-1) read records exactly d-1 original bases
with their intervening markers; a length-L edge at phase 0 records
d original bases. For each phase r=1,...,s-1 the vertex records the
same next d-1 original bases, and its outgoing edge to phase r+1
(or phase 0 at the next block) is determined by them. Consequently
the new support graph is obtained from the old graph by replacing
each vertex with a path of s vertices (phases 1,...,s-1,0),
with all old incoming edges entering phase 1 and all old outgoing
edges departing phase 0. Internal path edges have the original
vertex multiplicity by balance. Contracting these paths gives a
bijection between circular spelling classes of the two spectra.
This proves the stretched spectra are singleton; a phase-0 count-one
edge proves primitivity. Any competitor of the same length using the
same expanded spectrum follows the phase path, so the argument
does not assume competitors are generated by the block encoding.

For a uniform start, phase is uniform. Phase 0 read law is the
original d-read law with fixed markers inserted at all other positions;
every other phase depends only on a proper (d-1)-coordinate marginal,
identical between the two genomes. Reveal phase to the observer
(an easier statistical experiment), apply the iid substitution channel
and then forget phase. KL divergence of the unlabelled noisy laws
is at most 1/s times the old KL, since independent identical marker
noise cancels from conditional KL at phase 0 and all other phases
give zero KL. Thus at evaluation bound B>=sG, with actual length
H=sG and L=s(d-1)+1,
\[
 N^*(B,L,\varepsilon,\delta)
 \ge c s\frac{G(1-\theta^d)}{2^d}\kappa^{-d}\log(1/\delta)
\]
for 0<ε<1 informative, and also
\[
 N^*(B,L,\varepsilon,\delta)
 \ge c sG(G-G_d)(4\kappa_T)^{-d}\log(1/\delta)
\]
for every informative 0<ε<=1 and G>G_d.
The full clean expanded read laws agree on every coordinate marginal
of order <d: at phase 0, fewer than d variable positions are inspected;
other phases already coincide. The true first differing order is d,
since the phase-0 signal appears at positions 0,s,...,(d-1)s,
and other phases have identical laws. Thus high-order information
requirements are not confined to short reads L~log G.

For a concrete asymptotic consequence, take ε=2/3 so λ=1/9,
a_0=5/9, κ=1/45. Choose odd d tending to infinity, r=0,
and integer s=floor(2^(d/2)), so B=H=sG_d=Theta(2^(3d/2))
and L=Theta(B^(1/3) log B). The lower bound is
Omega(s 45^d log(1/δ)), while B^4/L is Theta(s^3 16^d/d).
Their ratio grows at least as Omega(d (45/32)^d).
Thus the conjectural universal B^4/L noisy order fails at this
fixed rate even along a family of polynomially long reads,
not merely at logarithmic read lengths.

The stretching construction covers a structured family of L and B;
it is not a lower bound of this order for arbitrary parameters.
In particular it does not settle high-noise competitiveness or
give a sample complexity expression matching a general upper bound.

## 5. Verification targets

Construct matchings by ordinary augmenting paths for bounded odd d,
independent of the SCD theorem; verify the spectra, count-one and
cycle-tree structure, then explicitly check stretched graph vertex
paths and signed marginal differences. These checks are finite
evidence, not substitutes for the above proof or a formalization.



Run `python3 docs/research/verify_506_parity_stretch.py`.
All checks passed at d=3,5,7,9,11,15 including arbitrary common
padding; the d=15 construction has G=63,461. Stretched examples
include L=7,13,43,57 and G up to 7,203, with exact signed spectrum
differences and phase-path multiplicity checks. Small spectra were
also checked using the exact BEST determinant formula. An initial
recursive matching routine hit the Python recursion limit at d=15;
it was replaced with iterative alternating-path BFS and rerun.
