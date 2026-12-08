# Exact singular-noise exponent of the fixed-read-length information constant

Issue #506, 2026-12-08 UTC, round 7. Analytical proof candidate,
pending independent audit. This is a fixed-L result with the
B->infinity limit taken first, and epsilon->3/4 taken second.
It does not provide a uniform growing-L sample-complexity theorem.
It strengthens fixed-L-exact-minimax-506.md and the L=2 calculation
in fixed-L-information-examples-506.md.

## 1. Statement

Fix L>=2 and D=4^L. Use the ray family (c,k) from the exact minimax
note: c is a primitive singleton count spectrum, g=sum c>=L,
k is a nonzero nonnegative circulation on heavy directed cycles,
Delta=sum k, and w=g k-Delta c. At every positive-entry informative
noise rate these rays are all eligible. The ray set is independent
of the noise rate.

Let P_S be the orthogonal projector on arrays indexed by L-words
which is centered on the coordinates in S subset {1,...,L} and
constant on the other coordinates. Thus it is the tensor product
of I-J/4 on S and J/4 on the complement, where J is the all-ones
4-by-4 matrix. Put
\[
 w^{(j)}=\sum_{|S|=j}P_S w,\qquad
 r(w)=\min\{j:w^{(j)}\ne0\}.
\]
Since w is nonzero and has total sum zero, 1<=r(w)<=L. Define
\[
 r_L=\max_{\text{rays}}r(w),\qquad
 J_L=4^L\min_{\substack{\text{rays}\\r(w)=r_L}}
                  \|w^{(r_L)}\|_2^2.
 \tag{1}
\]
Then r_L and J_L are effectively computable using a finite search
of compressed support configurations, rational linear algebra,
and integer linear feasibility. No limiting precision search over
noise rates is required. In particular
\[
 I_{L,\varepsilon}\sim J_L\,|1-4\varepsilon/3|^{2r_L}
 \quad\text{as }\varepsilon\to3/4,\ \varepsilon\ne3/4.
 \tag{2}
\]
The minimum in (1) is achieved by at least one ray.

Moreover
\[
 r_2=r_3=2,\qquad
 2\le r_L\le L-1\quad(L\ge3).
 \tag{3}
\]
The lower bound is attained in the sense that there is always
a ray with first distinguishing degree exactly two. The upper
bound is new for ray directions, not a claim about arbitrary
same-length hard pairs such as the parity-cactus construction.

Combining (2) with the fixed-L exact minimax theorem gives the
ordered limits
\[
 \lim_{B\to\infty}N^*(B,L,\varepsilon,\delta)/B^4
 \ \sim_{\varepsilon\to3/4}\
 \frac{4[\Phi^{-1}(1-\delta/2)]^2}
      {J_L |1-4\varepsilon/3|^{2r_L}}
\]
for fixed L and fixed delta in (0,1). No interchange of these
limits is asserted. At epsilon=3/4 itself reconstruction is
impossible.

## 2. Orthogonal decomposition and discreteness

The symmetric substitution matrix on one letter is
\(K_1=J/4+\lambda(I-J/4)\), lambda=1-4epsilon/3.
Consequently on L words,
\[
 wK_1^{\otimes L}=\sum_{j=0}^L \lambda^j w^{(j)},\qquad
 \|wK_1^{\otimes L}\|_2^2=\sum_{j=0}^L\lambda^{2j}
                                        \|w^{(j)}\|_2^2.
\]
The projectors are mutually orthogonal and sum to identity.
They are rational matrices with denominator dividing 4^L.
In particular each nonzero projection of an integer array
has norm at least 4^-L. All squared norms in (1) are
nonnegative integer multiples of 16^-L; the positive minimum
exists by well-ordering, even before proving its finite
computability.

For a ray, u=(k/Delta)K_1^{tensor L} is a convex mixture of
the D channel rows. As lambda->0, these rows tend to the
uniform distribution, so u_y->1/D **uniformly over all rays**.
This yields the uniform two-sided comparison
\[
 I(c,k)=(D+o(1))\sum_j\lambda^{2j}\|w^{(j)}\|^2,
\]
where the multiplicative error is independent of the size of w
or the chosen k. Fix one ray attaining (1). It supplies the
limsup bound in (2), because its higher-degree terms are fixed.
For any ray with r(w)<r_L, the discrete nonzero projection
gives I>=c_L |lambda|^{2(r_L-1)}, which exceeds the fixed
reference ray value for sufficiently small |lambda|. Thus all
minimizers then have r(w)=r_L. For those rays the displayed
orthogonal comparison gives the liminf >=J_L, uniformly even
if higher-degree components grow with epsilon. This proves
(2) without assuming that the minimizer ray stays fixed.

## 3. Computing r_L by a finite support-rank criterion

For s=0,...,L let M_s be the linear map taking a count array
to all its coordinate marginals of orders <=s, including the
total at order zero. Equivalently use the orthogonal projection
Q_s=sum_{j=0}^s sum_{|S|=j}P_S; the two maps have the same
kernel. This follows from the tensor decomposition, since
marginalizing a coordinate kills all centered factors there
and preserves constant factors up to multiplication by 4.
Thus r(w)>s iff M_s(w)=0 iff Q_s(w)=0.

Enumerate each possible positive de Bruijn support graph E
of length-L edge types (there are finitely many). Discard
those that cannot be primitive singleton supports by the
compressed-cactus criterion. In the nonbranching case there
are no heavy cycles in a primitive singleton, hence no ray.
In the branching case the compressed graph has two outgoing
arc types per vertex, is a directed cactus, and every nonloop
arc has count one. Start with every compressed arc count one
and expand to an integer base circulation c0. Expanded paths
may share suffixes, so c0 need not have all original edge
counts one. Let g0=sum c0.

A compressed self-loop can have arbitrary positive multiplicity
without changing the support or uniqueness, except that the
two loops at a sole branching vertex cannot both have
multiplicity >1. If the compressed graph has >1 vertex,
it has at most one loop at each vertex, and all such loops
can be repeated simultaneously. Enumerate all nonempty admissible subsets
of these loops (or just maximal permissible sets, since
additional multiplicities a_i and t_i are allowed to be zero). Ignore sets with no loop.
Let C_i be the expanded circulation of each repeatable loop,
of length p_i=sum C_i. Its expanded path is a simple cycle.
All simultaneously repeatable loops have disjoint vertex sets:
if two paths shared a nonbranching vertex, their forced
suffixes would terminate at the same branching vertex.

The affine parametrization follows directly from the necessity
and sufficiency in Sections 1--3 of branch-compressed-singleton-506.md:
keep every compressed arc, assign multiplicity one to every
nonloop and every unselected loop, and assign multiplicity
1+a_i to a selected loop. The two-outgoing-count-one condition
is preserved, and the compressed support remains the same cactus.
In particular a_i=0 does NOT remove any arc, since c0 includes
every arc once. This is not ordinary edge-disjoint chain
compression: different forced paths may merge before reaching
the next branching vertex, and the expansion sums those
traversals with their multiplicities.

All valid spectra on this configuration have form
\[
 c=c_0+\sum_i a_i C_i,\quad a_i\in\mathbb Z_{\ge0},
 \qquad g=g_0+\sum_i p_i a_i\ge L.
\]
Conversely every such spectrum spells a primitive singleton,
by branch-compression sufficiency. The base c0 may have
g0<L; this is not a model genome, but a valid circulation of
the support graph. The characterization is a graph statement
without needing g0>=L, and adding sufficiently many loop laps
makes the actual length >=L. One may equivalently validate
a test circulation with that enlarged length to avoid applying
a genome-level checker to g0<L. For an allowed ray k=\sum_i
t_i C_i, t_i>=0 integer, t_i>0 requires a_i>=1 so the expanded
cycle is heavy. Every ray in the model is covered by one of
these configurations, from the heavy-cycle/self-loop
correspondence and its count-one nonloop criterion.

**Rank criterion.** There is a ray in the configuration with
r(w)>s iff
\[
 M_s(c_0)\in\operatorname{span}_{\mathbb Q}
             \{M_s(C_i):i\text{ repeatable}\}. \tag{4}
\]
Necessity: divide M_s(w)=0 by Delta and rearrange:
\[
 M_s(c_0)=\sum_i(g t_i/\Delta-a_i)M_s(C_i).
\]
For sufficiency, choose rational x_i solving (4). The
order-zero coordinate gives \(\sum_i p_i x_i=g_0\).
Choose integer a_i>=1 so large that a_i+x_i>0 for every i
and g>=L. Let D0 clear all rational denominators and put
t_i=D0(a_i+x_i)>0. Then Delta=\sum_i p_i t_i=D0 g.
The actual ray is valid and
\[
 w=D_0 g(\sum_i x_i C_i-c_0),
\]
so all moments through s vanish. If desired divide k by
the gcd of its counts, which also divides w and preserves
the vanishing conditions.

The degree-zero span condition always holds for a nonempty
configuration. At s=L it never holds: some branching
departure in c0 is outside the chosen repeated loops (a
nonloop arc in the multi-vertex case, or the other loop in
the sole-vertex case), so its corresponding edge coordinate
is nonzero in c0 and zero on every C_i. Thus for each
configuration there is a well-defined maximum s<=L-1 with
(4). The maximum of s+1 over configurations is exactly r_L.
This is a finite rational rank computation, independent
of epsilon, and constructs a witnessing ray.

## 4. Computing the exact leading coefficient J_L

Fix r=r_L. Only configurations satisfying (4) at s=r-1
can contribute a minimizing ray. In each such configuration,
\(Q_r c_0\) is **not** in the span V of the \(Q_r C_i\):
otherwise (4) at s=r would contradict maximality.
Let
\[
 d_{\rm cfg}=\operatorname{dist}(Q_r c_0,V)>0.
\]
Its squared value is computable rationally using Gram
projection onto any independent rational basis of V.
For any ray in this configuration with lower degrees zero,
write \(w=\sum_i z_i C_i-\Delta c_0\), \(z_i=g t_i-\Delta a_i\)
integer. Since \(Q_r w=w^{(r)}\), orthogonal projection onto
V's complement gives \(\|w^{(r)}\|\ge\Delta d_{\rm cfg}\).

Take a reference ray of degree r constructed by (4), with
value J0=D||w_ref^(r)||². To improve it, one only needs
\[
 1\le\Delta\le \sqrt{J_0/D}/d_{\rm cfg}.
\]
This is a finite exact rational squared comparison; use an
integer upper bound if desired. For each such Delta enumerate
nonnegative integer t_i with sum p_i t_i=Delta. Enumerate the
possible residue q=g mod Delta in {0,...,Delta-1}. Finally
enumerate all rational arrays v with coordinate denominator
dividing D and norm²<=J0/D. This is finite, and contains every
possible w^(r) of a minimizing ray. For each v require
Q_{r-1}v=0 and Q_r v=v (exact rational tests).

To test whether v is realizable as \(Q_r w\), introduce
integer unknowns u_i with
\[
 z_i=q t_i+\Delta u_i,\qquad
 \sum_i p_i u_i=g_0-q.
\]
Require u_i<=0 whenever t_i=0, and the linear equations
\[
 Q_r(\sum_i (q t_i+\Delta u_i)C_i-\Delta c_0)=v .
\]
These are integer linear feasibility constraints after
clearing rational denominators, decidable by standard integer
linear programming or Presburger arithmetic. No nonlinear
integer system is needed. Necessity follows by writing
g=q+mDelta and u_i=m t_i-a_i. Conversely, for any feasible
solution choose one sufficiently large integer m so that
a_i=m t_i-u_i>=1 on every t_i>0, and the resulting length
g=q+mDelta>=L. At t_i=0 the inequality ensures a_i=-u_i>=0; the base
arc still has multiplicity one, even when a_i=0.
The length identity follows from the displayed sum condition,
and the constructed c,k have exactly the tested projection.
They satisfy the graph characterization and heavy support.
Thus finite enumeration plus these exact feasibility tests
finds the minimum D||v||². This proves effective computability
of J_L independent of the noise rate, not a practical runtime
bound. At fixed L all dimensions are finite, but may be enormous.

## 5. A degree-L pure contrast is impossible for rays at L>=3

Suppose a ray has zero (L-1)-coordinate prefix marginal.
The suffix marginal is then also zero by circulation balance.
Write its smaller/base count spectrum c and increment k.
Every vertex of c's support must belong to a changed heavy
cycle: its positive total outgoing count cannot be balanced
by zero k-outgoing mass. These cycles are vertex-disjoint,
and each has exactly one noncycle exit and one noncycle
entrance of count one (heavy-cycle theorem).

At every vertex on a changed cycle C_i, k's outgoing total is
the same positive integer t_i. Equality of normalized prefix
marginals forces c's total outgoing count to equal the constant
q_i=g t_i/Delta (an integer). At the unique exit vertex v_i,
the heavy successor edge has count q_i-1; at every other
vertex it has count q_i. Balance now forces the unique
noncycle entrance of C_i to arrive at the heavy successor
vertex v_i^+ of its exit: that is the only vertex at which
incoming heavy count is q_i-1 rather than q_i. This includes
the period-one loop case.

Every light exit leads to some changed cycle's entrance,
because every support vertex lies on a changed cycle. It
cannot be an internal chord of its own cycle: that would
have the same tail and head as its heavy successor edge,
and for L>=2 a de Bruijn edge word is determined by those
two vertices, so the types would be identical. Contract
the changed cycles. The resulting digraph has exactly
one incoming and outgoing light edge per vertex, and is
strongly connected, hence is a directed simple cycle
through all the changed cycles (at least two). Relabel them
in that cyclic order.

Let v_i be the (L-1)-mer at the exit of C_i. Its light
outgoing arc has head v_{i+1}^+, the heavy successor of the
next exit vertex. De Bruijn overlap forces the suffix of
v_i of length L-2 to equal the prefix of v_{i+1}^+ of
length L-2, which equals the suffix of v_{i+1} of length
L-2. Therefore all exit vertices share one common middle
context u of length L-2. The signed difference w is zero
on every non-exit heavy edge (by q_i=g t_i/Delta), equals
+Delta on each heavy exit edge, and -Delta on each light
exit edge. There are no other edges. Every edge on which
w is nonzero has form a u b, with the **same** middle word u.

Consequently the two-coordinate marginal onto the first
and last positions is a nonzero array: on the support of w
these two letters determine the entire edge word. If the
prefix marginal vanishes, the one-coordinate marginals
vanish as well, including the last by stationarity.
The ray then has distinguishing degree exactly two.
In particular for L>=3 no ray can have vanishing marginals
through degree L-1 (which would include that prefix and
the endpoint pair). Hence r_L<=L-1.

Finally for any L>=2 the equal-run genome A^m C^m, m>=L+1,
is a primitive singleton at read length L: the two constant
(L-1)-mer vertices are joined by deterministic paths
containing the two boundary transitions, and the compressed
cactus has one repeated self-loop at each of two branch
vertices. At L=2 the paths are the two connecting arcs.
The increment k consists of the two homopolymer loop edges,
one each. Its single-letter counts are proportional to
those of the equal-run genome, so all degree-one marginals
of w vanish. The adjacent pair AC occurs in c but not k,
giving nonzero degree two. Thus r_L>=2. Together with the
preceding upper bound and the elementary r_2<=2 this proves
r_2=r_3=2. For L>=4 the exact sequence r_L remains a
concrete finite-algebraic research problem. No claim that
r_L=2 for all L is made.



## Audit reconciliation

The independent round-7 audit checked the orthogonal expansion,
uniform limit and discreteness, the rank and ILP algebra, and the
prefix-zero obstruction. It requested clarification of the exact
affine support parametrization and subset handling. These are now
explicit in sections 3--4. We retain the forced-path compression
used throughout this project, not edge-disjoint maximal-chain
compression; a shared forced suffix is counted per arc expansion.
The underlying cactus theorem was independently audited in round 6.
No new Lean verification follows from these analytical audits.
