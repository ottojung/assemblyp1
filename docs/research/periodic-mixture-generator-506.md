# Exact moment generation for bounded mixtures of short periodic cycles

Issue #506, 2026-12-08 UTC, round 7. Analytical proof candidate.
This is a structural additional generator for the original
unknown-length benchmark, at every informative substitution rate.
It is not a uniform solution over all singleton genomes.

## 1. Result

Fix a positive integer M and a rational informative symmetric
substitution rate epsilon (0<epsilon<=1, epsilon!=3/4).
Suppose a true primitive singleton spectrum c of length G>=L
has a branch-compressed cactus whose expanded cycles number
at most M. Write their distinct minimal periods as p in P.
Assume only
\[
 p\le L\quad(p\in P). \tag{A}
\]
There is no pairwise period-sum or common-multiple condition.
Multiple distinct cycles may have the same period. A nonbranching support
may be treated as one expanded cycle, of period G, so (A)
then requires G=L.

There is a deterministic polynomial-bit-time candidate generator
given a proposed length h and the noisy reads, with neither
the actual spectrum nor its cycle periods supplied. If h=G
and the assumptions hold, its candidate list contains the true
genome with probability >=1-delta, using
\[
 n\ge C_{\varepsilon,M} G^2 \log(GL/\delta) \tag{1}
\]
reads. There are at most O_M(L^M) candidates per proposed length
and the polynomial exponents and sample constants depend only
on fixed M and epsilon. All wrong candidates are checked for
primitive singleton membership, and invalid inputs have
bounded fallback. No claim is made about practical speed.

For positive-entry informative 0<epsilon<1, the existing
adjacent-length minimax lower bound Omega_epsilon(B^4/L log(1/delta))
for B>L pays for (1) uniformly when G<=B. Union the generator
with the existing length-list generators, using fresh held-out
data and the certified finite-list selector. Thus the same
length-blind estimator is constant-factor competitive with
the original all-genome minimax benchmark on these additional
truths whenever B>L, even at the middle noise rates. The
full-length hybrid remains available for B=L. This does not
give a uniform guarantee on the entire C(B,L) if other truths
lack (A) or exceed the fixed M.

At epsilon=1 the lower bound is Omega(B^3/L log(1/delta));
it pays for (1) at delta<=1/L (using G<=B and B>=L), or up
to a logarithmic factor at arbitrary confidence when G is
comparable to B. More generally use the explicit inequality
G² log(GL/delta) <= C (B³/L) log(1/delta). This is not a new
uniform exclusion-channel lower bound.

## 2. The exact mixture representation

The compressed cactus's simple cycles partition its arc types.
Every nonloop arc has count one. A repeated compressed self-loop
is a cycle by itself. Hence all arcs of any compressed simple
cycle have a common multiplicity m_i>=1 (one unless it is a
repeated loop). Expand the arcs to their forced paths. As proved
in branch-packing-506.md, each expanded cycle is a simple
directed de Bruijn cycle with p_i edges, and its periodic
spelling W_i has minimal period exactly p_i: a smaller period
would repeat a vertex. Different expanded cycles have distinct
periodic orbits (their branching departures differ), though
their expanded paths can share suffixes. For a nonbranching
support take its one simple cycle with multiplicity one.

Let C_i(w) be the length-L count of edge word w in one
periodic traversal of W_i; p_i=sum C_i. Then
\[
 c=\sum_{i=1}^s m_i C_i,\quad
 G=\sum_i m_i p_i,\quad
 p_c=\sum_i \alpha_i P_i,\quad \alpha_i=m_i p_i/G,
 \quad s\le M .
\]
Here P_i is the uniform law of length-L windows of the
bi-infinite periodic word W_i. This identity counts arc
expansions, not an assumption that all cycles are contiguous
in the actual genome spelling. Under the iid substitution
channel the read law is the corresponding mixture of noisy
periodic components.

The generator below in fact works for any such latent mixture
with <=M distinct periodic orbits, positive rational weights
and a common denominator h for its raw moments. The singleton
structure provides exactly this mixture representation and
allows spelling after count recovery.

## 3. Exact low-degree raw moments

Encode DNA letters as f in {1,2,3,4}. Set
\[
 R=2(M-1)+6(2M-1)=14M-8 .
\]
For each tuple of at most R positions in the L-window
(repetition allowed), the clean raw moment is an integer
multiple of 1/G. At a correct proposed length h=G, recover
every raw moment exactly by inverse-channel estimation and
rounding h times its sample average. At repeated positions
use the inverse statistic for the appropriate power f^j,
not repeated powers of one inverse estimate. Independence at
distinct positions gives unbiasedness. The magnitude of each
statistic is bounded by a constant depending only on fixed
M and epsilon. There are at most (L+1)^{R+1} queries.
Hoeffding/median-of-means and a union bound yield (1);
for incorrect h still perform bounded rounding and guards.

All raw moments used below are expectations of integer
polynomials in the latent L-window of total degree <=R,
with coefficients and number of terms of polynomial bit
size for fixed M. Thus they are known exactly after
this first step, with no need to estimate products of
noisy estimates or divide an empirical value by a small
unknown weight. Polynomial expansion has at most L^{O(M)}
terms, which is polynomial for fixed M. The stored moments
can equivalently be queried from their table. Degree zero
is the remaining total mixture weight when some components
have been subtracted.

## 4. Eliminate periods one by one without their common multiple

Enumerate every set P of at most M distinct positive integers
<=L. There are O_M(L^M) such guesses. For the correct set,
process periods in descending order; maintain the exact
residual raw-moment oracle after subtracting all previously
recovered larger-period components.

For the current largest remaining period p, and every other
remaining period q<p, define
\[
 D_{q,p}(x)=\sum_{t=0}^{p-q-1}
              (f(x_t)-f(x_{t+q}))^2.
\]
All positions fit into the first p<=L observed letters.
On a q-periodic component this polynomial vanishes.
On a p-periodic component it is nonnegative, but need
not be positive at every phase or constant over phases.
The following elementary observation is what removes any
condition of the form p+q<=L.

**Unbordered rotation lemma.** The lexicographically least
rotation of a primitive p-letter word is unbordered
(has no nonempty proper prefix that is also a suffix).
Indeed it is strictly less than every nontrivial rotation.
If it had a proper border b, write w=b u=v b with
|u|=|v|=p-|b|>0. The rotations b v and u b are nontrivial.
From b u<b v infer u<v; from v b<u b infer v<u.
Contradiction. A length-p linear word has period q<p
iff it has a border of length p-q, so this rotation
has D_{q,p}>0 for every q<p.

Use the filter
\[
 F_p(x)=\prod_{q<p,\ q\in P_{\rm remaining}}D_{q,p}(x).
\]
It has degree <=2(M-1), is nonnegative on all words,
and vanishes identically on every remaining orbit of
period other than p. On each primitive p-orbit it has
strictly positive **average**
\[
 \bar F_p(W_i)=p^{-1}\sum_{a=0}^{p-1}F_p(\operatorname{rot}_a W_i)>0,
\]
because at least its unbordered rotation contributes a
positive integer. If there are no other periods F_p=1.
This filter need not be bounded independently of L; we
evaluate it on exact raw moments, so no additional
statistical amplification occurs.

For any H that is constant on each p-orbit (in particular
a polynomial in its cyclic invariant vector), the oracle
E_remaining[F_p(x) H(x)] is exactly the positive finite
measure on these orbit invariants with weights
beta_i=alpha_i bar F_p(W_i).
The individual filter values may vary with phase; the
weighted mean identity follows by factoring out H from
each uniform rotation average. This distinction is
essential: no phase-invariance of F_p is claimed.

After recovering the p-orbits and their beta_i, evaluate
the filter on all p rotations of each recovered word,
obtain bar F_p exactly, and divide to get the original
alpha_i. Subtract their raw moment contributions and
process the next period.

The initial more restrictive idea used comparisons over
a whole p-period at lag q and required p+q<=L. That
restriction would exclude adjacent distinct-period
cycles by Fine-Wilf, because their shared branch vertex
already supplies L-1 symbols of agreement. The unbordered
rotation lemma above fixes this defect rather than
merely weakening the stated class.

## 5. Recover multiple orbits of the same period

For a p-periodic word, let V(x) be its vector of integer
cyclic correlations through degree six of the first p
letters, including all tuples of cyclic offsets:
\[
 V_{r,t}(x)=\sum_{j=0}^{p-1}\prod_{\ell=1}^r
                       f(x_{(j+t_\ell)\bmod p}),\quad r\le6.
\]
Each coordinate is constant under the latent shift and
takes integer values between p and p4^6 (or include the
constant coordinate). By the rational six-moment theorem,
these vectors distinguish periodic orbits of length p,
even with missing Fourier orders. (For p=1 the first
moment alone distinguishes letters.) The weighted measure
on V therefore has at most M distinct positive atoms.
We can compute its moments in the coordinates V through
degree 2M-1: expand products of at most 2M-1 cyclic
correlations and multiply by F_p, then query the exact
raw moments. Total raw degree is <=R.

We give an explicit exact rational finite-support
reconstruction, so no moment identifiability theorem is
used as an algorithmic black box.

Let the feature list consist of every monomial in V's
coordinates of total degree <=M-1, including 1.
If there are s<=M distinct atoms v_1,...,v_s, these
features span all functions on the atom set: for each i
and each j!=i choose a coordinate r_ij with
v_i[r_ij]!=v_j[r_ij], and multiply the s-1 factors
\[
 \frac{V_{r_{ij}}-v_j[r_{ij}]}
      {v_i[r_{ij}]-v_j[r_{ij}]} .
\]
The resulting polynomial is the indicator of atom i on the
support. This is only a spanning proof; the algorithm
does not know the atoms yet.

The Gram matrix of these features under the positive
measure with weights beta_i is exactly known from moments
of degree <=2(M-1). Find a maximal independent sublist
via rational rank, with Gram matrix G0 of size s. If
the measure has zero mass (wrong proposed set may cause
this) skip or reject according to a fixed guard; on the
correct guess each selected period has positive mass.
Abort if rank exceeds M or positivity/consistency fails.
For each coordinate r of V compute the multiplication
matrix
\[
 A_r=G_0^{-1} C_r,\qquad
 (C_r)_{ij}=E[F_p\,\phi_i(V)V_r\phi_j(V)] .
\]
It uses degree <=2M-1. On the exact valid measure the
basis spans all functions on its support, so these matrices
are simultaneously diagonalizable in evaluation coordinates,
with diagonal entries v_i[r]. Their action is precisely
pointwise multiplication.

Recover every joint eigenvalue vector by sequentially
partitioning the coefficient space. Start with Q^s.
For each coordinate r and each current nonzero subspace,
intersect it with ker(A_r-z I) for each integer z in the
known range [p,p4^6] (or a larger safe range).
Keep nonzero intersections, appending z to the partial
coordinate vector. Each retained subspace consists in
evaluation coordinates of functions supported on atoms
matching the recorded values. Hence the intersections
partition it, the total number of nonzero subspaces is
at most s, and at the end each corresponds to one atom.
On invalid data cap the number of subspaces by M and
all rank computations by their predetermined dimensions.
Each rank test can recompute from the original linear
equations to avoid repeated basis coefficient growth.

Now the known joint coordinate vectors are exactly the
degree-six cyclic moments of each p-orbit. Apply the
rational-six-moment-reconstruction-506.md algorithm to
each vector to recover its word W_i up to rotation.
Validate degree-six moments and minimal period p exactly;
invalid candidates are rejected. Obtain beta_i by
solving the linear equations
\[
 E[F_p\,\phi_j(V)]=\sum_i\beta_i\phi_j(v_i)
\]
on the s basis features; their evaluation matrix is
invertible by independence. All coefficients are exact
rational; reject nonpositive weights on invalid guesses.
Then alpha_i=beta_i/bar F_p(W_i), using the exact average
over all p rotations of the recovered word. This is an exact
recovery, not an approximate mixture moment inversion
with condition-number assumptions.

Subtract the original component expectations alpha_i times
uniform p-orbit raw moments from the residual table.
Repeat for the remaining periods. At the correct guess
the total recovered number of components is <=M, weights
sum to 1 and the residual is zero. On invalid guesses cap
total components and enforce weight, range and exact moment
consistency guards, aborting if any fail.

## 6. Construct the candidate spectrum and complexity

For each recovered p-orbit W_i explicitly enumerate its p
length-L periodic windows and their multiplicities C_i.
Form
\[
 \widehat c=h\sum_i (\alpha_i/p_i) C_i .
\]
Check all entries are positive integers on support, total
h, balanced and strongly connected. Use the compressed-cactus
recognition and spell by Hierholzer if primitive singleton.
One spectrum at most per period set. Correct h and true
set give exactly c by Sections 2-5 and the raw-moment event.
Invalid input never produces an over-budget candidate:
support has at most h positive integer edges, output length
h; proposed lengths can be capped at n+L without hurting
the sufficient sample regime.

The feature count is O_M(p^{5(M-1)}) using translation-invariant
cyclic coordinates (or a larger polynomial using all offsets).
For each coordinate we expand fixed-degree polynomials over
L positions; denominators from exact raw moments are at most
h before linear algebra. The filter and feature coefficients,
products, sums and Gram entries have polynomial bit lengths
at fixed M. Gram inverses and linear rank/weight systems are
handled by rational fraction-free elimination, with polynomial
height bounds from determinants of polynomial-size matrices
with polynomial-size entries. Subtracting at most M component
weights from a table keeps polynomial bit length. All period
sets, h<=n+L, monomial lists, eigenspace grids and validation
steps have polynomial count at fixed M. Thus the generator
is uniform polynomial bit time and makes no extra sample
queries after the initial moment estimation.

To use with the earlier selector, sort the union candidate
list by length, breaking ties deterministically, and
deduplicate rotation classes. The good prefix through B
contains all candidates of lengths <=B. Its minimax risk
is bounded by that of C(B,L), irrespective of whether
there are one or many candidates per length. The selector
proof only needs a polynomial-size list, explicit rational
read laws, and a prefix containing truth. Its moderate
confidence simulation branch has polynomial runtime with
the same delta>=1/n guard (or the polynomial-Mlist guard
from the earlier notes); in the high-confidence branch the
extra log list factor is O_M(log(n+L)), absorbed by
log(1/delta). Constants may depend on fixed M. This justifies
the comparison stated in Section 1.

## 7. Scope and next steps

This method exploits the *exact* additive cycle decomposition
of singleton spectra and a product of degree-two periodicity filters, with positivity
at an unbordered rotation.
It does not cover a nonbranching genome whose period G>L,
or a long expanded cycle exceeding L. In particular a
bounded ratio B/L alone does not imply (A). It is an additional candidate generator,
not an unconditional theorem for the remaining middle-noise
regime. The key next mathematical question is whether one can
extend the phase-invariant filters to longer components or
combine them with an optimal generator for a residual
nonbranching long cycle.

Related established ingredients are bounded cyclic deck
reconstruction and finite-support moment inversion /
multiplication matrices; no novelty claim for those
methods is made. The new structural use is to reconstruct
the exact periodic-cycle mixture from a bounded-degree
partial-read moment table, without a common period.
Independent review and Lean verification remain outstanding.



Reference checks: 226 primitive binary necklaces through length
10 passed the unbordered filter lemma, with 223 phase-varying
filters. Five exact raw-moment oracle mixture reconstructions
passed, including three primitive singleton spectra. The
companion verifier grows the monomial basis from 1 by trying
products of existing basis elements with each coordinate.
Processing by nondecreasing degree preserves the span of all
monomials through each degree; every newly independent feature
is added, and a dependent feature's products are already in
the span of products of earlier basis features. Stop at rank M
or once multiplication closure holds. This uses only degree
<=M-1 for candidates when rank<M, and provides a more compact
reference than enumerating all feature monomials. The proof
above allows either implementation.
