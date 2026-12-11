# Bounded-defect reconstruction at arbitrary unknown length and 5% noise (#506)

Status: **independently audited analytical partial result**, ChatGPT, 2026-12-11 UTC.
Session-46 independent audit of PR #544; see audit record below.
This is a complementary subclass result to the rare-filter and short-marker
approaches. It needs neither a separation condition nor a count-one pattern
of small degree. It does not solve milestone 2 or the B=L boundary.

## 1. Statement

Fix an integer Q>=1 as an algorithm-design constant. In the benchmark of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md), let S be
a primitive singleton-own-length-L-spectrum circular DNA genome of unknown
length h>=L>=2, and assume that for some background letter b0 at most Q
of the h positions differ from b0. Neither h, B, b0, nor the actual defect
count is given. The channel is exactly 5% symmetric independent substitution.

There is a candidate deterministic estimator with worst-case O_Q(nL+L)
bounded-word work on every input, error at most 2^-t (t>=3) on this subclass,
whenever

    n >= C_Q h^4 t/L.                                      (1)

It follows that the estimator is constant-competitive against the
unrestricted benchmark sample threshold N*(B,L,1/20,2^-t) on this
subclass for every B>L, using the known adjacent-length lower bound
Omega(B^4 t/L). This is not a minimax theorem restricted to the subclass
and not a uniform theorem on all promised genomes. In particular when
B=L the sufficient count L^3 t in (1) is too large; the full-read two-defect lower bound and the polynomial-time upper-bound
candidate in archived full-length-noisy-sharp-506.md give the benchmark
scale L(t+log L); see sparse-offset-obstruction-506.md for the two-defect
family and the reviewed full-access bound. The archived upper bound is
not re-proved here. No full-length fast branch is supplied.

The proof exploits sparsity of *non-background positions*, not sparsity of
nearby rotations. Thus e.g. the two identical sparse-defect family that
defeats bounded close-start hypotheses is included for B>L whenever the
singleton-fibre promise holds. All h/L ratios are allowed, including h>>L.

## 2. A length ceiling derived from the available budget

Put D=2Q, R=2^D and V=D^2+4. Choose a sufficiently large fixed integer C
depending only on Q as specified in Sec. 8. If t is not a canonical
integer >=3, or t>n, return a bounded fallback. Compute the largest
integer U satisfying

    C U^4 t <= nL,

with U=0 if none. Use binary search with saturating products and a
search bound n+L+1. If U<L return A^L. On passing U>=L we have
n>=C U^4 t/L>=C U^3 t; hence U<=n and all lengths/allocations below
are bounded. On the sufficient-sample path (1), taking C_Q=C ensures
U>=h. There is no stochastic pilot or assumption that U approximates h
within a constant factor. Every subsequent guard and budget is defined
using U, not h. Excess samples simply enlarge this ceiling.

## 3. Discover the background and the normalized defect-pattern support

For a labelled pattern P=(d_i,a_i) at distinct positions 0=d_1<...<d_r<L
write c(P) for the number of cyclic starts of S matching the letters,
and p(P)=c(P)/h. The inverse channel is M(a,y)=59/56 for a=y,
-1/56 otherwise. A fixed-placement statistic

    X_P(Y)=prod_i M(a_i,Y[d_i])

has mean p(P) and is bounded by R for r<=D. This is unconditional
on the latent start, with noise independent at distinct coordinates.

Set u=1/(16 D U), b_L=ceil(log2 L), and F=512 D^2 R^2. Use a fresh
block of m0=F U^2(t+b_L+8) reads to estimate the four singleton
masses and all 16(L-1) labelled pair masses (offsets 0,d for
1<=d<L). At most 16L estimates are computed, each in O(m0) word
operations, using only one or two symbols of each read. Hoeffding
at tolerance u gives per-estimate failure <=2^(-t-b_L-7);
the union failure is <=2^(-t-3).

Choose b as a maximum estimated singleton mass, with a fixed tie
rule. If h>2Q, the true b0 is unique plurality and has count at least
h-Q, whereas all other counts are <=Q; the mass gap is >=1/h>=1/U.
Thus b=b0 on the good event. If h<=2Q any b has at most 2Q=D
non-background positions. In either case the total number of
non-background positions relative to b is <=D. Since h>=2 and
S is primitive, at least one such position exists.

Collect all positive pair patterns with both letters different
from b, using the test estimated mass >1/(2U). On the good event
this gives the exact support (positive masses are >=1/U).
There are at most D(D-1) distinct positive labelled pair patterns:
each arises from an ordered pair of distinct defect positions,
whose cyclic forward difference is uniquely determined and lies
in [1,L-1] for an observed pair. Abort if the support exceeds
this cap or any selected index is invalid.

For every possible starting letter a!=b, form candidate normalized
patterns as follows. Include the singleton (0,a); select any
subset of the positive pair list with first letter a, whose
offsets are distinct and whose size is at most D-1, and append
the corresponding offset/letter pairs to (0,a). Sort offsets.
There are at most

    K_D = 3 * 2^(D(D-1))

candidates, a fixed design constant (duplicate representations may
be removed). Every positive normalized non-background pattern is
included: it has degree <=D and every pair linking its first
position to another position is positive. Patterns of degree >D
have zero probability because L<=h. The generation step can be
implemented by recursively enumerating subsets up to D-1, with
a fixed cap on the total number; no L-dependent exponential search.
Its work is O_D(1) apart from the preceding O(L) pair scan.

Use an independent block of m1=F U^2(t+ceil(log2 K_D)+8) reads to
estimate every candidate mass, including zero candidates and
singletons, at tolerance u. Conditional on the first block's good
event, the candidate list is now fixed; Hoeffding and union over
<=K_D candidates give failure <=2^(-t-7). Thus every positive
normalized pattern has its mass estimated within u and every
omitted normalized pattern has exactly zero mass. No conditional
noise independence after filtering is used.

## 4. One finely estimated rare marginal

Choose any non-background letter a with its m1 singleton estimate
>1/(2U). If none, fall back. On the good events at least one exists,
and this choice has true multiplicity c0 in [1,D] and mass p0=c0/h.

For fresh reads evaluate

    Z(Y)=(1/L) sum_(i=0)^(L-1) M(a,Y[i]).

Its expectation is p0. Given the latent start, noise is independent,
so conditional variance is <=4/L (each summand has magnitude <=2).
The conditional mean is the number of occurrences of a in that
clean read divided by L, at most D/L because L<=h. Its variance
is <=D^2/L^2. Therefore Var(Z)<=V/L. This rare-marginal variance
bound does not depend on local separation or the true h/L ratio.

Use g=t+4 disjoint groups each of m_f=ceil(2^14 V U^4/L) fresh
reads. Chebyshev at tolerance 1/(16U^2) gives failure <=1/64 for
each group. For its empirical mean z, find a closest rational

    c/H,   1<=c<=D,  L<=H<=U,

by an O_D(U) enumeration, comparing exact cross-products. On the
good group event it equals p0: the true p0 is in the list, and
any *distinct rational value* in the list differs by >=1/U^2.
Coincident representations are not distinct values. Return a pair
representing that rational, breaking ties deterministically.
Majority cancellation comparing rational values (cross-products,
not pair identity) over the g independent groups gives the exact
p0 except with probability <=2^g(1/64)^(g/2)=2^(-2g)<=2^(-t-4).
If there is no majority, the algorithm may return any group's
value; only the success event matters. All computations are bounded
even on invalid data.

The stage estimates only one positive rare marginal finely, not
every higher-degree pattern. Its sample cost is O_D(U^4 t/L) and
each read costs O(L). Enumeration per group costs O_D(U), covered
by m_f L. No rational numerator uniqueness is assumed.

## 5. Exact denominator via integrality of every coarse pattern

Given the candidate rational p0, consider each H in [L,U] such that
H p0 is an integer in [1,D]. There are at most D such H, obtained
from H=c/p0 with c=1,...,D. For each H, test every estimated normalized
pattern p_hat(P) from Sec. 3. Round H p_hat(P) to the nearest integer
and require the distance to that integer to be <=1/(4D), and the
integer to lie in [0,D]. Choose the least H passing all tests,
otherwise fall back.

On the good events the true h passes, with exact rounded counts.
For any H in this rational candidate set, since p0=c0/h,

    H/h = c'/c0,   1<=c',c0<=D.

Thus H p(P)=c(P)c'/c0 is either an integer or differs from every
integer by at least 1/D. The estimate error satisfies
H |p_hat(P)-p(P)| < U u = 1/(16D).
Consequently a passed test proves that H p(P) is an integer
(and the rounded value is exact). Omitted normalized patterns have
zero mass, so ALL normalized non-background pattern masses, and
all their translates inside the read, are integer after scaling by H.

Every exact clean length-L window probability is an integer linear
combination of these partial pattern probabilities and 1: use
inclusion-exclusion over undesired non-background letters at
positions supposed to equal b, or the finite descending subset
inversion in Sec. 6. Terms of degree >D or outside the enumerated
positive support vanish. Since H itself is an integer, every exact
window probability is therefore an integer after scaling by H.

Now invoke the kernel-checked structural theorem
[SingletonBESTDegree.exists_count_one](../../AssemblyP1/SingletonBESTDegree.lean):
a primitive genome with singleton own-length L-spectrum fibre
and L>=2 has an exact clean window of multiplicity one.
For that window its probability is 1/h, so integrality implies
H/h is an integer. Any passing H is thus a multiple of h; h passes,
so the smallest passing H is exactly h.

This also handles cases with no count-one non-background moment.
Example: two identical defects with gaps L and L+1 at h=2L+1
have all non-background window-word spectrum multiplicities even and the
all-background window-word multiplicity one. The rational mass 2/h and the integer full-window
condition recover h; no uniquely occurring defect marker is needed.
The theorem does not say that arbitrary genomes have a count-one
short pattern. It uses the precise singleton-fibre promise.

## 6. Reconstruct integer window counts in a sparse subset lattice

At the selected H=h, take each normalized candidate P with
positive rounded count and translate its offsets by j for every
0<=j<L-span(P). Retain the partial labelled sets of defect
positions. The empty pattern is handled separately. Each translated
pattern F has exact integer occurrence count c(F)=c(P) by uniform
circular starts; all true positive partial non-background patterns
inside the read occur in this list. Deduplicate if needed. The
number of nonempty patterns is <=K_D L.

Process the list in descending order of cardinality. For a
partial labelled set F define

    e(F)=c(F)-sum_(F' strictly contains F) e(F').

Here containment requires the same letters at all shared positions.
Each exact clean window has a unique set of non-background labelled
positions, and its start contributes to c(F) precisely when its
set contains F. All positive exact window sets appear in the list.
Thus the recurrence recovers their exact multiplicities by
descending induction. The all-background window multiplicity is
H-sum_F e(F). Validate nonnegative counts and total H; reject
otherwise. On good data these checks all pass. This is a direct
finite Möbius inversion, not an enumeration of 4^L words.

There are O_D(L) sets of size <=D; containment can be tested in
O_D(1). Even a pairwise implementation costs O_D(L^2).
For each positive e(F), spell its length-L word using b elsewhere,
insert into a trie of (L-1)-prefix and suffix vertices, and make
its directed edge with count e(F). Check that positive support is
balanced and weakly connected. Traverse an Euler circuit with
explicit multiplicities (total H), output the first symbol of each
edge in circuit order. The overlapping cyclic windows of the
spelling are the counted edge words, so the singleton-fibre promise
implies it is a rotation of S. Work O_D(L^2+HL), no determinant,
no unknown-length scan beyond the cheap rational test.

All postprocessing is guarded: number of patterns <=K_D L, their
degree <=D, all indices in range, e(F) nonnegative with total <=H,
candidate length <=U, edges explicit only after count guard. On
any failure return A^L. Integer sums can be saturated at their
explicit polynomial upper bounds on bad inputs. Thus no malformed
transcript can cause excessive allocation or nontermination.

## 7. Probability and comparison

The first block's failure is <=2^(-t-3); the independent candidate
block fails conditionally with probability <=2^(-t-7); the fine
marginal fails conditionally with probability <=2^(-t-4).
On their intersection the denominator and reconstruction are exact.
Their sum is <2^-t.

For the benchmark comparison, take one-C genomes A^(g-1)C,
A^(h'-1)C at g=B-1 and h'=B. These are primitive and their spectra
determine their letter multiplicities, hence singleton fibres.
When B>L, their noisy laws have density relative to the all-A
product law P0 of the form 1+Z/j for j=g,h', where Z is a sum of
L independent centered likelihood-ratio increments under P0,
each with variance v5=45472/855. Each component one-C likelihood
ratio is at least 1/57, so q_h'/P0>=1/57. It follows directly that

    KL(q_g||q_h') <= chi^2(q_g,q_h') <= 57 L v5/(g^2 h'^2).

Binary testing with maximal error delta=2^-t gives
n KL>=ln(1/(4delta))=(t-2)ln2. Since g>=B/2 and t>=3,

    N*(B,L,delta) >= (ln2)/(684 v5) B^4 t/L.

This is the adjacent-length lower bound used throughout #506
(including B=L+1). It holds for an unrestricted estimator knowing B.
Since actual h<=B, a sufficiently large constant multiple of N*
pays (1). This argument makes no claim at B=L.

## 8. Worst-case sample and time accounting

All stage budgets are precomputed before allocating pattern lists.
With D fixed, F=512D^2R^2 and k_D=ceil(log2 K_D), the two coarse
blocks have total

    m0+m1 = F U^2(2t+b_L+k_D+16).

For U>=L>=2, b_L<=U, t>=3, hence
m0+m1 <= F(k_D+20) U^3 t <= F(k_D+20) U^4 t/L.
Also (t+4)m_f <= 3t(2^14 V+1)U^4/L, because U^4/L>=1.
Take e.g.

    C = F(k_D+20) + 3(2^14 V+1) + 1.

Then the chosen scale U pays all disjoint blocks, and n>=C U^4t/L.
For n insufficient to choose U>=L, fallback costs O(L) after
bounded header arithmetic. Before any access recheck cumulative
budgets with saturation against n.

The pair scan costs O_D(m0 L), the candidate scan O_D(m1) and
the fine stage O_D(g m_f L + g U); all are O_D(nL).
The O_D(L^2+UL) sparse-spectrum processing is also paid, since
nL>=C U^4t and L<=U. Computing U by saturating binary search,
confidence normalization, integer logs and fixed design constants
cost O_D(log(n+L+2)) bounded-word operations and fit O_D(nL+L).
Every sum, denominator (56^r or 56 L), count and rational
cross-product uses O_D(log(nL+L+2)) bits with a fixed Q-dependent
width multiplier, not unbounded unit-cost arithmetic. Header
products can use a fixed number of words or saturation. On
undersampled inputs confidence bits are read only up to the
sentinel >n, as in the benchmark convention; n=0 returns A^L.
The algorithm is deterministic.

## 9. Bounded evidence and open work

Run `python3 docs/research/verify_506_bounded_defect_all_lengths.py`.
The finite verifier checks normalized support generation from
positive labelled pair support, integrality-based denominator
selection with exact rational perturbations, sparse subset
inversion and Euler spelling, and arithmetic guard bounds.
It tests only small genomes and is not an end-to-end noisy
simulation or an independent proof.

Fixed Q is essential: candidate enumeration and inverse-statistic
constants grow with Q. There is no claim for growing defect counts,
for arbitrary background structure, or for the full-length
benchmark sample budget. The independent audit checked integer consistency against the exact
Lean count-one statement at source level, sample splitting and the
bad-input guards; no new Lean build or formalization was performed. No Lean or paper
promotion, and no uniform milestone completion.

## 10. Independent audit record

A separate managed agent (SubQ Savant 1.4 Free) reviewed exact PR #544
head `84fa26379e25acfdaa9205f5ef24fc0e1c883374` and found no blocking
mathematical defect in either this note or the sparse-lag-change companion.
Both shipped verifiers were rerun successfully. Independent finite checks
included 231,590 bounded-defect instances and 15,705 lag-change
word/lag/length cases with 334,417 joint prefix/mark instances, including
small genomes with arbitrary selected background and larger genomes with
plurality background. The audit checked the exact count-one theorem's
hypotheses against its Lean source, but did not rebuild the library.
Non-blocking remarks clarified the full-read benchmark citation, the
meaning of a mark-event multiplicity, and the distinction between a
window-word multiplicity and its internal number of defects. The shipped
verifier now sends the reconstructed spectrum itself to the Euler
routine. These are independently audited paper arguments and bounded
checks, not kernel-checked new results or a uniform solution.
