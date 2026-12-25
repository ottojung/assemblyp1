# Monotone rounded spectra and periodic-lap length certification (#506)

Status: **independently audited analytical result** (two independent
audits of `631eacf`, 2026-12-11, both PASS within the stated scope;
non-blocking notation and exposition points only), ChatGPT, 2026-12-11 UTC.
A positive subclass result at exactly 5% noise, plus a general structural
reduction in the dense regime. Not a uniform minimax theorem, not a
Lean formalization, and not a milestone completion.

**R-MLC-1 (2026-12-25, repair note):** the read constant `C=C_Q` is now
explicit: `C_Q(Q)=160000*(8*Q^2*16^Q+2)` is sufficient (derivation and
verifier in [monotone-lap-cq-506.md](monotone-lap-cq-506.md)). This
narrows R-V2-5 (row 29 unquantified constant) without changing the
subclass claim.

## 1. Statement

Use the exact benchmark of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md): a
primitive circular DNA genome S of unknown length h>=L>=2 with singleton
own-length L-spectrum fibre; n independent oriented uniform-start reads;
5% independent symmetric substitutions. Neither h nor B is supplied.
Write V=3307/3136 and D=4^L. Consider the dense-regime inequalities

    h^4 >= L D,                  h^2 >= L^2 V^L.              (D)

A heavy edge of the length-L de Bruijn spectrum graph is an edge word
with multiplicity at least two. Let P(S) be the set of lengths of
simple directed cycles of heavy edges (not all cycles of the support).
Fix Q>=1 as an algorithm-design constant. Assume at least one of:

    (A) P(S) is empty;
    (B) all elements of P(S) divide some integer p<=floor(L/2);
    (C) |P(S)|<=Q and every p in P(S) satisfies 4p+2<=L;
    (E) every p in P(S) satisfies p^2>=L V^L.

There is a candidate deterministic length-blind estimator with
worst-case O_Q(nL+L) bounded-word work on every input, error at most
2^-t (integer t>=3) on this subclass, whenever

    n >= C_Q h^4 t/L.                                      (1)

In particular this budget is paid, up to a constant, by the known
unrestricted adjacent-length lower bound Omega(B^4 t/L) when B>L.
It is not the B=L sample scale. No assumption is made on the number
of non-background letters, lag changes, or near-duplicate rotations.
The conditions are sufficient, not necessary: the algorithm checks
the lengths of only the cycles that actually vary among its data-driven
rounded candidates. The dense conditions (D) are also sufficient
guards, not necessary conditions for the algorithm to succeed.

The main new structural reduction (Sec. 3) applies to every genome
in the benchmark whenever the dense coarse estimate succeeds,
regardless of (A)--(E). It confines all possible lengths after
coarse rounding to a monotone chain of spectra differing by positive
integer laps on disjoint heavy cycles. We do not yet show how to
distinguish those spectra uniformly at the target budget.

## 2. Dense coarse estimation with a guarded ceiling

For a sufficiently large fixed integer C=C_Q (explicit sufficient choice: C_Q(Q):=160000*(8*Q^2*16^Q+2), Q the fixed parameter above; see [monotone-lap-cq-506.md](monotone-lap-cq-506.md), R-MLC-1), define U as the largest
integer satisfying C U^4 t <= nL. Use saturating binary search over
[0,n+L+1], and fall back to A^L when t is invalid, t>n, n<4, U<L,
or the subsequent guards fail. If (1) holds with C_Q=C then U>=h.
On passing, U<=n since U>=L.

The 5% inverse channel is M(a,y)=59/56 if a=y, -1/56 otherwise.
For each length-L word w define

    F_w(Y)=prod_i M(w_i,Y_i).

Then E F_w=p(w)=c(w)/h and Var(F_w)<=V^L, |F_w|<=(59/56)^L<=V^L.
See [dense-split-certificate-506.md](dense-split-certificate-506.md)
for the exact moment identity and inverse tensor. Split the reads
into n1=floor(n/2) training and n2=n-n1 certification reads.
Guard D<=n/4 by saturated exponentiation before allocating a dense
array. Compute the noisy histogram and its tensor inverse on the
training block, giving exact rational estimates z_w of every p(w).
This costs O(n1 L+LD) bounded-word work. It is not a separate
evaluation of every F_w on every read.

Put u=1/(64U), a=t+2L+8. Guard

    n1 >= 16384 U^2 V^L a.

For a centered F_w, the absolute bound is 2V^L. Bernstein at u gives
an exponent at least a, since

    2(V^L+2V^L u/3) <= 3V^L,
    n1 u^2/(3V^L) >= 16384 a/(3*4096)>a.

Thus with probability >=1-2^(-t-7) all estimates obey
|z_w-p(w)|<u, by a union bound over D and e>=2.
Call this event E. Under (D) and (1) the guards hold for C>=C_Q(Q) (R-MLC-1): D<=h^4/L, and a<=3Lt for L>=2,t>=3; n1>=n/3 and
U>=h imply n1>=C U^4 t/(3L)>= (C/9) U^2 V^L a.

Let A={w:z_w>2u}. On E, A is exactly the true support, with
1<=s=|A|<=h<=U and sum_{w in A} z_w<=1+su<=2. Guard these
inequalities with cap U, positivity and nonempty support, and
check weak connectivity of its de Bruijn graph. Set z_min=min_A z_w.
The kernel-checked
[SingletonBESTDegree.exists_count_one](../../AssemblyP1/SingletonBESTDegree.lean)
guarantees some c(w)=1. On E, z_min is achieved only at count-one
words and |z_min-1/h|<u (the gaps between successive true masses
are >=1/h>=1/U). Choose a fixed minimizer w0.

## 3. Monotone chain of balanced rounded spectra

Use ties upward in rounding nonnegative values. For H in [L,U],
let c_H(w)=floor(H z_w+1/2) for w in A and zero otherwise.
Call H eligible if

    7/8 <= H z_min <= 9/8,
    sum_w c_H(w)=H,
    c_H is balanced at every de Bruijn vertex.

Every eligible H has strictly positive counts on all of A.
The support was checked connected once. On E the true h is
eligible and c_h is the true spectrum since h u<=1/64.
Every true count-one word w has z_w<=z_min+2u. Hence for
every eligible H,

    7/8 <= H z_w <= 9/8+2H u <= 37/32 < 3/2,

so c_H(w)=1. For H'<H, c_H-c_H' is coordinatewise nonnegative
because the z_w in A are positive. If both are eligible, the
difference is an integer circulation of total mass H-H', and
its support consists entirely of true heavy edges.

The kernel-checked
[SingletonBESTDegree.heavy_out_unique](../../AssemblyP1/SingletonBESTDegree.lean)
states that a primitive singleton spectrum has at most one heavy
outgoing edge type per vertex. Every nonzero nonnegative balanced
circulation supported on such a functional graph is a union of
simple directed cycles, with constant positive flow on each:
follow a positive edge until a cycle, subtract its minimum flow,
and repeat; all positive edges must lie on a cycle, and a vertex
has only one positive successor. Cycles cannot intersect.
Thus any two eligible spectra differ by nonnegative integer
laps on disjoint heavy cycles.

Let H_- and H_+ be the minimum and maximum eligible lengths. The
positive difference c_H+ - c_H- contains every edge that varies
between any eligible lengths, by monotonicity. The lengths of its
cycles belong to P(S). If H_-=H_+, output its Euler spelling;
on E it is the true length and spectrum. Otherwise check that
the difference graph is a disjoint union of simple directed
cycles with constant positive flows (and fall back if not).
All of these assertions about the difference graph are proved
on E; no promise testing of the true singleton fibre is needed.

### Linear-time enumeration of every eligible length

It would be wasteful to round s counts anew for each H.
For each w, rounding increases by one at the integer threshold

    H_j = ceil((2j-1)/(2 z_w)),  j=1,...,round(U z_w).

Use exact integer division and store an increment event for w in
the bucket H_j. Guard nonnegative positive rational z_w, s<=U and
sum z_w<=2 as above. There are at most

    sum_w round(U z_w) <= 2U+s/2 <= 3U

events, including duplicate thresholds for the same word. Each
threshold is in [1,U]. Sweep H=1,...,U, applying all bucket
increments, maintaining total count, and the signed balance
at each vertex and number of vertices with nonzero balance.
A loop-edge increment changes the total but not the balance.
This takes O(U+s+D) operations including initialization (dense
prefix and suffix identifiers are available by base-4 arithmetic).
Eligibility is tested in constant time per H after its events.
Store the eligible H values, but not all the spectra. Rounding
at the two endpoints and at the finally selected length takes
O(s) operations each. Validate the output counts again before
Euler spelling. All operations are capped on bad inputs.

## 4. Construct a short pattern that annihilates all varying cycles

Each simple directed de Bruijn cycle of length p spells a circular
word of length p; its edge words are the length-L windows of
the bi-infinite p-periodic extension, even when p<L. Thus if
p divides q<L, every edge word on the cycle satisfies w_i=w_(i+q)
for all positions where both are in the word. This statement
uses overlapping length-(L-1) vertices, not a Hamming approximation.

If there is a common multiple q<=floor(L/2) of the varying cycle
lengths, choose q (compute the lcm with saturation at floor(L/2)).
Primitivity and 0<q<h imply some support word has unequal letters
at offsets 0,q. Take those two specified letters as a pattern P.
It occurs in the true circle and no varying-cycle edge word
matches it at any placement.

Otherwise, collect the distinct varying periods p_1,...,p_J.
Require J<=Q and 4p_i+2<=L for all i. Write W=floor(L/2), so
W-1>=2 max_i p_i. There is some length-W substring of S that
has none of these periods. To prove this, assume each length-W
substring of the bi-infinite circular extension has a period
in the list. Since W>=p_i, each extends uniquely to a
bi-infinite p_i-periodic word. Consecutive extensions agree
on their overlap of length W-1>=p_i+p_j. Two bi-infinite
periodic sequences of periods p,q agreeing on at least p+q
consecutive symbols are identical: for each residue modulo p,
choose a representative i in the first p overlap positions;
both i,i+q are in the overlap, so the p-periodic sequence
also has period q. The two q-periodic sequences agree on q
consecutive symbols and hence everywhere. Thus all consecutive
extensions coincide, making the whole circular extension
p_i-periodic for some p_i<h, contrary to primitivity.

Scan the length-W prefixes of support words in A for one with
no period p_i. For each i select a mismatch at offsets
a_i,a_i+p_i within that prefix. Specify the letters at their
union, of cardinality at most 2J, and normalize offsets by
subtracting their minimum. This pattern P occurs in S
(at the corresponding shifted start), has span <=W-1, and
annihilates each varying cycle, even at any placement in a
length-L word. Scan the support to check the pattern against
all varying edges at fixed placement; fall back on failure.
The construction costs O_Q(sL+D) work; no exhaustive search
over offset tuples. On E, if (B) or (C) holds, one of the two
constructions succeeds. Either gives a pattern of degree
r<=2Q and span b<=L/2, with distinct coordinate offsets.

For each eligible H let

    d_H = sum_w c_H(w) 1[w matches P at normalized offsets].

All differences are supported on the varying edges, where
the indicator vanishes, so d_H is the same positive integer
d for every H; compute it once from c_H-. On E d is the
true number of cyclic occurrences of P. In particular
1<=d<=h<=U; guard this bound. No assumption that d=1 or
that the pattern uniquely identifies a start is made.
The ability to use a possibly very common annihilating
pattern is important.

## 5. Exact length by a placement-averaged pattern statistic

For a fresh noisy read Y let q=L-b>=L/2 and

    Z(Y)=(1/q) sum_{j=0}^{q-1} prod_{(i,a) in P} M(a,Y[j+i]).

Its mean is d/h. Given the clean start, each summand is
bounded by R=2^(2Q) and its mean is an indicator of a pattern
occurrence. Each summand overlaps in coordinates with at most
r^2 others including itself. Thus conditional variance is at
most r^2 R^2/q. The conditional mean is in [0,d/q] because
the q cyclic starts are distinct (L<=h). Hence

    Var(Z) <= r^2 R^2/q+d^2/q^2
           <= K_Q d^2/L,     K_Q=8Q^2 R^2+2.

Here d>=1 and L>=2. The estimator uses no conditional filtering
and does not presume independence of overlapping products.

Use g=t+4 independent groups of m=floor(n2/g) fresh reads
(guard m>=1), compute each empirical Z mean z, and return
round(d/z) if z>0 and the rounded H is eligible, else a failure
token. On E, conditioning on the training block fixes the
pattern and d; the certification reads remain independent.
Chebyshev at error d/(16U^2) gives failure probability <=1/64
per group if m>=2^14 K_Q U^4/L, which is ensured by C>=C_Q(Q) (Sec. 2, R-MLC-1; g<=7t/3 and m>=n/(4g) when n2>=2g).
On the good event,

    |d/z-h| < (1/16)/(1-1/(16h)) < 1/2.

A majority of the g group outputs equals h except with
conditional probability <=2^g(1/64)^(g/2)=2^(-2g)<=2^(-t-4).
Select a majority by cancellation and a second pass; otherwise
fall back. This fine stage uses O_Q(nL) work.

## 6. An alternative branch for large gaps in the candidate chain

Let Delta be the minimum positive difference between consecutive
eligible lengths, when there are at least two. If Delta^2>=L V^L,
one can instead certify the length by the count-one word w0
from Sec. 2. Evaluate F_w0(Y) on the independent groups.
Its mean is 1/h and variance <=V^L. The numbers 1/H of
eligible lengths have separation at least Delta/U^2.
Chebyshev at error Delta/(4U^2) gives failure at most

    16 V^L U^4/(m Delta^2) <= 16 U^4/(m L) <= 1/64

for the same C>=C_Q(Q). Choose the eligible H with
nearest reciprocal to each group mean (exact rational comparison,
scan the at most U lengths) and take a majority. It is h with
the same probability as in Sec. 5. Group scans cost O(gU)<=O(nL).
If all true heavy cycles satisfy (E), every nonzero circulation
between eligible spectra contains a lap on a cycle of length
at least sqrt(L V^L). Thus every candidate gap passes this
guard. The branch does not need the short-period hypothesis.

A single deterministic guarded estimator can first handle a
singleton candidate list, next try the large-gap branch, and
otherwise try the short-pattern branch, returning A^L if no
branch is applicable. All branch decisions use only training
data; the fine sample block is used exactly once.

## 7. Work, sample comparison, and scope

The training histogram and inverse tensor cost O(nL+LD).
Dense allocation is guarded by D<=n/4. Event sweep costs
O(U+D), cycle extraction and gcd/lcm computations O(DL)
(even O(log L) work per cycle is paid), support scans and pattern
construction O_Q(sL+D). Fine blocks cost O_Q(nL+gU), and
Euler spelling of the exact balanced connected count vector
costs O(D+UL). All are O_Q(nL+L) under the guards on every
input, including malformed estimates and insufficient sample
sizes. The output on good data is a rotation of S by the
singleton own-length spectrum hypothesis. On failures return
A^L or a guarded spelling of length <=U; no large unchecked
allocation.

Every dense numerator has O(log(n)+L) bits with denominator
n1*56^L. Under D<=n/4, L=O(log(n+L+2)). All exact powers,
event thresholds, products, rational comparisons, pattern
numerators and accumulators have O_Q(log(nL+L+2)) bits. They
can be represented by a fixed Q-dependent number of machine
words of the benchmark logarithmic width, using fixed-size
multiword arithmetic; no unbounded unit-cost arithmetic,
real operations or transcendental functions. Binary search
and saturated confidence decoding take O(log(n+L+2)) work,
and n=0 returns A^L. The probability of failure on the
stated subclass is bounded by 2^(-t-7)+2^(-t-4)<2^-t.

The known adjacent one-C lower bound (see
[bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md),
Sec. 7, and archived unknown-length-competitiveness-506.md)
is Omega(B^4 t/L) for B>L, with an absolute constant at 5%.
Thus (1) is paid on the subclass by a constant multiple of
the unrestricted minimax threshold, when B>L. This does not
show minimax order on the subclass itself. In particular this
is not a B=L solution or a uniform estimator across all S.
The dense guard is a new restriction compared with the
bounded-defect/lag-change algorithms. The latter algorithms
are not subsumed by this result.

Run `python3 docs/research/verify_506_monotone_laps.py`.
The verifier checks exact event sweep versus direct rounding,
bounded monotone candidate differences, constructive short
period annihilation, positive invariant pattern counts,
explicit long-run and alternating-lap examples, overlap
and variance arithmetic, and gap-rounding. Finite checks are
not an independent audit or a proof of the unbounded claims.

Open work: handle varying-cycle lengths outside (B), (C), (E),
including several intermediate periods or many incompatible
short periods. Also remove the dense guard and solve the
full-length sharp sample boundary. No Lean or manuscript
promotion before independent review of this partial result.
