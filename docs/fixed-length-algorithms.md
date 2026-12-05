# Fixed-read-length algorithms: research results for #483

**Status:** secondary parameterized research note, not a new main-text chapter.
The primary variable-L results are in [uniform-assembly.md](uniform-assembly.md). The two algorithms are
implemented in [algorithms/fixed_length.py](../algorithms/fixed_length.py).
The runtime and minimax proofs below are mathematical arguments in a specified
computational model, using standard published theorems. They are not claims
about the runtime of the Lean kernel, the Python interpreter, or a practical
150-base assembler. The deterministic rounding bound and good-spelling implication are
kernel-checked in [DirectSpectrumRecovery.lean](../AssemblyP1/DirectSpectrumRecovery.lean).
The runtime, minimax lower bound and sharper variable-L concentration
arguments are analytical proofs, not formalized complexity theorems.

## 1. Setting and results

Fix an integer read length L >= 2 and a rational substitution probability
epsilon in [0,1]. They are constants, not growing input parameters. The input
is an explicit list of n oriented DNA reads of length L and a known circular
genome length G >= L. The output is an explicit length-G DNA word, interpreted
up to cyclic rotation. Use a word-RAM with word size sufficient to address
the input and output and hold counters up to n+G, with constant-time ordinary
word operations. Equivalently the arithmetic needed outside the linear scans
can be carried out in polynomial bit time in log(n+1)+log(G+1). Constants
depend on L and the fixed rational epsilon. Neither compressed-input/output
algorithms nor sublinear-time assembly are research objectives here.

The principal conclusions are:

1. **Exact ML in linear time.** A deterministic algorithm returns a global
   maximizer of the exact multiset likelihood for every input, including
   infeasible clean samples, zero reads, ties, and all rational error rates
   in [0,1]. Its worst-case running time is O(n+G) in the above model.
   For fixed informative epsilon and sufficiently large G (G >= 4L
   suffices), this is optimal in the worst case: Omega(n+G). At the
   completely randomizing rate, every candidate ties, so scanning is
   unnecessary for a promised-valid input.
2. **Direct linear-time reconstruction.** A deterministic algorithm recovers
   the truth up to rotation with probability at least
   1 - min(1, 2 * 4^L * exp(-n lambda^(2L)/(2G^2))), for every identifiable
   truth and n>=1, where lambda=1-4 epsilon/3 !=0. Its running time is
   O(n+G). It does not optimize likelihood.
3. **Worst-case statistical optimality.** For fixed L, fixed informative
   epsilon, G>=4L and 0<delta<=1/8, both exact ML and direct reconstruction
   need O(G^2 log(1/delta)) reads to achieve error at most delta uniformly
   over identifiable length-G truths. Every estimator, including a
   randomized estimator, requires Omega(G^2 log(1/delta)) reads for such a
   uniform guarantee. Thus both attain the minimax sample-complexity order.
   This does not assert equal finite-sample risk or equal sharp error
   exponents for the two estimators.

At noninformative noise, no estimator can recover every identifiable clean
truth. At nonsingular rates a clean read-law collision remains a noisy
read-law collision. An estimator may happen to recover one of two ambiguous
truths by its tie rule; it cannot consistently recover both. The singleton
spectrum-fibre condition is exactly the identifiability criterion, not a
claim that the direct estimator must fail on each individual ambiguous truth.

## 2. Algorithm A: exact ML

### 2.1. Finite-dimensional integer model

Let k=4^L and v=4^(L-1). Index edges by length-L words, vertices by
length-(L-1) words, and use the directed de Bruijn graph with each edge
from its prefix to its suffix. A circular word determines an integer
count vector c>=0 with sum G and zero incidence imbalance. Conversely,
a positive-support-connected vector satisfying these conditions has an
Eulerian spelling of length G; this is the spelling correspondence already
used in the structural theory of the paper. Loops are allowed.

Write epsilon=a/b in lowest terms, H=(3b)^L and M[y,x]=H K^(L)(x,y).
In particular M[y,x]=(3(b-a))^(L-d) a^d, where d is Hamming distance,
with the ordinary 0^0=1 convention for empty factors. M is a fixed
nonnegative integer matrix with column sums H. For a candidate, let z=M c.
The probability of y is z_y/(HG). If m_y is the observed read histogram,
the exact multiset likelihood has a candidate-independent factor; its
ranking is exactly that of

    product_{y:m_y>0} z_y^m_y.

For n=0 all likelihoods equal one. For the singular rate they all coincide.
The implementation returns A^G in either case. Otherwise scan the reads
and count m in O(n) word operations (L is fixed).

A support E is the subset of edges with positive count. For each possible
E, restrict c_e>=1 on E and c_e=0 elsewhere; require balance and total G.
The support is now fixed. For each observed y, either some M[y,x]>0 on E
and z_y is positive for every feasible c, or z_y=0 for every feasible c.
Discard zero-score supports if a positive score exists; if all scores are
zero return any genome. This handles epsilon=0 and epsilon=1 without
taking a logarithm at zero.

On a positive-score support, minimize

    F(c,z) = -sum_{y:m_y>0} m_y log z_y

subject to the fixed-matrix linear integer equalities

    incidence_E c = 0,  sum c = G,  z = M_E c,

and box bounds 1<=c_e<=G, 0<=z_y<=HG, strengthened to z_y>=1 for
observed y. This is a separable convex function of (c,z); it is constant
in c and convex in each z_y. Terms with m_y=0 are omitted even at z_y=0.
Connectivity is not a nonlinear constraint inside this program, because
each support was selected to admit a closed walk.

### 2.2. Linear-time feasible seeds (no integer-programming solver)

The code does not call a separate feasibility oracle. Build a layered
closed-walk dynamic program with a state (s,u,E), where s is the starting
vertex, u the current vertex, and E the set of traversed edges. Initially
there is one state (s,s,empty) for each s, with count vector zero. At each
of G steps extend the state along an outgoing edge, update its support
mask and increment the representative count of that edge. Keep one
representative for each state in the new layer.

Inductively, the reachable states are precisely those achieved by walks
of the current length. Discarding other representatives is safe because
future reachability depends only on (s,u,E), not on the already accumulated
multiplicities. After G layers, the states with u=s are exactly the
realizable supports, and their representatives are feasible starting
spectra. Every circular word is a closed walk and every such walk spells
a circular word. Thus no feasible support is lost.

The number of states is at most v^2 2^k, with four transitions each.
Each representative has k counters. With fixed L, each layer costs a
constant number of word operations, so this stage is O(G). Deterministic
array indexing may be used instead of the reference implementation's
dictionary, which is only a convenient sparse representation.

### 2.3. An explicit bounded integer-move algorithm

We give the details rather than invoke a black-box nonlinear integer
optimizer. They adapt the usual Graver augmentation technique
([Hemmecke, Onn and Weismantel, 2011](https://arxiv.org/abs/0710.3003)).

For the fixed equality matrix A on d=|E|+k coordinates, let a *conformal*
vector g to h mean that each coordinate has the same weak sign and
|g_i|<=|h_i|. A Graver vector is a nonzero integer-kernel vector minimal
under this order. Every nonzero integer-kernel h has a conformal
decomposition into such vectors: if h is not minimal, subtract a strictly
smaller nonzero conformal integer-kernel vector; repeat by induction on
the integer L1 norm. All terms lie in the same orthant as h. Combine
repeated directions into a positive integer multiple of each distinct
direction. The number of distinct directions is a constant, depending
only on A.

Here is an explicit, generous coordinate bound, so the algorithm can
enumerate a superset without computing a minimal Graver basis. Let
Delta=max(1,max absolute coefficient of A), and set B=d*d!*Delta^d.
For a fixed orthant, flip signs so that the cone of kernel vectors is
nonnegative. Its primitive integral extreme rays have coordinates at
most d!*Delta^d: an extreme ray with support size s has a
one-dimensional restricted nullspace (otherwise a perturbation of both
signs on its positive support splits it); signed (s-1)-minors of a
full-rank (s-1)-row submatrix give a generator. The determinant expansion
bounds each minor, and division by the gcd only decreases coordinates.
The cone is generated by its extreme rays (intersect with sum x_i=1
to obtain a bounded polytope); each vector is a nonnegative combination
of at most d rays by conic Caratheodory, or by eliminating linear
dependencies among the rays. If a conformal-minimal integer vector is
not itself a primitive ray, every coefficient of such a combination
is less than one: subtracting a ray whose coefficient is at least
one would give a smaller nonzero conformal integer-kernel vector.
Hence each coordinate is bounded by B. This proves finiteness and
the explicit bound used in the implementation without needing an
effective Graver basis library.

Enumerate every nonzero integer direction (dc,dz) in the kernel with
absolute coordinates <=B. Since dz=M_E dc, only the dc coordinates
need enumeration. The code additionally discards directions with
sum(dc positive parts)>G-|E| or sum(dc negative parts)>G-|E|;
these cannot take a unit feasible step because every active count
has at least one copy. These restrictions retain every direction
that occurs in a conformal decomposition of the displacement from a
feasible point to an optimum. The enumeration count is bounded by a
constant independent of n,G, even if the constant is enormous.

From a feasible point x=(c,z), for each retained direction g find the
best feasible positive-integer step t along x+t g, allowing t=0.
The feasible integer steps form an interval [0,T]. T is obtained
from the lower bounds on c (balance and total are automatic; z=M c
and support positivity enforce the z bounds). The function F on this
interval is convex, so its discrete first differences are
nondecreasing. Binary search with exact adjacent-score comparisons
finds a minimizer in O(log(G+1)) comparisons. Pick the best improvement
over all directions; if none exists stop. Every retained step remains
in the same feasible support.

**Correctness and progress.** Let x* be an optimum in this support.
Write x*-x as a conformal sum of t_j g_j, using distinct Graver
directions, at most N (a fixed bound on the number of directions).
Each x+t_j g_j is feasible because its coordinates lie between x
and x*. For a separable convex function and same-sign coordinate
increments, the change under their sum is at least the sum of the
individual changes measured from the same base point. This follows
from nondecreasing secant slopes in each coordinate. Thus

    F(x*)-F(x) >= sum_j (F(x+t_j g_j)-F(x)).

If the gap E_gap=F(x)-F(x*) is positive, at least one step improves
by E_gap/N or more. The chosen best step does at least as well,
and reduces the gap to at most (1-1/N)E_gap. In particular, absence
of an improving step certifies optimality. If there are no nonzero
directions then every feasible point is already the same optimum.
The code stops only on exact comparisons.

### 2.4. Exact arithmetic and the number of augmentations

A subtlety is that a polynomial iteration bound for integer-valued
objectives cannot simply be applied to real log-likelihoods. We use
a quantitative lower bound on nonzero log differences.

For two positive-score candidates, F(x)-F(x') is a linear form of
at most 2k logarithms of positive integers <=HG, with integer
coefficients of absolute value <=n. Discard terms with coefficient
zero or base one. The Baker--Wuestholz theorem, in the positive
integer specialization stated by
[Etessami, Stewart and Yannakakis (2014), section 3](https://arxiv.org/abs/1304.5429),
gives for any nonzero difference a lower bound of the form

    |F(x)-F(x')| >= exp(-C_k (1+log(HG))^(2k) (1+log(n+1))).

The constant is independent of n and G. This is unconditional; no
ABC or P vs NP assumption is used. The largest possible initial
gap is at most n log(HG). Geometric improvement until the gap is
strictly less than the positive lower bound therefore requires only
poly(log(n+1)+log(G+1)) iterations (with fixed k,H). At that point
it must be exactly zero. The case N=1 reaches the optimum in one
step.

The same logarithm bound also justifies exact, polynomial-bit-time
comparisons. The reference code implements them rather than assuming
a unit-cost real-log oracle:

- To decide equality of two products of powers, collect bases and
  signed exponents. Whenever two distinct active bases share a gcd
  d>1, replace them by d and their quotients, combining exponent
  coefficients and removing bases 1 and coefficients 0. The product
  of the distinct active bases drops by at least a factor d. Thus
  there are O(log of the initial product) splits. If no bases remain
  the ratio is one. Otherwise the remaining bases are pairwise
  coprime, so a nonzero exponent cannot cancel and the ratio is
  different from one. This avoids integer factorization.
- For nonzero log differences, enclose log(a) with rational
  intervals. Write a=2^h u, 1<=u<2. The expansion
  log u=2 sum_{j>=0} t^(2j+1)/(2j+1), t=(u-1)/(u+1)<=1/3,
  truncated to p terms, has nonnegative remainder at most 9^(-p).
  Apply the same formula to log 2, t=1/3. The interval width for
  log a is at most (h+1)9^(-p). Add intervals with appropriate
  signs for the original fixed number of bases and double p until
  the resulting interval excludes zero. The cited lower bound
  implies a polynomial precision p and hence polynomial bit cost
  in the binary lengths of n and G. All calculations are rational.
  Small products may be expanded directly only under a fixed
  bit-size cap.

Consequently direction enumeration (a constant), best-step line searches,
the number of augmentations, and the final comparisons across the constant
number of supports cost poly(log(n+1)+log(G+1)) bit operations. The initial
histogram and seed construction cost O(n+G) word operations. A linear
Hierholzer traversal spells an optimum, costing O(G).
The polylogarithmic term is O(n+G) for fixed parameters (with a potentially
huge constant). Thus total runtime is O(n+G), not merely polynomial.
This statement is about the exact algorithm, not a numerical relaxation.
It permits any maximizing genome and does not require uniqueness.

### 2.5. Explicit parameter dependence (secondary FPT result)

The previous linear-in-n+G statement is a fixed-parameter bound, not
uniform input-linear complexity. An explicit generous upper bound is

    2^{O_b(L 16^L)} (n L + G + 1),

where e=a/b is fixed and the subscript allows the constant to depend
on its fixed rational representation. In particular the exact optimizer
is fixed-parameter tractable in L (equivalently k=4^L); no exponent on
the explicit input size depends on L. This bound is deliberately loose.

To see it, write k=4^L, d<=2k, log H=O_b(L). The integer direction
bound satisfies log B=O_b(k log k). The number of enumerated directions
is at most (2B+1)^k=exp(O_b(k^2 log k)); testing each uses polynomially
many bit operations in k, log B, log H and the input counter lengths.
The number of supports and the closed-walk DP state count are bounded
by exp(O(k)) times a polynomial in k. Its G layers cost G exp(O_b(k log k))
word operations, even if the implementation uses linear scans over the
parameter-sized state arrays rather than constant-time hashing.

For the comparison and gap bound, set X=log(nL+G+2). The explicit
Baker--Wuestholz constant in the cited integer specialization has
log C_t=O(t log t), where t<=2k is the number of log terms.
Since log(HG)=O_b(L+X), the required rational-log precision p is bounded
by exp(O_b(k log k)) (1+X)^{O(k)}. The rational series implementation
uses a polynomial number of bit operations in p, k and the base and
coefficient bit lengths, with an absolute polynomial degree. For
example, each term's denominator has O(p log(HG)+log p) bits and the
product of all p denominators has O(p^2 log(HG)+p log p) bits, enough
to bound the sizes even without cancellation. The gcd splitting stage
takes O(k log(HG)) splits, with exponent bit lengths growing at most
linearly in the split count. The gap reduction gives at most the
number of directions times a polynomial in the same precision and
logarithmic input lengths many augmentations. Each iteration uses
all retained directions and logarithmically many comparisons per
direction. Therefore total optimization overhead is bounded by

    exp(O_b(k^2 log k)) (1+X)^{O(k)}.

For an exponent t=O(k), the elementary inequality
(1+X)^t <= exp(O(t log(t+1))) exp(X) for X>=0 absorbs this last
polylogarithmic term into the parameter factor times nL+G+2.
Include the input scan, the seed DP, and the explicit Eulerian output.
This gives the displayed FPT bound. The constant is double-exponential
in L, not a claim of practical efficiency. Ordinary counters fit
input-size words; any parameter-dependent indexing or arithmetic
overhead can be paid out of the displayed parameter factor. The proof
does not treat arbitrary real logarithm comparisons as unit-cost.

### 2.6. Matching worst-case runtime lower bound

Explicit output gives Omega(G). The input-inspection lower bound below
is for deterministic exact algorithms on valid explicit inputs and
sufficiently large G; inspection of a read means accessing any part of
that read. It is not a claim that all algorithms must inspect every
read on every sample.

At epsilon=0, consider n copies of A^L. Every maximizer is A^G.
If the algorithm leaves any read uninspected, replace it by A^(L-1)C.
For G>=L+1 the altered sample is feasible (A^(G-1)C contains both
read types) but A^G has zero likelihood. For n=1 the changed read is
feasible as well. Thus on the all-A input an exact algorithm must
inspect all n reads. This argument also works under a promised-feasible
input contract.

For 0<epsilon<1, epsilon!=3/4, put u=max(1-epsilon,epsilon/3),
v0=min(1-epsilon,epsilon/3)>0. For any candidate D, some homogeneous
read y=a^L has q_D(y)<=(1-eta)u^L for eta=(1-v0/u)/4>0. If the
diagonal is the larger channel probability, choose a base a with
frequency <=1/4; otherwise choose one with frequency >=1/4.
At least 1/4 of the windows have a first base giving the smaller
factor, which proves the bound. There is a homogeneous genome D'
with q_D'(y)=u^L. All read probabilities of every candidate lie
in [v0^L,u^L]. For any transcript of t inspected reads, the ratio
of D' to D on these reads is at least (v0/u)^(Lt); filling all
uninspected positions with y gives a ratio at least

    (v0/u)^(Lt) (1-eta)^(-(n-t)).

For t less than a fixed positive fraction of n this exceeds one.
Thus an exact deterministic algorithm cannot terminate after
inspecting fewer than that fraction: its output would be wrong
on some completion of its transcript. All such inputs are feasible
under interior noise.

At epsilon=1, use an adversary that returns A^L on inspected reads.
Choose a frequent base a of D (frequency >=1/4); then
q_D(a^L)<=(3/4)*(1/3)^L. Let D' consist of two long constant runs
of different bases neither of which is a. This gives
q_D'(a^L)=(1/3)^L. At least one run is not A, so for G>=4L,
q_D'(A^L)>=(1/4)*(1/3)^L. If D has zero probability on an observed
read while D' has positive probability, D' already wins. Otherwise
the ratio on a completion with all remaining reads a^L is at least
(1/4)^t (4/3)^(n-t), greater than one for t below a fixed
positive fraction of n. The completion is feasible under D'.
This proves Omega(n) also at the forced-substitution endpoint.
At the singular rate all candidates tie, so the exact optimization
problem only needs the Omega(G) output. For very small fixed G
some other special cases can also skip input; the worst-case
asymptotic statement above explicitly assumes G>=4L.

## 3. Algorithm B: direct linear-time spectrum reconstruction

At an informative rate let lambda=1-4epsilon/3. For each clean word x
define the signed statistic

    B_x(y) = product_i (1_{y_i=x_i} - epsilon/3).

Its range lies in [-epsilon/3,1-epsilon/3] (L>0), hence has width
at most one. The already proved inverse-channel identity gives

    E_{Y~q_S}[B_x(Y)] = lambda^L c_S(x)/G.

See [NoisyRecovery.lean](../AssemblyP1/NoisyRecovery.lean),
reconstruct_coordinate and inverseRead_range. This identity is valid
also when lambda<0.

For n>=1, compute the empirical mean of B_x from the observed
histogram, multiply by G/lambda^L, and round to the nearest
integer (ties toward the larger integer). In terms of epsilon=a/b
the estimate is exactly

    G * sum_y m_y (3b-a)^(L-d_H(x,y)) (-a)^d_H(x,y)
      / [n (3b-4a)^L].

The code uses signed integer arithmetic and exact floor rounding,
not floating-point inversion. Check the candidate spectrum for
nonnegativity, total G, balance and connected support. If it passes,
return a spelling using Hierholzer. Otherwise return A^G. Empty
observations or a singular channel also return A^G. This defines
a deterministic algorithm for every valid input, not just on
high-probability events.

For fixed L and rational rate the histogram scan is O(n);
the arithmetic is on a fixed number of integers of O(log(n+G+1))
bits (the coefficients depend only on L and epsilon). The remaining
graph check/traversal is O(G); total time O(n+G) in the word-RAM model.

### 3.1. Exponential finite-sample bound

If every real-valued coordinate estimate differs from the true integer
count by strictly less than 1/2, rounding recovers all counts. They
are then valid, and for a singleton spectrum fibre every spelling
is the truth modulo rotation. Hoeffding's inequality applied to B_x,
whose range has width <=1, gives for each x

    P(|estimated c_x - c_S(x)| >= 1/2)
      <= 2 exp(-n lambda^(2L)/(2G^2)).

Indeed this event requires a deviation of the sample mean of B_x by
at least |lambda|^L/(2G). Union bound over k possible x gives

    P(wrong genome) <= min(1, 2k exp(-n lambda^(2L)/(2G^2))).

The bound counts equality at the rounding boundary as a potential
failure, so the deterministic tie convention cannot invalidate it.
This proves consistency and exponential recovery under precisely the
same clean structural criterion as ML whenever the channel is informative.
It is an upper bound, not the exact error probability.

## 4. Minimax sample-complexity order

Let I_{G,L} denote the length-G rotation classes with singleton
clean spectrum fibre. The risk of an estimator at truth S is the
probability that its output is not a rotation of S (if randomized,
also average over the algorithm's randomness). Define the optimal
sample size as the least n for which some estimator has maximum
risk <=delta over I_{G,L}. The exact ML rule and the direct rule
are considered with fixed deterministic tie-breaking, no knowledge
of which truth was selected.

### 4.1. Upper bound for the direct rule

Section 3 gives sufficiency of

    n >= (2G^2/|lambda|^(2L)) log(2k/delta).

For fixed L and informative rate and 0<delta<=1/8, this is
O(G^2 log(1/delta)).

### 4.2. Matching upper bound for ML

The previous 4^G prefactor overcounted distinct spectra. For a
singleton truth, group alternatives by the integer distance
r=||c_D-c_S||_infinity>=1. The already proved coordinate-gap
Hellinger inequality in NoisyRecovery.lean gives

    1-rho(q_S,q_D) >= lambda^(2L) r^2/(2G^2).

This uses one coordinate achieving r; the normalized clean
probability gap is r/G. The square-root likelihood-ratio bound
then gives a wrong tie-or-win probability at most exp(-t r^2),
where t=n lambda^(2L)/(2G^2). All candidates with the same
spectrum have the same likelihood, so we only need one event
per distinct spectrum. The number of integer vectors at distance
r is at most (2r+1)^k (we may ignore feasibility for counting).
Consequently for t>=1,

    P(any wrong class ties or wins)
      <= sum_{r>=1}(2r+1)^k exp(-t r^2)
      <= C_k exp(-t),

where C_k=sum_{r>=1}(2r+1)^k exp(-(r^2-1)) is finite and depends
only on k. The sum converges since the Gaussian tail dominates
every fixed polynomial. It follows that n >=
(2G^2/|lambda|^(2L)) max(1,log(C_k/delta)) suffices. This
also bounds the actual wrong-output probability of any ML tie rule.

### 4.3. Lower bound for every estimator, clean or noisy

Assume G>=4L and put m=floor(G/2). Consider

    S=A^m C^(G-m),   D=A^(m+1) C^(G-m-1).

Both are identifiable at read length L. To see this, their
2-mer counts (obtained as the first-two-position marginal of
the L-mer counts) have exactly one AC and one CA and no other
nonconstant pair. The single A-run and C-run and their lengths
are forced by these counts and the single-base marginal.
Any equal-spectrum genome is therefore a rotation of the
corresponding two-run genome. The two genomes are nonrotational
because their base counts differ.

Both run lengths are at least L. Each word crossing either
boundary has multiplicity one, and the only different counts
are those of A^L and C^L, which differ by one in opposite
directions. In D, both constant-word counts are at least G/4
(the C-count is ceil(G/2)-L, the A-count is floor(G/2)+2-L).
Thus for clean laws P,Q, their supports coincide and

    chi^2(P||Q) = sum_{x:Q(x)>0} (P(x)-Q(x))^2/Q(x) <= 8/G^2.

The affinity deficit is at most half this quantity:
1-rho(P,Q)=(1/2)sum (sqrt(P)-sqrt(Q))^2
<= (1/2)sum (P-Q)^2/Q. A common stochastic observation channel
cannot reduce affinity: for each output, Cauchy--Schwarz gives
sqrt((sum_x P(x) K(x,y))(sum_x Q(x) K(x,y)))
>= sum_x sqrt(P(x)Q(x)) K(x,y), and summing over y proves
the assertion. Hence at every rate, including endpoints,
rho(q_S,q_D)>=1-4/G^2.

For any two distributions with affinity rho, total variation
TV <= sqrt(1-rho^2), by Cauchy--Schwarz applied to differences
and sums of square roots. Affinity of iid product laws is rho^n.
For any (even randomized) estimator, its two errors on S,D
sum to at least 1-TV: turn the output into a binary test by
declaring S precisely on outputs rotating to S, and use the
standard testing inequality. Therefore the larger error is
at least

    (1-sqrt(1-rho^(2n)))/2 >= rho^(2n)/4
      >= (1/4) exp(-16 n/G^2).

The last inequality uses log(1-x)>=-2x for x<=1/2 and G>=8.
If both errors are <=delta, necessarily

    n >= (G^2/16) log(1/(4 delta)).

For delta<=1/8, log(1/(4delta)) is at least a fixed positive
multiple of log(1/delta). This proves the claimed lower bound
for the minimax problem and every algorithm, without needing a
complexity assumption or an external binary-testing theorem.
Together with the upper bounds, both algorithms are
minimax-rate optimal in sample complexity. The constants
here are not asserted sharp and the bound is not uniform as
epsilon approaches 3/4.

### 4.4. Scope of "statistically optimal"

The exact ML algorithm inherits exact ML's statistical behavior
for its specified tie rule. Under a uniform prior on rotation
classes and zero-one loss, this is Bayes-optimal at every n,
as in the existing paper. The direct estimator matches the
identifiability criterion, exponential consistency and minimax
sample-complexity order, not necessarily exact Bayes risk or the
sharp pair-specific error exponent. We do not claim a
statistical-computational separation or a practical fast algorithm
uniformly in L. In particular the previous NP-hardness result
allows L to vary and does not contradict the present fixed-L theorem.

## 5. Reproduction and limitations

Example invocations (one oriented read per line):

    printf 'AA\nAC\nCC\nCA\n' | python3 algorithms/fixed_length.py exact 4 2
    printf 'AA\nAC\nCC\nCA\n' | python3 algorithms/fixed_length.py direct 4 2
    printf 'AA\nAC\nCC\nCA\n' | python3 algorithms/fixed_length.py exact 4 2 --error-rate 0.003

Run:

    PYTHONDONTWRITEBYTECODE=1 python3 scripts/verify_fixed_length_algorithms.py

The verifier independently enumerates all circular DNA words (up to
rotation) on small instances, checks exact ML scores using integer
products, confirms spectrum spelling and feasible supports, checks
the inverse statistic at several rates, tests exact comparisons
against expanded products and large-exponent fixtures, and checks
the two-run lower-bound family. The exact method's fixed state and
direction sets are enormous: for large practical L it is not
competitive. The proof's O(n+G) is a fixed-parameter asymptotic
classification, not a wall-clock performance promise. The Python
reference uses arbitrary precision arithmetic; the runtime statement
is for the word-RAM implementation of its algorithm and the explicit
polylogarithmic bit-complexity argument for the optimization core.

References:
- Hoeffding, *Probability inequalities for sums of bounded random
  variables* (1963), https://doi.org/10.1080/01621459.1963.10500830.
- Hemmecke, Onn and Weismantel, *A polynomial oracle-time algorithm
  for convex integer minimization* (2011), https://arxiv.org/abs/0710.3003.
- Etessami, Stewart and Yannakakis, *A note on the complexity of
  comparing succinctly represented integers, with an application
  to maximum probability parsing* (2014), https://arxiv.org/abs/1304.5429.
  In particular, the positive-integer Baker--Wuestholz logarithm bound
  and fixed-number-of-factors comparison proposition in Section 3.
- Existing AssemblyP1 structural, exact-likelihood and noisy-read
  proofs: KnownLengthIdentifiability.lean, NoisyReadModel.lean,
  NoisyRecovery.lean, FiniteReadRecovery.lean, and
  FiniteCategoricalHoeffding.lean.

The note is intentionally separate from the paper. No changes to the
abstract, the three principal noisy-read theorems, or main-text section
structure are proposed here.
