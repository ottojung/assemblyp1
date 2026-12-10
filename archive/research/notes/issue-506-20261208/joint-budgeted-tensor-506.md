# Budgeted dense-tensor noisy assembly with a uniform input-linear bound

Issue #506, round 16, 2026-12-08 UTC. Analytical proof candidate for
the new owner goal, not yet independently audited or Lean checked.
Common read length L is a complexity parameter. This is an intermediate
uniform-runtime result with an explicit sample upper bound, NOT a
uniform constant-factor comparison with unrestricted minimax.

## Statement

Fix rational informative substitution noise epsilon in (0,1] except 3/4.
Let lambda = 1-4 epsilon/3, D=4^L, and let t be the integer confidence
exponent, delta=2^-t, t>=3. There is a deterministic length-blind estimator
using O_epsilon(nL+L) word operations on all inputs (word size a sufficiently
large channel-dependent multiple of log(nL+L+2)). It reconstructs every
primitive singleton-spectrum circular genome of length G>=L>=2 with
failure probability at most delta if

    n >= C_epsilon t [G^4 |lambda|^(-2L)
                       + 4^L G (1+log_2(G+1)/L)].                 (1)

The evaluation ceiling B may replace G in (1) since the bound increases
in G. The estimator receives neither. It retains fixed-L constant-factor
statistical competitiveness by the existing fixed-L lower bounds,
while eliminating the hidden L-dependent runtime constant. For
|lambda|<=1/2 the second term is always absorbed in the first, giving

    n >= C_epsilon G^4 |lambda|^(-2L) log(1/delta).               (2)

More generally (2) holds when
(4 lambda^2)^L (1+log_2(G+1)/L) <= G^3.

The sample factor |lambda|^(-2L) is not known to be necessary. In
particular (1) is not a resolution of the main joint statistical goal.
The estimator is a separate construction; the sharp fixed-L asymptotic
constant of the older unsplit selector is not claimed here.

## Algorithm and runtime guard

Assume the read tuple is explicit, with n known from its length; if n=0
return A^L, and if n<4 or t>n return a bounded fallback of length L.
For non-dyadic confidence use its ceiling binary exponent, with bounded
encoding as specified in joint-input-linear-goal-506.md. Account for the
cost of reading a different confidence representation separately.

Compute D=4^L by bounded multiplication, stopping as soon as D>n.
If that occurs return fallback WITHOUT allocating a dense table. Otherwise
L<=log_4 n. Form two D-entry histograms, one from the first floor(n/2)
reads and one from the remainder. Encode each read as a base-four integer
in O(L) word operations, and check its alphabet. Let p_hat be the exact
inverse-channel estimate from the first histogram. Apply the fixed 4 by 4
inverse matrix in each coordinate successively, using O(LD) word operations,
not a dense D by D matrix. In detail, write its entries as a fixed integer
matrix M divided by b>0; after j tensor stages maintain the integer vector
with common denominator n1*b^j. Numerators are bounded in absolute value
by n1 times a fixed constant to power j. Because D<=n, their bit lengths
are O_epsilon(log(n+2)); all signed exact operations use bounded words.

Let

    u = |lambda|^(-L) * dyadic_upper_sqrt((t+2L+5)/n1).

Use exact rational comparisons and a dyadic upper square root within a
factor two. It can be computed in O_epsilon(log(n+2)) word operations;
its exponent and all intermediate products fit O_epsilon(log(n+2)) bits.
Set E={w:p_hat(w)>2u}. If empty, fallback. Let m=min_{w in E}p_hat(w).
Enumerate integer lengths in [L,n] intersected with [0.9/m,1.1/m].
Let M_count be the number of lengths in this interval (zero means fallback).
Before enumerating, check the work guard

    D * M_count * (L+ceil(log_2(n+2))) <= nL.                     (3)

All guard computations can be done with saturating bounded products.
Endpoints are clipped to [L,n] before computing the interval size.
If (3) fails, return fallback.

For every retained length h, round h*p_hat(w) to the nearest integer on E,
and set other coordinates to zero. Retain only vectors satisfying:

* all counts on E positive, minimum positive count exactly one;
* sum of counts exactly h;
* the positive de Bruijn graph is balanced and weakly connected.

There is no need to test whether a wrong candidate has singleton fibre,
nor to compute factorials, BEST weights, or compressed cactus membership.
For a fixed proposed length there is at most one rounded candidate.
Balance and connectivity guarantee an Eulerian spelling, and a count-one
type guarantees primitivity (a nontrivial power would repeat every type).
The truth's singleton promise suffices at the correct rounded spectrum.

Compute its exact noisy probability vector by forward tensor application
to integer counts, using O(LD) operations and one common positive denominator
h*(3b_epsilon)^L. Score on the independent second histogram using fixed-point
logarithms with total additive score error at most 1/8. A positive observed
count at zero candidate probability gives score minus infinity. Select a
maximizer of the approximated score and spell only the chosen vector by
Hierholzer. If none exists, return fallback.

An explicit implementation of the graph check uses integer codes: edge i
has tail floor(i/4), head i mod (D/4). Balance and weak connectivity require
O(D) work (or precompute endpoints); use arrays of bounded-word counts,
adjacency and visitation flags. Graph generation does not copy L-letter
labels. The Eulerian walk outputs one letter per traversed edge, taking
O(D+h) time; h<=n. All word-sized score comparisons may be performed using
a shared dyadic scale. A positive integer numerator and denominator have
O_epsilon(log n) bits; range reduce to [1,2], then use the atanh series
with O_epsilon(log(n+2)) terms and fixed-point outward rounding. With
O_epsilon(log(n+2)) fractional bits, truncation and rounding errors are
O(1/n^2) per logarithm; the total weighted error is at most 1/8 by choosing
the constant in the scale sufficiently large. Zero likelihoods are handled
exactly. See the existing fixed-L logarithm certificate for details of
the same approximation. No unit-cost unbounded integers or real operations.

Thus preprocessing costs O(nL+LD), each candidate costs
O_epsilon(D(L+log(n+2))), the guard pays for all candidates, and output
costs O(n+L). Space is O(n+L) words if input is accessible separately;
the dense tables and one best vector occupy O(D), output O(n+L).
The explicit-read input itself occupies O(nL). This is a worst-case
runtime guarantee even for undersampled or adversarial inputs.

## Statistical proof

Write p for the clean law, q for its noisy transform. Let n1=floor(n/2).
The inverse-coordinate statistic from NoisyRecovery.lean has expectation
lambda^L p(w) and range of width one. Therefore Hoeffding and a union bound
give

    P(||p_hat-p||_infinity>u)
        <= 2 D exp(-2 n1 |lambda|^(2L) u^2) <= delta/4.

This uses signed inverse statistics, and is valid for negative lambda
and the exclusion endpoint epsilon=1. The stated dyadic upper radius
suffices since ln D = L ln 4 and t is a binary confidence exponent.

Under (1), for a sufficiently large constant, u<=1/(100G): it suffices
that n1 >= 40000 G^2 |lambda|^(-2L)(t+2L+5), paid by the first term
since G>=L>=2 and t>=3. Let F be the good first-block event. The count-one
theorem implies the smallest positive coordinate of p is 1/G. On F
the threshold selects its exact support, and m is within 1/(100G)
of 1/G. In particular G is in the interval and every candidate has
length h<=1.1G/0.99<2G. At G the coordinate rounding is exact, so the
truth is retained.

The work guard cannot reject on F in the sufficient sample regime.
Set A=G^4 |lambda|^(-2L), J=D G(1+log_2(G+1)/L), n0=C t(A+J).
Then n0>=D and n0>=2G. The number of lengths is <=2G. Also

    log_2(n0+2) <= C'_epsilon (L+log_2(G+1))
                           + log_2(t+1)+log_2(C+1)+O(1).

The J term pays for 2DG(L+log_2(n0+2)) because t>=3,
log_2(t+1)<=t, and C dominates log_2(C+1).
Since n/(L+ceil(log_2(n+2))) is increasing up to a fixed factor
(use the continuous log and double the constant), (3) holds for all
n>=n0. The preliminary guards also pass. No test uses G or B.

Conditional on the first block on F, all candidate laws are fixed and
the second block remains independent. Let h differ from G and let
Delta=|h-G|. The candidate clean law p_h has precisely the same positive
support as p and minimum positive mass 1/h, since min positive count=1.
Comparison of minima on the common support gives

    ||p-p_h||_infinity >= |1/G-1/h| = Delta/(Gh).

The minimizing coordinates need not coincide. The checked inverse-statistic
Hellinger inequality in NoisyRecovery.coordinate_gap_bound then gives,
for noisy candidate q_h,

    H^2(q,q_h) >= |lambda|^(2L) Delta^2/(2 G^2 h^2)
                >= |lambda|^(2L) Delta^2/(8 G^4).

Here H^2=1-sum sqrt(q q_h). The square-root likelihood ratio bound holds
including zeros, since under q the likelihood denominator is positive
almost surely. An approximate-score wrong winner must satisfy
L_h/L_true >= exp(-1/4). Thus conditional probability of this event
is <= exp(1/8) exp(-n2 H^2). There are at most two candidate lengths
at each positive Delta, so

    P(wrong length | first block on F)
        <= 2 exp(1/8) sum_{j>=1} exp(-n2 |lambda|^(2L) j^2/(8 G^4))
        <= delta/2

for a sufficiently large constant in (1). Use j^2>=j and sum the
geometric series. The correct length has exactly one candidate count
vector, namely the truth's; all its spellings are rotations by promise.
The error is bounded by P(F^c)+delta/2<=delta. This proof eliminates
the 4^L factor in the previous full-empirical-divergence finite-sample
risk bound; it is not a claim that the input-linear algorithm achieves
the unknown uniform noisy minimax rate.

## Scope and next steps

At each fixed L, the sample order is B^4 log(1/delta), even at epsilon=1,
and the previous lower bounds establish fixed-L competitiveness.
The algorithm now has genuinely uniform runtime; fixed-L constants
remain only in the statistical comparison. It does not rely on a
fixed-L array allocation when D exceeds n, and does not solve the
short-sample long-read regime. Sparse candidate construction and
statistically efficient selection are the critical remaining problems.

## Exact bounded reference verification

The companion script verify_506_joint_budgeted_tensor.py passes 60
integer forward tensor / inverse comparisons against the independent
dense reference, and 85 primitive singleton population-histogram
reconstruction cases, for L=2,3,4 and epsilon=0.1,0.5,0.7,0.9,1.
It also verifies that long reads with insufficient n do not allocate
a dense table. These checks are not a Monte Carlo risk certificate
or a formal verification of the bounded-word complexity.

## Variance refinement: a smaller exponential base

A stronger analytical version of (1) replaces |lambda|^(-2L) by V^L,
where

    V = max(1+epsilon(1-epsilon)/lambda^2,
            (epsilon/3)(1-epsilon/3)/lambda^2).

In particular V=2 at epsilon=1, versus |lambda|^-2=9; at epsilon=1/2
V=13/4, versus 9. V<=|lambda|^-2 because the unnormalized
inverse statistic has absolute value at most one. V>=1.
The updated sufficient sample bound is

    n >= C_epsilon t [G^4 V^L
                       + 4^L G (1+log_2(G+1)/L)].             (4)

The 4^L term remains: the claim is not that exclusion noise has
uniform sample upper O(G^4 2^L t) on every parameter pair. For example,
(4) reduces to that bound if 2^L(1+log_2(G+1)/L)<=G^3.
If V>=4 the dense runtime term is always absorbed.

### Checked second-moment separation

For a fixed clean coordinate x, put f_x(y)=inverseRead(epsilon,y,x)/
lambda^L, so E_q f_x=p(x). The conditional second moment of the
single-base normalized inverse statistic is v=1+epsilon(1-epsilon)/
lambda^2 when the latent letter equals x and u=(epsilon/3)(1-epsilon/3)/
lambda^2 otherwise. Independent substitutions give E_q f_x^2<=V^L
for every latent law. For any two noisy laws q,q',

    (E_q f_x-E_q' f_x)^2
      <= [sum (sqrt(q)-sqrt(q'))^2] *
         [sum f_x^2 (sqrt(q)+sqrt(q'))^2]
      <= 4 H^2(q,q') [E_q f_x^2+E_q' f_x^2]
      <= 8 V^L H^2(q,q').

This is Cauchy-Schwarz and (a+b)^2<=2(a^2+b^2), including
probability zeros. JointNoisySecondMoment.lean checks the conditional
factorization, marginal second-moment bound, general statistic
Hellinger inequality and normalized coordinate separation; the
direct Lean check passes with only propext, Classical.choice and
Quot.sound. This lemma is uniform in L, not a fixed-L theorem.

The same-support minimum-probability argument now yields
H^2(q,q_h)>=Delta^2/(32 V^L G^4), for h<=2G. The independent
second-block likelihood selector requires only C G^4 V^L t reads.

### Blockwise tensor inverse estimates

Use k odd, k=2(t+2L+5)+1, and split the first n1 reads into k
independent equal blocks of size m=floor(n1/k), discarding trailing
reads. Guard kD<=n and n1>=2k before allocating. Invert each block's
histogram by the same O(LD) tensor algorithm. At each coordinate take
the median of the k inverse estimates. They share the same denominator
m b^L, so deterministic linear-time integer median selection suffices
without a rational order oracle. Let u be four times a dyadic upper
square root of V^L/m.

Each block estimate has variance <=V^L/m and expectation p(x).
Chebyshev gives block failure probability <=1/16 for radius u.
A bad median requires at least half the blocks to be bad; independence
and the union bound over subsets give probability <=2^k*(1/16)^(k/2)
=2^-k. Across D=4^L coordinates this is <=delta/4. Under (4),
m>=C G^2 V^L for a sufficiently large absolute constant, because
k=O(t+L), G>=L>=2 and t>=3. Hence u<=1/(100G).
The old good-event proof then applies without requiring the
coordinatewise medians to sum to one.

The new preprocessing guard passes in the sufficient-sample regime:
kD=O((t+L)D)<=C t DG since G>=L. The J term pays this,
and the first term pays n1>=2k. All block histograms use O(kD)
space, tensor applications O(kDL) time and medians O(kD) time.
Under D<=n, the exact common denominators and numerators remain
bounded-word integers. The same candidate guard and output routine
preserve worst-case O_epsilon(nL+L) time. The logarithm of the
sufficient-sample threshold still has O_epsilon(L+log G+log(t+1))
size, so the previous guard argument remains valid.

The variance argument proves an intermediate uniform-runtime upper
bound. It does not show that V^L (or the dense table overhead) is
necessary, nor that the resulting sample factor is uniformly
competitive with the unrestricted minimax benchmark.

### Direct certified-length fast path

After support estimation, let m be the smallest estimated mass on E.
When m > u, intersect the reciprocal interval
[1/(m+u), 1/(m-u)] with the integer lengths [L,n].
If it contains exactly one integer h and h*u < 1/2, round h times
each estimated mass, validate the resulting spectrum (positive
minimum 1, total h, balanced and connected) and spell it directly.
Otherwise use the existing budgeted likelihood selector.

On the same good event used above, whenever u <= 1/(10G) the support
is exact and |m-1/G| <= u. Thus any direct accepted candidate has
h=G and exactly the true counts; in particular adding this path
does not worsen the previous sufficient-sample theorem. We do not
claim that this certificate guarantees success on arbitrary
undersampled input where E may omit true types.

Moreover, if u <= 1/(10G^2), then each endpoint of the reciprocal
interval differs from G by less than 1/2: each denominator differs
from 1/G by at most 2u <= 1/(5G^2), so inversion changes G by at
most (1/5)/(1-1/(5G)) < 1/2. The interval contains precisely G,
and G*u < 1/2. The median-block estimate achieves this stronger
accuracy at n >= C_epsilon (L+t) G^4 V^L. The only dense allocation
guard remaining on this path is k*4^L <= n, where k=O(L+t);
there is no candidate-scoring guard. Consequently the hybrid
also succeeds at
    n >= C_epsilon (L+t) [G^4 V^L + 4^L].
Taking the smaller of this sufficient bound and the prior
t [G^4 V^L + 4^L G (1+log_2(G+1)/L)] bound preserves the same
worst-case O_epsilon(nL+L) runtime. The fast path has O(D+h) work
and is checked before the scoring guard. This is not a claim of
uniform minimax sample competitiveness.
