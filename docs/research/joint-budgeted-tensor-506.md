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
