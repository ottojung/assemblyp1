# Exact fixed-L minimax asymptotics and a length-blind linear-time estimator

Issue #506, 2026-12-08 UTC, round 6. Analytical theorem candidate,
pending independent review and Lean verification. This is a sharp
leading-constant result for **fixed read length**, including the
maximal-substitution endpoint. It is not uniform in L and does not
solve the growing-L middle-noise problem. It uses the previously
derived singleton count-one, heavy-cycle and lap-edit structure.

## 1. Statement

Fix L>=2. Let C(B,L) be the primitive singleton-own-spectrum
rotation classes with L<=G<=B, as in #506. For a noise rate
epsilon let R^*_{B,L,epsilon}(n) be the unrestricted minimax
probability of incorrect reconstruction with n iid reads. The
comparator may know B; the algorithm constructed below does not.

For each fixed rational informative rate
\(0<\varepsilon\le1,\ \varepsilon\ne3/4\), define an explicit
positive rational constant \(I_{L,\varepsilon}\) by the finite
optimization in section 2. Then for every fixed real t>0,
\[
 \lim_{B\to\infty}R^*_{B,L,\varepsilon}(\lfloor t B^4\rfloor)
 =2\Phi(-\sqrt{t I_{L,\varepsilon}}/2),
 \tag{1}
\]
where Phi is the standard normal CDF. Consequently, for every
fixed 0<delta<1,
\[
 \lim_{B\to\infty}
 \frac{N^*(B,L,\varepsilon,\delta)}{B^4}
 =\frac{4[\Phi^{-1}(1-\delta/2)]^2}{I_{L,\varepsilon}} .
 \tag{2}
\]

In the clean model the corresponding exact limits are
\[
 \lim_{B\to\infty}R^*_{B,L,0}(\lfloor t B^3\rfloor)
 =2\Phi(-\sqrt{tL}/2),\qquad
 \lim_{B\to\infty}\frac{N^*(B,L,0,\delta)}{B^3}
 =\frac{4[\Phi^{-1}(1-\delta/2)]^2}{L}.
 \tag{3}
\]
The same length-blind deterministic estimator, given n,L and the
known rational noise rate (including zero), attains these risk
limits in input-linear time at every fixed L and epsilon.
It requires neither B nor G nor delta. Its constants and its
finite histogram dimension depend on L; no uniform-in-L
runtime or exact constant is claimed.

The proof explains why the factor 2 in the normal tail is necessary:
the hardest local alternatives form an integer lattice of periodic
lap edits, rather than merely a binary testing problem.

## 2. The finite noisy information optimization

Write D=4^L and let K be the D-by-D tensor substitution channel,
acting on row vectors. It is invertible at every informative
rate. For a valid primitive singleton integer count vector c
let g=sum c>=L. Call a nonzero nonnegative integer circulation
k a ray increment if it is supported on heavy directed cycles
of c (each positive edge count of c on those cycles is at least
two). Put Delta=sum k and
\[
 w=gk-\Delta c,\qquad u=(k/\Delta)K.
\]
Each increment is a sum of complete laps of vertex-disjoint
heavy cycles; adding it any number of times gives valid primitive
singleton counts, by the lap-edit bijection. In particular c+jk
has length g+jDelta for j>=0, and w is unchanged along the ray.
There is a count-one edge outside the increment, with w_e=-Delta.

Call the ray **eligible** if
\[
 \operatorname{supp}(cK)=\operatorname{supp}(kK).
\]
The inclusion from right to left is automatic; for positive-entry
channels equality is automatic too. At epsilon=1 it is substantive.
Set
\[
 I(c,k)=\sum_{y:u_y>0}\frac{(wK)_y^2}{u_y},
 \qquad
 I_{L,\varepsilon}=\min_{\text{eligible }(c,k)} I(c,k).
 \tag{4}
\]
All terms are exact rational numbers. An eligible ray has wK=0
outside supp u. For every such ray,
\(I(c,k)\ge\|wK\|_\infty^2\ge a_{L,\varepsilon}\|w\|_\infty^2\)
for a fixed positive rational lower constant, by invertibility
of K and u_y<=1. Thus I is bounded below away from zero, since
w has coordinate -Delta with Delta>=1.

The admissible family is nonempty. If epsilon<1 use the
one-defect circle A^(g-1)C with g>=L+2 and its all-A loop.
If epsilon=1 use the ternary de Bruijn Hamilton cycle on
(L-1)-mer vertices over A,C,G, with multiplicity two on each
cycle edge and a single light A^L loop. Its repeated cycle
is a heavy simple cycle, and k is one complete lap. As proved
in fixed-L-maximal-noise-506.md, its exclusion-channel law
has full support: for any observed y, choose a ternary
(L-2)-suffix avoiding the internal y letters; at least two
choices for the preceding letter avoid the first y letter,
and the Hamilton successor map is injective on those choices,
so at least one also avoids the final y letter. Thus kK is
positive everywhere and eligibility holds. The base has unique
spelling (one light loop fixes the cut and all other departures
are forced until returning to it), and count-one implies primitive.

### Finite computability

Take an eligible reference ray with value I0. An integer R
can be computed using the known inverse K so that I<=I0
implies |w_e|<=R for all e. For example let C be any rational
constant with ||v||_infty<=C||vK||_infty, computed from sums
of absolute entries of K^-1. Take R>=C(I0+1)+1.
Then Delta<=R and k is bounded coordinatewise by R. Only
finitely many pairs (w,k) can have value <=I0. Moreover an
explicit bounded c representative exists for every one:

Subtract the largest nonnegative number m of copies of k
such that the resulting length g'=g-mDelta remains >=L
and each changed count remains >=2. This preserves validity,
support and eligibility by the lap-edit lemma. It leaves w
unchanged. If the length constraint binds, g'<L+Delta.
Otherwise some changed count c'_e is at most k_e+1.
From w_e=g'k_e-Delta c'_e,
\[
 g'\le (R+R(k_e+1))/k_e\le3R.
\]
Thus enumerate all integer spectra c of total length in
[L,max(L+R,3R)], validate singleton membership and primitivity,
and enumerate nonnegative increments k of sum <=R supported on
their heavy cycles; check eligibility and calculate (4).
This finite search contains a minimizer. It need not be
practical or polynomial in L. Divide any nonprimitive k by
its gcd; the resulting increment is valid and eligible, u
unchanged and I decreases by the square of the divisor.
Therefore a minimizer can be taken with gcd(k)=1.

## 3. Uniform local-ball count and likelihood tails

Use H^2(p,q)=1-sum_y sqrt(p_y q_y). For read laws q,q'
with corresponding clean laws p,p', invertibility and
\[
 H^2(q,q')=\tfrac12\sum_y(\sqrt{q_y}-\sqrt{q'_y})^2
          \ge\tfrac18\sum_y(q_y-q'_y)^2
\]
give ||p-p'||_infty<=C_{L,epsilon} H(q,q'). This also
holds at epsilon=1 with zeros, and at epsilon=0 with K=I.

We will allow competitors up to length 2B, while the truth
has g<=B. Put a=4 for positive informative noise and a=3
for clean reads. For each truth and x>=0 the number of
valid competitors with \(B^{a/2}H(q,q')\le x\) is bounded by
\[
 C_{L,\varepsilon}(1+x)^{2D},
 \tag{5}
\]
uniformly in B.

For any two vectors on a common nonempty finite support,
their minimum values differ by at most their sup-norm distance:
if each coordinate differs by at most e, each vector is
coordinatewise at least the other minus e, and taking minima
in both directions proves the claim. Their minimizing coordinates
need not coincide. The same fact applies to the vectors of
coordinatewise square roots. This is why the following
length-closeness argument does not assume that the two spectra
have the same count-one edge.

For a=4 and x<c B (a suitably small fixed c), support
coincides: an absent clean type with positive probability
in the other law would differ by >=1/(2B). By count-one,
the minimum positive probabilities are 1/g and 1/h.
Thus |1/g-1/h|<=C x/B², and |g-h|<=2C x.
For each proposed h<=2B there is at most one possible
integer count vector in the ball, because each coordinate
is within h C x/B²<1/2 of h p. The singleton hypothesis
gives at most one rotation class for that vector.
If x>=cB the total class cardinality <=(2B+1)^D is
bounded by the RHS of (5), with constants adjusted.

For a=3 and x<c sqrt(B), support also coincides by the
same sup-norm argument. Now compare square roots of the
minimum positive coordinates:
\[
 |1/\sqrt g-1/\sqrt h|\le\sqrt2 H(p,p'),\qquad
 H^2\ge (g-h)^2/(8\max(g,h)^3).
\]
Therefore |g-h|<=C x, and for each h the count vector
is unique since h||p-p'||_infty<=C' x/sqrt(B)<1/2.
For x>=c sqrt(B) use the total cardinality bound
(2B+1)^D<=C(1+x)^{2D}. This proves (5).

For n/B^a->t>0, the square-root likelihood-ratio bound
gives, for a competitor of radius x=B^(a/2)H,
\[
 P_q[\log({\cal L}_{q'}/{\cal L}_q)\ge-\eta]
 \le e^{\eta/2}e^{-nH^2}.
\]
It is valid with zeros (under q, restrict to its support).
For bounded eta, (5) and a union bound on shells
j<=x<j+1 imply a uniform tail bound tending to zero
as A->infty for the event that any competitor at radius
>A beats the truth up to score slack eta. E.g. bound
the sum by a constant times
\(\sum_{j\ge\lfloor A\rfloor}(2+j)^{2D}e^{-t j^2/2}\).
No extra log B is lost.

## 4. Local compactness: every hard neighborhood is one lattice

Consider a sequence B_m->infty of truths c_m of lengths
g_m<=B_m. Suppose each has a distinct competitor d_m
of length h_m<=2B_m at bounded radius B_m^(a/2)H<=A.
Pass to subsequences below as necessary; all constants may
depend on fixed L,epsilon,A.

For either a, the clean support coincides for large m
by section 3. There is at most one candidate per length
in a bounded-radius ball. Thus h_m!=g_m. The minimum
coordinate comparisons give |h_m-g_m| bounded. They also
give g_m/B_m bounded away from zero: for a=4 use
|1/g-1/h|>=1/(gh); for a=3 use the displayed square-root
bound. Hence after a subsequence g_m/B_m->gamma in (0,1],
and h_m/g_m->1.

Orient the pair from the smaller length to the larger.
Writing their counts c,d and lengths g,h, let Delta=h-g.
The coordinate difference is o(1/B). In particular, if c_e=0<d_e,
then d_e/h>=1/h>=1/(2B), a contradiction (this also follows
from support coincidence above). If any d_e<c_e,
then c_e/g-d_e/h>=1/h, contradiction. If either count
equals one and the other exceeds one, their probabilities
differ by at least a fixed positive multiple of 1/B for
large m (length ratio tends to one), also contradiction.
Thus k=d-c is a nonzero nonnegative circulation supported
on heavy edges of both, with bounded sum Delta. By the
heavy-degree lemma it is a union of heavy cycles, and the
lap-edit lemma applies. Take k and Delta constant along
a subsequence. Divide k by its gcd to get k0 and
Delta0=sum k0. Then
\[
 c_m/g_m\to k_0/\Delta_0 ,
\]
since the bounded k and Delta satisfy
g k-Delta c=gh(p_d-p_c)=o(B). This relation is the same
when the truth is the larger member, by adding k to the
smaller base. The k0 support is heavy in c_m.

Now fix any radius A' and consider all other competitors
within A'. Their signed length differences Delta' and
signed count differences k'=d'-c_m are bounded integers
by the same argument (same-length competitor impossible).
Their vector identity gives
\(k'-(h'-g_m)c_m/g_m=o(1)\), uniformly for these
bounded-radius competitors. Discreteness and the limit
above force, for all sufficiently large m,
\[
 k'=(h'-g_m)k_0/\Delta_0 .
\]
Indeed there are only finitely many bounded (k',h'-g_m);
any contrary sequence has a constant contrary pair after
subselection, impossible by the limiting identity.
Since gcd(k0)=1, the length difference is an integer
multiple j Delta0 and the count difference is j k0.
Thus the local alternatives at every fixed radius are a
subset of a single bounded integer lattice in j.
All fixed j, positive or negative, give valid primitive
singleton counts eventually (ignoring the cap), since
the changed counts grow linearly with g_m, and lap edits
preserve validity as long as counts stay positive.
For j<0 the length remains >=L for large m.

### Noisy case: a fixed eligible ray

For a=4, w_m=g_m k0-Delta0 c_m is a bounded integer
vector, because it is a fixed rational multiple of
the oriented pair's w and gh||p-p'||_infty=O(1).
Take w_m=w0 constant along a further subsequence.
Then the truth c_m lies on one ray, with fixed k0,w0.
The noisy limiting law is u=(k0/Delta0)K. If u_y=0,
then (c_m K)_y=-(w0 K)_y/Delta0 is constant. If this
constant were positive, that output's probability at
the compared lengths would be b/g and b/h, giving
H²>=b Delta²/(8 max(g,h)^3) and unbounded B^4 H²,
contrary to the local-radius hypothesis. Hence it
vanishes for all such outputs. This proves eligibility,
including at epsilon=1. On supp u probabilities are
bounded away from zero along this subsequence, because
u is a fixed finite vector.

For the (possibly out-of-cap) next ray point q_{1,m}
and truth q_m, define
\[
 J_m=B_m^4\sum_{y:q_m(y)>0}
       \frac{(q_{1,m}(y)-q_m(y))^2}{q_m(y)}.
\]
The exact difference is
\(q_{1,m}-q_m=w_0 K/[g_m(g_m+\Delta_0)]\), so
\[
 J_m\to J=I(c_m,k_0)/\gamma^4\ge I_{L,\varepsilon}.
 \tag{6}
\]
Here I(c_m,k0) is constant since w0,k0 are fixed.

### Clean case: the information of unchanged starts

For a=3, let \(M_m=\sum_{e:k_{0,e}=0}c_{m,e}\),
the number of occurrences outside the changed cycles.
It is >=1 (count-one) and bounded: the original
near competitor changes length by a bounded nonzero
integer and leaves these counts unchanged, so the
square-root distance on those coordinates alone is
at least M_m Delta²/(8 max(g,h)^3).
Take M_m=M constant on a subsequence.

We need the stronger elementary bound
\[
 \Delta_0^2 M\ge L . \tag{7}
\]
Let changed cycles have periods p_i (not necessarily distinct) and
total number of types <=Delta0. They form contiguous
runs in the actual circular spelling, by the heavy-cycle
lemma. If there are at least two changed cycles, the
gap-packing proof in heavy-cycle-runs-506.md applies
to just this subset of runs: the number of starts
between successive runs is at least L-p_i-p_next.
Hence M>=m L-2 sum p_i >=2L-2Delta0.
If there is exactly one changed cycle, of period p,
then \(M\ge L-p+1\) when p<=L. Indeed unwrap its
periodic run of t starts followed by M other starts.
Its extended periodic letter interval has length
t+L-1, and the next circular copy starts at t+M.
If M<=L-p, the two copies overlap in at least p-1
consecutive letters and have the same cyclic period-p
word (possibly shifted in phase). Agreement on p-1
letters implies agreement on the remaining letter in
a full period, since both periods have the same letter
counts. Thus their bi-infinite extensions coincide.
For p=1 this is also true with zero overlap. The two
extended intervals have no gap, so all intervening
length-L windows are periodic windows of that same
cycle, contradicting the definition of the gap.
For p>L the claimed lower bound is vacuous.

If Delta0²>=L, M>=1 suffices. Otherwise
Delta0<sqrt L; for Delta0=1 there is one period-one
cycle, so M>=L. For Delta0>=2, L>Delta0² implies
Delta0<=L/2. The one-cycle bound is at least L/2
and the multiple-cycle bound is at least L, proving
(7) in all cases.

Define J_m with B_m^3 in place of B_m^4, and K=I.
On changed coordinates p_m tends to the positive
k0_e/Delta0, and q_{1,m}-q_m=O(B^-3/2) from the
near-pair bound (differences for a fixed j are proportional
to the original near-pair difference with bounded factor).
On unchanged positive coordinates the relative difference
is exactly -Delta0/(g_m+Delta0)=O(1/B).
Thus J_m is bounded, the maximum absolute relative
change tends to zero, and
\[
 \liminf J_m\ge\lim
 \frac{B_m^3 M\Delta_0^2}{g_m(g_m+\Delta_0)^2}
 =M\Delta_0^2/\gamma^3\ge L.
 \tag{8}
\]
Take a further subsequence J_m->J>=L. Zero coordinates
are omitted from the sum; supports of all fixed local
ray points are the same.

## 5. Gaussian lattice experiment and upper risk

Let n_m/B_m^a->t>0. In either case above put
\(r_m(y)=(q_{1,m}(y)-q_m(y))/q_m(y)\)
on the common support. Under q_m, E r_m=0, max|r_m|->0
and B_m^a E r_m^2=J_m->J. For a fixed integer j,
the exact likelihood-ratio increment is
\[
 r_{j,m}(y)=j\frac{g_m+\Delta_0}{g_m+j\Delta_0}r_m(y).
\]
By the triangular-array central limit theorem
(Lindeberg holds since individual summands uniformly
tend to zero),
\[
 Z_m=\sum_{i=1}^{n_m}r_m(Y_i)\Rightarrow N(0,tJ).
\]
Also \(\sum_i r_m(Y_i)^2\to tJ\) in probability:
its variance is bounded by
\(n_m(\max |r_m|)^2 E r_m^2\to0\).
Taylor's formula for log(1+r) has total remainder bounded
by a constant times max|r| times the sum of squares,
which tends to zero in probability. Therefore jointly
for every fixed finite set of j,
\[
 \ell_{j,m}
 =\log({\cal L}_{j,m}/{\cal L}_{0,m})
 =j Z_m-\tfrac12 tJ j^2+o_P(1).
 \tag{9}
\]
This proves the local Gaussian limit directly without
assuming a smooth statistical parameter space.

For nonzero positive j, the limiting event ell_j>=0
requires Z>=tJ j/2>=tJ/2. Negative j similarly requires
Z<=-tJ/2. Hence the limiting probability that any member
of a fixed finite local set beats truth is at most
\(2\Phi(-\sqrt{tJ}/2)\). The same holds for a score slack
eta_m->0, because the limiting Gaussian has no atoms at
the finitely many boundaries.

This gives a uniform upper bound for ML over C(B,L),
even for a truth-dependent subset of C(2B,L) containing
truth and with vanishing score slack, provided the
likelihood is evaluated on an independent block with
n/B^a->t. To see uniformity, take any sequence of worst
truths. If no competitors at a fixed bounded radius,
the tail bound of section 3 controls the error. If a
subsequence has error above the claimed bound, choose
a radius A with tail smaller than that excess, so a
nearby competitor must exist along the subsequence.
Apply the compactness result to that subsequence,
obtaining one ray and J. For every larger fixed A'
all local competitors belong eventually to a bounded
set of j on the same ray. Apply (9), then let A'->infty
to remove the uniform tail. This gives limsup error
<=2Phi(-sqrt(tJ_min)/2), where J_min is I_{L,epsilon}
in (6) or L in (8). No uniform asymptotic in varying L
is used.

## 6. Matching minimax lower bound

For the noisy case take an eligible minimizing ray
(c,k0) from section 2. For the clean case take the
one-defect circle and its period-one all-A loop, for
which M=L and Delta0=1. Choose a sequence of ray points
c_m=c+m k0 with lengths g/B->1 and B-g->infty (e.g.
take the largest m fitting B then subtract floor(sqrt B)
laps). Thus any fixed finite interval of lattice indices
j in [-J0,J0] lies within the benchmark for large B.
The local information is exactly J_min in the limit:
in the noisy case by (6); in the clean case the unchanged
coordinates contribute L and the single changed all-A
probability is 1-L/g, with difference O(B^-2), so its
B^3 information contribution tends to zero.

Place the uniform prior on those 2J0+1 candidates.
Its Bayes decision rule is ML restricted to the interval.
Under each true lattice index j, the local log likelihoods
relative to j satisfy (9) with the same limiting information.
Explicitly, re-center at index j_0, writing g'=g+j_0 Delta_0.
The ray invariant w=g k_0-Delta_0 c is unchanged. The
next-point difference is wK/[g'(g'+Delta_0)], instead of
wK/[g(g+Delta_0)]. Their ratio tends to one for each fixed
j_0. On the common support the mass ratio q_{j_0}/q_0
tends uniformly to one because max |r_m|->0, including
the rare clean coordinates. Thus the re-centered one-step
information has the same limit and its maximum relative
increment still tends to zero. Applying the triangular-array
calculation of section 5 with offsets j-j_0 proves (9)
under the new truth. This is valid simultaneously for the
finitely many prior points.
At interior j both neighbors exist, so the error limit is
exactly \(2\Phi(-\sqrt{tJ_{\min}}/2)\); further lattice
points cannot beat truth without one of those two
thresholds being crossed. At each endpoint only one
neighbor direction exists and the error limit is
\(\Phi(-\sqrt{tJ_{\min}}/2)\). Ties have limiting
probability zero. Average over the finite prior:
the limiting Bayes risk is
\[
 \frac{4J_0}{2J_0+1}\Phi(-\sqrt{tJ_{\min}}/2).
\]
Minimax risk is at least this Bayes risk for every fixed
J0. Let J0->infty after B->infty. This matches the upper
bound from section 5 and proves the risk limits.

The risk function is continuous and strictly decreasing
from 1 to 0 as t increases from zero to infinity. The
definition of N* and monotonicity of minimax risk in n
therefore imply the sample-size limits (2),(3) by
sandwiching t above and below the unique solution of
2Phi(-sqrt(tJ_min)/2)=delta. The confidence delta is fixed here, not
a confidence tending to zero with B. In particular
the further high-confidence leading coefficient is
8/J_min times log(1/delta), if confidence is sent to
zero after this B limit; we do not assert a joint
uniform limit.

## 7. Deterministic length-blind input-linear attainment

We now specify an estimator that reaches the same risk limits
without enumerating the whole benchmark or knowing B, G or
delta. Fix L and fixed rational epsilon (including zero,
excluding 3/4). D=4^L and all channel arithmetic constants
are allowed to depend on L and epsilon.

For sufficiently large n use a first block n1 of order
n^(3/4) and a second block n2=n-n1. Integer powers of two
within fixed factors can implement the first-block size
and threshold below without real arithmetic. Let
e_n be of order n^(-17/48), positive dyadic. Form the
first-block observed histogram and invert the fixed
tensor channel exactly to estimate p (no truncation
before inversion). Then uniformly over truths, Hoeffding
with the bounded fixed-L inverse statistics gives
\[
 P(\|\widehat p-p\|_\infty>e_n)
 \le 2D \exp(-c_{L,\varepsilon}n_1 e_n^2)\to0
\]
because n1 e_n² grows like n^(1/24). At n/B^a->t>0,
also B e_n->0, for a=3 or 4.

Take observed-positive support E={w:p_hat(w)>2e_n}.
If empty, fallback. Let m be its minimum. Enumerate
integers h>=L in [0.9/m,1.1/m]. At each h round h p_hat(w)
to integer counts on E, set other counts zero, and
retain only positive balanced connected primitive
singleton spectra of total length h. The compressed
cactus recognition provides a fixed-dimension graph
validation with no factorial calculations. On the
good concentration event, E is the true support (all
positive probabilities >=1/B), m=1/G+O(e_n), and the
truth is in the interval with all its counts recovered
by rounding h=G. All retained lengths are <=2B for
large B, uniformly in truth.

Compute each retained noisy law exactly, and score its
second-block log likelihood from the fixed-dimensional
histogram. If any positive histogram count has zero
candidate probability, assign minus infinity; ignore
zero-count terms. Otherwise approximate every log
probability to absolute error <=1/n² and sum, so the
total score error is <=1/n. Choose a maximal score with
fixed ties, spell its spectrum by Hierholzer, and fallback
on empty/invalid lists. The first block is independent
of the second. Conditional on its good event, a
wrong selected candidate must beat truth up to 2/n
score slack among all valid competitors of length
<=2B. The uniform upper proof in section 5 applies
and n2/B^a->t. Adding the o(1) generator failure does
not change the risk limit. The lower bound applies
to any estimator, so this algorithm attains it.

On arbitrary input m>2e_n if E nonempty, hence at most
O(n^(17/48)) proposed lengths and the same output cap.
For fixed L the histograms and tensor inversion cost
O_{L,epsilon}(n+1) word operations; the rational
denominators of the exact coefficients are fixed, and
numerators and sample counts need O(log(n+2)) bits.
Each candidate validation and law evaluation uses a
constant (L-dependent) number of such operations.
A positive candidate probability has rational
denominator at most h times a fixed channel denominator,
so log magnitude is O(log n). Fixed-point range
reduction and the convergent atanh log series (as in
unknown-length-minimax-506.md) compute each log to
1/n² precision in O(log n) word operations using
O(log n) bits with a sufficient constant factor.
Thus all candidate scoring costs
O_{L,epsilon}(n^(17/48) log(n+2))=O_{L,epsilon}(n+1).
The final output cost is within that budget. For small
n use bounded fallback; all complexity bounds are
worst-case at fixed L, not conditional on success.
In particular this is an input-linear length-blind
estimator attaining the exact leading minimax constant,
not just the fixed-L sample-complexity order.

## 8. Status and limits

This argument uses elementary finite-dimensional
likelihood expansions, a triangular-array CLT, the
previous structural singleton lemmas, and the finite
optimization (4). It is a research proof candidate,
not yet independently audited or kernel-checked.
The most substantial new claims are the local lattice
compactness, the exact fixed-L Gaussian minimax limit
and its length-blind attainment. The asymptotic analysis
does not give an explicit general uniform-in-L noisy
rate; the finite optimization's dimension and constants
can grow very rapidly with L. Nor does it address the
full-length boundary when L grows together with B.
No manuscript claim or novelty certificate is made.


## Independent audit response (round 7)

The reviewer checked the eligible-ray construction, finite
representative search, lattice likelihood expansion, Gaussian
lower bound and length-blind estimator. Their stated blocking
objection to comparing minima on different edge types is resolved
by the explicit elementary min-Lipschitz inequality in Section 3:
the support is already common, so the minima can be compared
even at different coordinates. A pair of matching coordinates
with counts 1 and 2 does not refute that inequality. Section 4
only aligns individual count-one edges after establishing that
the length ratio tends to one. The single-cycle gap argument
uses the two periodic extensions obtained from successive
unwrapped copies of the same run: their period-p blocks are
cyclic shifts and hence have the same nucleotide multiset.
Agreement on p-1 positions forces the remaining letter equal,
so their extensions coincide; their union covers the gap
windows. These clarifications respond to the review without
assuming a shared count-one coordinate in advance. The revised
note is still analytical, not kernel-checked.

### Round 15 formalization of finite representative reduction

FixedLRayReduction.bounded_representative verifies the arithmetic
part of the finite search above for arbitrary finite integer count
vectors. For an increment k with positive total, all its positive
coordinates heavy in c, a count-one coordinate outside k, and
absolute invariant coordinates at most R, it constructs a maximal
subtraction d=c-m k with length in [L,max(L+R,3R)], preserving
support, heaviness of changed coordinates, and the invariant.
This is kernel-checked (targeted Lake build passed). Transporting
singleton validity along the subtraction remains the separate
structural lap-invariance obligation; the arithmetic theorem makes
no such assumption or claim.

### Round 15 coercive information certificate

FixedLRayInformation.information_coercive proves, for an informative
symmetric substitution channel and a supported transformed signed
perturbation, that its information dominates every squared clean
coordinate times the squared channel signal to power L. In particular,
positive_integer_information gives the explicit positive gap
(1-4 epsilon/3)^(2L) for a nonzero integer invariant. An information
upper bound I therefore gives an integer coordinate radius R whenever
I <= (1-4 epsilon/3)^(2L) R^2. This avoids using an unspecified
inverse-channel matrix norm in the finite representative argument.
Both this coercivity and the bounded representative reduction have
been Lean checked; the lap-validity and limiting-experiment arguments
remain separate obligations.

CleanFullLength.first_read_zero_error also proves the clean G=L
boundary exactly: the first read interpreted as a circular genome is
a rotation almost surely. It does not assert that returning the first
read is safe when G>L.
