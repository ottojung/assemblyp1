# Long-read structural error and separated noisy exponent (#517)

Research continuation, 2026-12-08. Fixed known G, oriented circular DNA, iid
uniform starts, strict ML failure = a wrong rotation ties or beats truth.
Analytical proofs below, computational checks in scripts/verify_*_517.py.
No manuscript promotion, no claim of a kernel proof of the new structural
or channel-separation theorem yet. Scope distinct from length-blind #506.

## Clean theorem: exact coverage-leading asymptotics

Let S have G distinct circular k-mers, 1 <= k < L <= G, alphabet size >=2.
Its L-mers are distinct. Therefore strict ML fails on a positive-probability
tuple iff some same-length nonrotation D contains every sampled L-mer.
This is the unit-count support lemma from ExactMLFiniteRisk.

Let A be the nonempty set of distinct observed S-starts. For i in A, let
g_i be the positive forward cyclic distance to the next start in A (G if
A is a singleton), so sum g_i=G. Coverage failure C means max g_i>L.
Changing any uncovered base gives a nonrotation (base composition changes)
with every sampled word present, hence C implies strict ML failure F.

For any D witnessing F, choose one occurrence in D of each observed word.
Distinct words give distinct positions. In D's cyclic order, let d_i be
the positive distance from occurrence of i to the next occurrence j; their
sum is G. Call a D-gap short if d_i<=L-k, long otherwise. For a short gap
the overlap contains k letters, so S's length-k window at i+d_i equals
its window at j. Injectivity of the k-mer map implies j=i+d_i modulo G,
thus d_i>=g_i. If there are at most one long D-gap, all transitions align
in S: the exceptional transition, if any, follows by telescoping modulo G
and sum d_i=G. Positive steps summing to G visit the same starts in their
cyclic order, so all d_i=g_i. Aligning one occurrence fixes a rotation;
the union of observed intervals agrees between S,D. If C does not hold,
they cover every base and D is a rotation, contradiction. The singleton
case has d_i=g_i=G and follows directly.

If C does not hold, therefore at least two long D-gaps exist. Let B be
their source starts. Subtract short-gap inequalities from the equality of
total sums to obtain
  sum_{i in B} g_i >= sum_{i in B} d_i >= |B|*(L-k+1).
Hence the two largest g_i among B have sum >=2(L-k+1). This proves
  C subset F subset C union {two distinct true gaps <= L
                              with sum >= 2(L-k+1)}.
Independently, if every true gap <=L-k, each long D-gap would strictly
exceed its corresponding g_i and every short gap would be >=g_i.
The equal sums force every D-gap short and equal to g_i, hence success.

Write t=2(L-k). If 2k<L<G, the second event requires at least t>L
unobserved start positions. Each of the G cyclic length-L blocks of starts
is absent with probability (1-L/G)^n. Any distinct two such blocks have
union size >= L+1, so Bonferroni gives
  G(1-L/G)^n - choose(G,2)(1-(L+1)/G)^n <= P(C)
      <= G(1-L/G)^n.
The gap-pair event is at most a finite number of (1-t/G)^n terms, or zero
if t>G-2. Therefore
  P(F) ~ G(1-L/G)^n,
with exact b*=1-L/G and leading coefficient G, not merely a root limit.
If L=G one read determines the rotation and F=0. If t>G-2, the pair
event is impossible and F=C exactly for all n>=1. The restriction 2k<L
is sufficient, not claimed necessary.

### Exact finite-n coverage and tighter upper bound

Let R(s,j) = sum_{r=0}^j (-1)^r choose(j,r)(G-s-r)^n be the number of
ordered samples avoiding s specified start labels and visiting each of j
other distinct labels. R=0 when n<j. All arithmetic is exact.

Coverage event C is the union over G anchors i of {i visited, the next L
start labels not visited}. A set of j compatible anchors is cyclically
spaced at least L+1 apart; there are
  (G/j) choose(G-jL-1,j-1)
such subsets, for j<=G/(L+1). The count follows by marking a first anchor,
encoding j positive cyclic spacings >=L+1, and dividing by j. The
intersections require jL absent and j present labels. Consequently
  P(C)=G^(-n) sum_{j=1}^{min(n,floor(G/(L+1)))}
         (-1)^(j+1) (G/j) choose(G-jL-1,j-1) R(jL,j).
This is an O((G/(L+1))^2) big-integer term formula, not an assertion of
constant-time arbitrary-precision exponentiation.

For two actual gaps let a,b denote their interior unvisited lengths,
0<=a,b<=L-1 and a+b=s>=t. There are
  A_s=max(0,min(L-1,s)-max(0,s-(L-1))+1)
ordered choices of (a,b). Choose the first anchor (G possibilities).
The second anchor's distance is in [a+1,G-b-1]; hence slack G-s-2>=0.
If slack=0, the pair shares both endpoints (2 required labels).
If slack>=1, two possibilities share exactly one endpoint (3 required)
and slack-1 share none (4 required). Count ordered pairs, divide by two.
Thus the expected count of qualifying unordered actual-gap pairs is
  U= (G/(2 G^n)) sum_{s=t}^{min(2(L-1),G-2)} A_s *
       [R(s,2) if slack=0; 2R(s,3)+(slack-1)R(s,4) otherwise].
Markov gives P(F)<=P(C)+U. Alternatively choose two anchored missing
subintervals with total t, requiring only two anchors; the upper bound is
G(G-t-1) A_t R(t,2)/(2G^n) when t<=G-2, zero otherwise. Take the minimum
of these two corrections, 1, and P(coverage failure at L-k).
The bound is for the complete genome universe, not a shortlist.

Independent verification: coverage identity vs occupancy DP (210 cases);
pair moment and subinterval bound vs ordered tuple census (136 cases);
observed subset and all competing necklaces (209121 cases, 76 sharp-rate
instances, 1254 exact coverage instances). The original pair-count
derivation initially excluded zero interior gaps; corrected before
commit and tested also for k>L/2.

Synthetic DNA, Python Random(517), G=10000, L=150, shortest unique k=13:
n=500:  [0.23085620294111278, 0.29451986745967923]
n=750:  [0.008725610837095497,0.008979229807592932]
n=1000: [0.0002635791262531217,0.0002642199475615616]
n=1250: [0.000007439024705091646,0.0000074402936667219]
n=1500: [2.0154527060423818e-7,2.0154743217593523e-7]
n=2000: [1.3700285422587653e-10,1.3700285898501133e-10]
No biological sequence is claimed to satisfy the hypotheses; in particular
the synthetic example is not HXB2.

## Noisy theorem: certified all-candidate exponent without 4^L outcomes

Let 0<epsilon<1, epsilon!=3/4. Per-letter affinity between distinct
nucleotides through the symmetric channel is
  r=2 sqrt((1-epsilon) epsilon/3)+2 epsilon/3.
For two true/candidate read words x,z, product-channel affinity is
r^Hamming(x,z). Let P,Q be the observed laws for S,D. The previously
kernel-checked root limit gives b*=max_D inf_{0<=u<=1} sum P^(1-u)Q^u;
the new result brackets b*, not directly F_n without the prefactor.

Lower bound on b*: pick a single-site substitution D (different base
composition, hence nonrotation), reveal the uniform start as an extra
label. Exactly L starts see one changed nucleotide and G-L see none.
For any u in [0,1], Holder's inequality under marginalization yields
M_observed(u)>=M_labelled(u). The labelled moment is minimized at 1/2
by symmetry and convexity of the two single-letter channel rows. Thus
  b* >= 1-(L/G)(1-r).
This requires the full-support condition for one-sided optimization
over [0,1]; do not assert it for epsilon=0 or 1 by the same argument.

Upper bound: assume G distinct true reads x_i with minimum pairwise
Hamming distance d. Let D's G read words z_j be a multiset; h true
words absent from it. Choose 0<=a<=b with 2b<d. The Hamming balls
U_i of radius a around x_i are disjoint. Assign each z_j to its unique
true center within radius b, if any; N_i counts assignments. Define P0
to retain each true component K(x_i,.)/G only inside U_i, Q0 each
assigned candidate component K(z_j,.)/G only inside its assigned U_i.
P0<=P, Q0<=Q. P-P0 has total mass alpha=Pr[Bin(L,eps)>a].
On U=union U_i, Q-Q0 has mass <=delta=Pr[Bin(L,eps)>b-a]:
a read from any candidate word landing in a ball not assigned to it
must have >b-a substitutions by the triangle inequality.
Subadditivity of sqrt and Cauchy-Schwarz give
  affinity(P,Q) <= affinity(P0,Q0)+sqrt(alpha)+sqrt(delta).
For each i, G times the localized affinity is at most sqrt(N_i)
by Cauchy-Schwarz. If x_i is absent, it is also <=N_i*r, by
sqrt(sum)<=sum sqrt and the product-channel affinity bound for
distinct words. Set c=max(sqrt(2)-1,r), eta=1-c. For a present x_i,
N_i>=1 and sqrt(N_i)<=1+c(N_i-1). For a missing x_i, N_i*r<=c N_i
=1-eta+c(N_i-1), including N_i=0. Summing and using sum N_i<=G gives
  affinity(P0,Q0) <= 1-eta*h/G.
Consequently
  b(P,Q) <= affinity(P,Q)
          <= 1-max(0, eta*h/G-sqrt(alpha)-sqrt(delta)).
The clean structural theorem implies every nonrotation has
h>=min(L,2(L-k)), since sharing more would witness clean failure on
the corresponding observed subset without sufficient missing starts.
When L=G every wrong D has h=G. Hence obtain a uniform upper bound
on b* without enumerating any candidate genome. A positive gap gives
a finite-n upper F_n <= N_wrong*(1-gap)^n if a valid count N_wrong
is supplied; this can still be very loose for large G. The tight
prefactor research gives an asymptotic order but not a uniform constant
across genome lengths.

Synthetic G=10000,L=150,k=13,d=83,eps=.01, a=20,b=41:
  E*=-log b* in [0.008825624893137153,0.013264213219048308].
At epsilon=.05 interval [0.0017633156853805827,0.01078301104530355];
at .10 this certificate is vacuous on the lower exponent endpoint.
661 exact rational small-mixture comparisons and 144 packed-Hamming
checks pass. Rational upper/lower square-root enclosures and binomial
tails make the computed base intervals certified, even though the
displayed log endpoints are ordinary rounded values.

## Refinement: localize close competitors and certify deleted-block distance

Suppose 2k<L, and let h=number missing true words. If h<2(L-k),
a witness D's selected occurrence gaps have sum(d_i-1)=h, and every
long gap consumes at least L-k of this budget. At most one long gap
exists; the alignment argument above forces the true cyclic order.
All differences from S lie in the single uncovered interval, length
at most h+1-L (if there is no uncovered interval, D=S).
Thus for h<L+w and h<2(L-k) the competitor is a local modification
within a block of length at most w, after rotation. If h=G the set of
shared words is empty; it belongs to the distant class by choosing
H0=min(2(L-k),L+w,G). No localization claim for this case.

Define d_w=min over distinct true L-reads and all deletions of a
contiguous block of w coordinates of the remaining Hamming distance.
Assume G>=L+w and 0<=w<=L. A read's intersection with the changed
block, in its linear coordinates, is one interval of length <=w:
two disconnected intersections would require L+w>G. Consequently
the candidate read aligned to true start i cannot be within b of a
different true center if b<d_w, since at least d_w mismatches remain
outside the potentially changed interval (extend a shorter deleted
interval to w). All assigned reads have the correct original index.
There is at most one assignment per center; a present true word
can only be at its own aligned start. For a missing center, affinity
of its assigned word is <=r or zero if unassigned. Thus the same
leakage proof gives localized affinity <=1-(1-r)*h/G+leak.
For h>=H0 use the general eta*h/G bound. For all wrong D:
  b* <= 1-max(0, min((1-r)L/G,eta H0/G)-sqrt(alpha)-sqrt(delta)),
provided 2b<d and b<d_w. Combine with the single-site lower bound.
This is a bracket on the exact exponent, not a universal exact
finite-sample ML error formula.

The deleted-interval oracle computes d_w in O(G^2) integer operations:
for circular offset j, form mismatch indicator M_i=1{S_i!=S_{i+j}}.
For each read start i, remaining distance minimized over deletion
intervals equals the L-window sum minus the maximum w-window sum
within it. Sliding-window maxima via a monotone deque give O(G) per
offset; offsets j and G-j are redundant. Brute-force verifier supplied.
Synthetic G=10000, L=150, w=75 gives d=83,d_w=33. This lets b=32,
a=16, and H0=225, with a much smaller exponent bracket at eps=.01.
