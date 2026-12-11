# Gap elimination and short count-one markers at 5% noise (#506)

Status: **independently reviewed analytical partial result**, ChatGPT,
2026-12-11 UTC (session-46 audit of PR #543; see Sec. 8).
This is a complementary partial route to the separated / rare-filter
generators, not a solution of milestone 2. No Lean or manuscript claim.

## 1. Statement and scope

Let S be a primitive oriented circular DNA word of unknown length h,
with common read length L>=2 and L<=h, 3h<4L. The reads have independent
uniform starts and 5% symmetric independent substitutions. Define

    s_max = floor(9L/10),
    P = all labelled patterns on r<=3 distinct offsets
        0=d_1<...<d_r<=s_max, r>=1.

The marker hypothesis is that some P in this family occurs exactly once
around S. Neither the pattern, the length, nor a length ceiling is given.
The algorithm does not test the singleton-fibre promise; in fact marker
reconstruction below proves correctness without needing that promise.

There is a candidate deterministic guarded estimator with worst-case
O(nL+L) bounded-word work on every input, returning S up to rotation with
probability >=1-2^(-t) for t>=3 when n>=C L^3 t, for an absolute
constant C. This matches a sufficient sample scale relative to the
unrestricted benchmark lower bound for B>L: N*(B,L,delta) >=
c B^4 t/L >= c L^3 t at 5% noise. It is NOT competitive at the B=L
boundary where the benchmark is Theta(L(t+log L)); it does not claim
uniformity over genomes without the marker hypothesis or outside the band.

The class includes all primitive circles in this band that are constant
except for one, two or three positions with non-background letters. Choose
the arc containing those positions by cutting the largest cyclic gap
(at least h/r); its span is <=(r-1)h/r <=2h/3<8L/9<9L/10.
A labelled pattern consisting of all those positions occurs once:
any matching shift maps the entire defect set injectively into itself,
so it permutes that finite set and preserves each defect letter. Its
complement consists entirely of the background letter and is preserved
as well. The shift is therefore a period; primitivity forces the zero shift. This includes
the hard nonantipodal two-C family, irrespective of local ambiguity.
The result does not claim the subclass is exhaustive.

## 2. A bounded fixed-gap selection lemma with shared samples

Let K>=1 arms have real means mu_i, and suppose a nonempty good subset
is separated from the other arms by a fixed test on the empirical mean:
whenever an estimate is within u of its mean, the test accepts iff
the arm is good. For each fixed arm we can compute an unbiased statistic
from one independent observation, bounded in [-R,R]. Distinct arms may
use different functions of the SAME observation. They need not be
independent of each other.

Given t>=3, start with all K arms. At round j=0,1,..., while the
active size k>=2, use a fresh block of

    m_j = ceil(2R^2/u^2) (t+j+8)

independent observations to estimate each active arm. (We use u=1/(16L)
and integer constants below.) Keep the passing arms, but if more than
ceil(k/2) pass, keep only the first ceil(k/2), in a fixed order.
If none pass return a failure token. Stop at one arm; if K=1 no
round is needed. There are at most J=ceil(log2 K) rounds.

Conditional on the past and on at least one good arm still active,
the probability that a fixed good representative fails is <=p_j
=2^(-t-j-7) by Hoeffding; for each bad arm the probability of passing
is <=p_j. The expected number of bad passers is at most k p_j.
Markov implies probability >=ceil(k/2) bad passers is <=2p_j.
Except on these two events there is a good passer and fewer than
ceil(k/2) bad passers, so keeping all passers or any ceil(k/2)
of them retains a good arm. The conditional failure probability
is <=3p_j. Sum over j: probability of losing every good arm
is <=6*2^(-t-7)<2^(-t-4). This uses fresh blocks between rounds,
NOT independence between arm estimates.

This differs from best-arm schemes that must shrink the accuracy
threshold: here the classification gap is fixed. The work in
statistic evaluations is

    sum_j k_j m_j = O(K R^2 u^(-2) t),

since k_j<=ceil(K/2^j)<=2K/2^j for j<J, and
sum_j 2^-j(t+j+8)=O(t). The total sample count is only
O(R^2 u^(-2) J(t+J)). This shared-block schedule, not a union bound
over all K arms at the final confidence, removes a log K multiplier
in work. It is deterministic; all guards can be precomputed.

## 3. Discover the marker without knowing h

The 5% channel inverse is M(a,y)=59/56 if a=y, -1/56 otherwise.
For a pattern P on r distinct observed positions d_i with letters a_i,

    X_P(Y)=prod_i M(a_i,Y[d_i]).

Then |X_P|<=8 for r<=3 and E X_P=c(P)/h, where c(P) is the integer
number of cyclic occurrences of P. This is the unconditional
expectation, by coordinate independence given the latent start.
The marker family has K=4+16 s_max+64 binom(s_max,2)=O(L^2) arms.

A good arm is precisely c(P)=1. Its mass is in (3/(4L),1/L].
Every other mass is either zero or >=2/h>3/(2L).
Test an empirical estimate z by

    11/(16L) <= z <= 5/(4L).

If |z-c(P)/h|<1/(16L), a good arm passes and a bad arm fails.
Thus the lemma applies with R=8, u=1/(16L),
m_j=512 R^2 L^2(t+j+8). Each pattern evaluation costs O(1)
bounded-word operations, using at most three indexed symbols and
a common denominator dividing 56^3. The maximum sample budget
over the J rounds is O(L^2 J(t+J))=O(L^3 t), since
J=O(log L), log^2 L=O(L), t>=3. The work is O(L^4 t).
Failure probability <=2^(-t-4). No estimates from this stage will
be reused for certification or letter recovery.

## 4. Certify the denominator via all observed placements of the marker

Let the selected marker have degree r and span d=d_r. On the
good selection event it has count one. On fresh reads, use

    Z(Y)= (1/(L-d)) sum_(j=0)^(L-d-1)
                          prod_i M(a_i,Y[j+d_i]).

Put q=L-d>=L/10. E Z=1/h. Conditional on the latent start,
each summand has expectation either zero or one; among these q
distinct start positions there is at most one matching occurrence,
so the conditional mean is in {0,1/q}. This is crucial: even though
the starts are not observed, the variance of the conditional mean
is <=1/q^2.

For a given latent start, two summands have independent noise unless
their sets of coordinates intersect. A given summand overlaps at
most r^2<=9 summands including itself (differences d_i-d_k).
Each summand has absolute value <=R=8, and covariance absolute
value <=R^2 by Cauchy-Schwarz. Therefore

    Var(Z) <= 9R^2/q + 1/q^2 <= V/L,
    V=90R^2+100.

The last bound uses L>=2 and q>=L/10. This is a variance bound
for a rare marker, not for arbitrary patterns. The training data
are independent of this certification block.

Take independent groups of m=2^14 V L^3 reads. Chebyshev yields

    P(|mean Z-1/h|>=1/(16L^2)) <= 256/2^14 = 1/64.

If z is within this tolerance then |z-1/h|<1/(8h^2), since
h<4L/3. Hence z>0 and |1/z-h|<(1/8)/(1-1/(8h))<1/2.
Return the nearest integer to 1/z; if z<=0 or the integer
lies outside [L,4L/3), return L for that group. With g=t+4
disjoint groups, majority cancellation gives length h except
with probability <=2^g(1/64)^(g/2)=2^(-2g) <=2^(-t-4).
This uses g*m=O(L^3t) samples. Each Z is computed in O(L)
operations using r<=3, so work is O(g*m*L).

## 5. Recover the entire circle from the unique anchor

Conditional on the selected marker and certified length H being
correct, their data are independent of the remaining iid reads.
Let x0 be the (unknown) unique occurrence start. For each offset
x in Z_H not already specified by P and each DNA letter a, form
the pattern extending P by letter a at offset x modulo H.
This has at most four distinct cyclic positions. Since H=h and
3h<4L, 4(h-L)<h. The union of translations putting any one
of the at most four positions outside [0,L-1] has size at
most 4(h-L)<h. Find an allowed translation by sorting at most
eight ordinary half-open intervals of forbidden starts and
finding an uncovered integer (constant work). For arbitrary
H in the guarded band, existence holds by the same arithmetic.

The translated inverse statistic has mean
1/h if S[x0+x]=a, and zero otherwise. This follows directly
from count-one of the anchor and uniform latent starts.
It is bounded in [-R4,R4], R4=16. With a fresh shared block

    m_rec = 512 R4^2 L^2 (t+ceil(log2(8L))+8),

Hoeffding at tolerance 1/(16L) gives failure probability at
most 2^(-t-7)/(8L) per query. Union over <=4h<8L queries
gives error <=2^(-t-7), also conditional on the earlier success
events. At each coordinate require exactly one estimate >1/(2L);
otherwise return the fallback. With the good event the threshold
is valid because 1/h>3/(4L). The output word starts at x0
and is a rotation of S. No Fourier phase recovery, per-read
alignment, or scan over proposed h is required.

The reconstruction block uses O(L^2(t+log L)) reads, and
O(L^3(t+log L)) work. Even at constant confidence the latter
is O(L^4 t). Explicit output costs O(L).

## 6. Guarded sample and runtime accounting

Precompute K and J, all J block sizes m_j, g*m and m_rec with
integer saturation against n. Require that their total fits n.
If not, return A^L. On passing, allocate the bounded pattern
list and use disjoint reserved blocks, even if elimination stops
early. The required total is O(L^3 t) and includes g*m, a
positive constant times L^3(t+4). Thus on every passing input,
the O(L^4t) selection work is O(nL), including enumeration,
filtering and list management; the certification and recovery
work are likewise paid. On failure the preprocessing takes
O(log(L+n+2)) bounded-word operations after saturating the
confidence exponent t at n and using a constant-size header;
for n=0 or very small n guard first and return A^L. All products,
threshold tests, sums and denominators (56^r or 56^r q) have
O(log(nL+L+2)) bits with a fixed constant width multiplier.
Integer square roots or real arithmetic are not used. All
loops and allocations have explicit bounds on wrong data.

For integer t>=3, the total failure probability is at most
2^(-t-4)+2^(-t-4)+2^(-t-7)<2^-t by conditional union bounds.
For other confidence use t=ceil(log2(1/delta)).
No assumption is made about the actual output on nonpromised genomes.

The 5% adjacent one-C testing lower bound (archived
unknown-length-competitiveness-506.md, Sec. 1) applies even for
B=L+1: for g=B-1, h=B, their laws are q_j=P0(1+Z/j),
where P0 is the all-A product law, Z is the sum of L independent
centered single-coordinate likelihood ratio increments of variance
v5=45472/855, and q_h/P0>=1/57. Therefore
KL(q_g||q_h)<=57 L v5/(g^2 h^2), and binary testing gives
n KL>=ln(1/(4delta))=(t-2)ln2. Since g>=B/2 and t>=3,
N*>= (ln2)/(684 v5) B^4 t/L. Both one-C circles are primitive
singleton-fibre truths, since the spectrum determines letter
multiplicities. This pays the stated sufficient count for the
marker subclass whenever B>L, even if the actual h=L.
It does not make this estimator uniformly competitive on all
truths or at B=L.

## 7. Evidence and limitations

Run `python3 docs/research/verify_506_gap_markers.py`.
The bounded checks cover the fixed-gap test, deterministic
halving survivor condition, exact oracle reconstruction on
small primitive circles (including sparse-defect words),
placement overlap counts, variance/certification arithmetic,
and bounded exact noisy-statistic expectation. They are finite
evidence only, not an independent proof or end-to-end
simulation at the large sufficient constants.

Remaining obstacles: a marker of degree <=3 need not exist
in general (e.g. primitive full-length m-sequences have no
unique low-degree patterns); the search grows as L^(r-1) for
larger degree, and the B=L budget is not met. This is a distinct
subclass route covering sparse defects at B>L, not a uniform
solution, not an impossibility statement, and not a Lean theorem.

## 8. Independent audit and finite evidence

A separate session-46 worker audited exact PR #543 head
`7c4a3475a382e7d2222bf8b0b392f40b8b717d58`.
Verdict: no blocking mathematical or accounting defect; approved as an
analytical partial result under its explicit hypotheses, not a Lean theorem.
The audit re-derived the concentration and conditional union bounds,
deterministic shared-block survivor argument, rare-marker variance,
reciprocal rounding, four-coordinate placement, sample/work guard,
and adjacent-length benchmark lower bound. Its independent bounded
checks included 62,328 full-alphabet sparse words (h<=9), 3,365,977
placement cases, and exact conditional variance checks on four tiny
instances. The original shipped verifier passed; the present revision
extends its sparse sweep to all three non-background letters (other
backgrounds are obtained by alphabet relabelling). Constants are
intentionally non-practical, as allowed by the fixed-constant
benchmark. The audit does not remove the marker hypothesis, the
near-full band, or the B=L limitation.
