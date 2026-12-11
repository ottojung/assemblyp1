# Linear-degree cross-length marginal collisions at exactly 5% noise (#506)

Status: **independently audited analytical result (restricted scope)**, ChatGPT, 2026-12-11.
An information-theoretic obstruction to a specified moment-only or
coordinate-capped observation model, not a lower bound against all
word-RAM algorithms, not a solution or refutation of milestone 2.

## 1. Statement

In the benchmark of [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md),
for every sufficiently large integer k there are two primitive circular
DNA genomes S,T of lengths m=2^k-1 and 2m, respectively, both with
singleton own-length L-spectrum fibre at common read length L=2k+1,
such that their clean read laws agree on every marginal involving at
most r=floor(k/32) distinct read coordinates. In particular r grows
linearly in L, and for every fixed degree there are such counterexamples.

Their noisy marginals through degree r agree at the exact 5% iid
symmetric substitution channel as well. Thus even with the bound
B=2m, the exact collection of all such population marginals does not
determine genome length within the promised class. An adaptive exact
oracle for these marginals cannot determine it either.

Moreover a randomized algorithm examining at most r distinct
coordinates per read (possibly adaptively, interleaving reads) has
identical transcript laws under S,T for every sample size. It cannot
have success probability >1/2 on both truths.

This substantially strengthens the pair-only obstruction in PR #547.
It concerns arbitrary h/L (here h is exponential in L). It is not a
near-full-length counterexample, and does not exclude empirical
moment statistics computed jointly on full reads: their joint
fluctuations may depend on higher-order information.

## 2. A primitive element with no short sparse relations

Let F=GF(2^k), m=2^k-1, and r=floor(k/32). We need a primitive
element alpha of the multiplicative group of F satisfying

    sum_(j in J) alpha^j != 0                          (A)

for every nonempty J subset of {0,...,2k+2} with |J|<=r.

Each J gives a nonzero binary polynomial of degree at most
D=2k+2, with at most D roots in F. The number of such polynomials
is at most

    sum_(s=1)^r binom(2k+3,s)
       <= 16^r (17/16)^(2k+3)
       < 2^(3k/8+3/8).

The first inequality follows by weighting the binomial expansion
with x=1/16: for s<=r, x^s>=x^r. The strict second inequality uses
(17/16)^8<2 and 4r<=k/8. Thus at most
D * 2^(3k/8+3/8) field elements violate (A).

The multiplicative group of a finite field is cyclic of order m,
so it has phi(m) primitive elements. For odd m, phi(m)>=sqrt(m):
on each odd prime power p^a, p^(a-1)(p-1)>=p^(a/2) since
p-1>=sqrt(p), and phi is multiplicative. Here sqrt(m)>2^((k-1)/2).
As D is linear in k, for all sufficiently large k

    D * 2^(3k/8+3/8) < 2^((k-1)/2) < phi(m).

Consequently at least one primitive alpha satisfies (A). There is
no efficient field-element search claim; this is an existence proof
of a pair of hard truths. The bounded verifier supplies explicit
small examples at degrees 3,4,5 in addition to checks of this
counting inequality for a finite range of k.

A primitive alpha has minimal polynomial of degree k over F2:
otherwise its generated field would have at most 2^(k-1) elements,
and could not contain an element of order m. Its square alpha^2
is primitive too, because m is odd. Hence the k powers
1,alpha,...,alpha^(k-1) form an F2 basis of F, as do
1,alpha^2,...,(alpha^2)^(k-1).

The trace Tr:F->F2 is the sum x+x^2+...+x^(2^(k-1)).
It is F2-linear and not identically zero: its defining nonzero
polynomial has degree <2^k, so it cannot vanish at every field
element. Therefore the bilinear pairing Tr(cx) is nondegenerate
(multiplication by a nonzero c is bijective). In particular, for
linearly independent coefficients c_1,...,c_s in F the map

    x |-> (Tr(c_1 x),...,Tr(c_s x))

has rank s. Every bit pattern has exactly 2^(k-s) preimages
in F, and exactly that many among F minus {0} except the
all-zero pattern, which has one fewer.

## 3. The two words

Embed bits 0,1 as DNA letters A,C. Define on their respective
circular domains

    S[j] = Tr(alpha^j),                    j in Z_m,
    T[j] = Tr(alpha^j a_(j mod 2)),        j in Z_(2m),
    a_0=1, a_1=alpha^2.

The formulas are well defined: alpha has order m and parity is
well defined modulo 2m. For T a uniform start j in Z_(2m)
is equivalently a uniform independent pair (x,b), where
x=alpha^j ranges over F minus {0} and b=j mod 2. This is because
m is odd, so j mod m and j mod 2 give a bijection by the CRT.
For S a uniform start gives uniform x in F minus {0}.

Fix an offset set I subset of {0,...,L-1}, with s=|I|<=r.
The S-read bits at these offsets have coefficients alpha^d
for d in I. The T-read bits, conditional on start parity b,
have coefficients alpha^e_d, where

    e_d=d+2*((b+d) mod 2).

These integer exponents lie in [0,2k+2] because L=2k+1.
They are distinct: e_d has parity d, and within a fixed parity
the additive correction is constant. Thus (A) implies both
families of coefficients are F2-linearly independent.
For each of S and T conditional on either b, the joint
distribution of the s read bits is

    P(pattern u) = (2^(k-s)-[u=0^s])/(2^k-1).

This uses the nondegenerate trace pairing and uniform nonzero x.
In particular it is the same for S and T, and independent of b.
Averaging over b preserves equality. All clean marginals of
degree at most r therefore agree, for every coordinate set,
not only consecutive coordinates or all-one patterns.
At larger degrees the rank argument is not asserted.

## 4. Singleton own-length spectra, including across parity phases

The read length L=2k+1 satisfies L<=m for sufficiently large k.

For S, the first k symbols of a read determine x uniquely by
the basis 1,alpha,...,alpha^(k-1) and nondegenerate trace pairing.
Thus all length-(L-1)=2k windows of S are distinct.

For T consider the first 2k symbols of the read at start (x,b).
The even offsets 0,2,...,2(k-1) give the trace coordinates of
x a_b against the basis 1,alpha^2,...,(alpha^2)^(k-1).
The odd offsets 1,3,...,2k-1 give the trace coordinates of
alpha x a_(1-b) against the same basis. Consequently that window
determines both x a_b and x a_(1-b).

Their ratio is a_(1-b)/a_b: alpha^2 for b=0 and alpha^(-2)
for b=1. These ratios are distinct because alpha has odd order
m>4. Thus the window determines b and then x, hence the start.
All length-(L-1) windows of T are distinct as well.

For any circular word whose length-(L-1) windows are all distinct,
the de Bruijn graph of its L-spectrum is one directed cycle:
each prefix vertex occurs at one start and has one outgoing edge
and one incoming edge, and the original circle traverses all of
them in one cycle. Every competitor with that L-spectrum must
spell an Euler circuit of this graph, so it is a rotation of
the original. The words are primitive (a nontrivial period
would repeat their length-(L-1) windows). This proves singleton
own-length fibre over the full DNA alphabet, not just the binary
subalphabet. It also ensures that their full L-spectra differ
after normalization, as the general identifiability theorem
requires; each has minimum positive mass the reciprocal of
its own length.

## 5. Noisy marginal equality and adaptive observations

The noisy marginal on I is the pushforward of the clean
marginal under the product of the 5% channel kernels on I.
The two clean marginals agree, so the noisy ones do as well.
No inversion, approximation, or asymptotic bias bound is used.

Condition on the independent random seed of an algorithm
that adaptively examines at most r distinct coordinates in
each of n iid reads. Given a possible transcript, query choices
are deterministic functions of previous responses. The
likelihood of that transcript is the product over reads of
the appropriate marginal probabilities on the finally
queried coordinate sets. Those sets have cardinality <=r
and all the factors agree under the two truths. This remains
true for interleaving, data-dependent stopping, and reinspection
(which is deterministic). Equivalently use a stepwise equality
of conditional next-answer laws; positivity of the 5% channel
ensures every queried value pattern has positive probability.
Hence the entire transcript and output laws are identical.
Since the two correct-length output sets are disjoint, their
success probabilities sum to at most one.

The exact-moment-oracle assertion needs only equality of the
population marginals, so any function of those exact values
(including adaptively selected queries and arbitrarily
expensive arithmetic) is equally uninformative. It does NOT
imply indistinguishability of joint empirical estimates made
from the same fully observed reads. Nor does it rule out
selectors exploiting length-dependent higher-degree queries,
e.g. rare-window filtering or direct spectrum estimation.
The restricted lower bound says that a uniformly sufficient
degree cap must grow at least linearly with L on some
infinite sequence of benchmark parameters.

## 6. Evidence and limitations

Run `python3 docs/research/verify_506_linear_degree_collision.py`.
It uses small explicit primitive polynomials to verify the
no-sparse-relation property, trace code construction, distinct
length-(L-1) windows, and equal normalized all-one moments
on every subset shape up to the chosen degree. All binary
labelled marginals follow by inclusion-exclusion; the verifier
also directly enumerates selected labelled patterns in the
small examples. It checks the primitive-element counting
inequality for a finite range of large k. The proof in Sec. 2
is an existence proof for arbitrarily large k; the verifier
does not construct the exponential-size genomes at k>=128.

This is a new restricted obstruction with an explicit growing
degree, not a general word-RAM or sample lower bound. It
does not solve the full-read B=L bottleneck or rule out the
uniform 5% algorithm. Independent mathematical audit of exact PR #549 head
`63bd0fdd9e3c65a390a61d66b6fb6f5b3fdd9453` passed within the
stated scope. The auditor independently checked primitive-element
counting, trace nondegeneracy, the parity parametrization, distinct
length-(L-1) windows, all claimed marginal equalities and the
adaptive coordinate-capped transcript argument. The committed
verifier and independent finite-field checks (including all five
explicit field examples and counting checks through k=4096) passed.
No Lean or manuscript promotion; no uniform impossibility claim.
