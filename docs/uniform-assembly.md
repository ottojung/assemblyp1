# Uniform assembly complexity — research note for #483

This note treats read length L as a variable, not an asymptotic constant.
The input is n explicit oriented length-L reads, known genome length G>=L,
and, in the noisy model, a fixed known rational substitution probability e.
Output is an explicit circular word of length G. We use a word-RAM capable
of addressing the input/output and holding counters, and, for randomized
algorithms, generating independent fair random bits. All integer arithmetic
on a constant number of words costs constant time. Constants may depend
on the fixed rate, not on L. No compressed input/output or sublinear-time
assembly is proposed. The proofs are analytical research results, not
Lean-certified complexity theorems. The main manuscript is unchanged.

## 1. Exact ML is NP-hard — even at fixed positive substitution rates

### 1.1. Error-free decision and optimization

Vassilevska (2005), Corollary 1, explicitly establishes hardness of
approximation of Shortest Common Superstring on equal-length binary strings
(https://www.cs.cmu.edu/~virgi/superstringpaper2.pdf). In particular its
length decision version is NP-hard. Given m binary strings w_i of common
length l, and a target K, use A,C for their alphabet. Nontrivial instances
have 2<=l<=K<=ml; other cases can be decided directly. Add marker T^l and
set G0=K+l. A linear superstring of length <=K can be padded with A to
length K and followed by the marker to give a feasible circle. Conversely
cut out any occurrence of T^l from a feasible circle. No binary read
crosses this block, so deleting it and any other nonbinary symbols yields
a binary superstring of length <=K.

Every observed read has positive error-free probability exactly when it
occurs in the candidate. Thus positive maximum likelihood is equivalent
to a yes-instance. The decision problem with G polynomially bounded by
the explicit read input (or G in unary) is in NP: a candidate length-G
word is a polynomial-size certificate and every circular occurrence can
be checked in polynomial time. It is NP-complete. A polynomial-time exact
optimizer would decide it by checking the returned candidate. Even a
promised-feasible optimizer with a polynomial time bound on promised
inputs would suffice: run it up to that bound and verify the returned
candidate; no no-instance can produce a valid certificate. This proves
NP-hardness of exact optimization, not an unconditional exponential
time lower bound. All read lengths in each constructed instance agree.

### 1.2. Fixed positive noise: a robust encoding

**Theorem (analytical).** For every fixed rational e with 0<e<3/4,
exact known-length ML optimization is NP-hard, with variable equal
read length, in the independent symmetric substitution model. Its
rational-threshold decision version (on polynomially bounded G) is
NP-complete. This includes the fixed practical rate 0.003; the rate
does not shrink as instance size grows.

Proof. Use the same original reads w_1,...,w_n, including the T^l marker
(n=m+1), and the original circular length G0=K+l. For a positive
integer B encode each original symbol x in {A,C,T} as G^B x^B,
where G in the block denotes the fourth nucleotide, not genome length.
Call this encoding E_B. Encoded read length R=2Bl and target length
N=2BG0. Let h be a mismatch tolerance and require B>4h and B>nh.
The following decoding lemma is the essential step.

**Robust circular spelling lemma.** If a circle of length N contains,
for each encoded read E_B(w_i), a length-R window within Hamming
distance h of it, then there is an original circle of length H<=G0
containing all the w_i, including the marker.

Choose one such start per read, sort cyclically (allow coincident starts),
and consider consecutive starts with lifted forward gap Delta, including
the wraparound gap. The gaps sum to N. If Delta>=R, set g=floor(Delta/(2B))
>=l; no overlap is required for this pair. If Delta<R, the overlapping
portions of the two encoded reads disagree at at most 2h positions:
each agrees with the same underlying circle except at at most h
positions in its own window.

When overlap length R-Delta>=B, compare the first B delimiter symbols
of the later read to the earlier read at offset Delta. Its pattern
alternates B delimiter and B nondelimiter symbols. The number of
nondelimiters in that length-B segment is precisely the distance of
Delta from a multiple of 2B. Hence this distance is <=2h. When
R-Delta<B, the entire overlap compares the final payload of the
earlier read against the initial delimiter of the later one. Its
length is at most 2h, and Delta is within 2h of R, a multiple of
2B. In both cases round Delta/(2B) to the nearest integer g, so
|Delta-2Bg|<=2h; the nearest integer is unique by B>4h.

If g<l, compare payload blocks with original indices j and j-g,
for every g<=j<l. The two blocks overlap by at least B-2h>2h
physical positions. Different original symbols would disagree at all
these positions, contradicting the overlap mismatch bound. Therefore
w_i[g:] = w_(i+1)[:l-g]. This also handles g=0 and coincident starts.
For g>=l the constraint is empty.

Let H=sum g over the cyclic pairs. Each g<=Delta/(2B)+h/B, so
H<=G0+nh/B<G0+1, and H<=G0 since integral. If any nonoverlap
gap occurs then H>=l; otherwise all gaps are rounded with absolute
error <=h/B, so |H-G0|<1 and H=G0>=l. Place the original reads
at cumulative integer gaps around a circle of length H. Their
prescribed symbols agree on overlaps: on a periodic lift to the
integer line, any position covered by two equal-length intervals
is covered by all intermediate intervals, so consistency follows
by chaining the consecutive overlap equalities. Fill uncovered
positions arbitrarily. This proves the lemma, including wraparound.
Cut out the marker and delete other nonbinary symbols as in 1.1.
The resulting binary superstring has length <=H-l<=K.

Now let u=1-e and r=(e/3)/u<1. Choose a fixed positive integer c
with r^c<=1/2. For explicit polynomial parameters let

    M=16 c n^2 G0,   h=c n M,   B=8 n h,   N=2B G0=M^2.

Then B>4h and B>nh. Since M>2 log_2 M, r^(h+1)<=2^(-nM)<N^(-n).
These choices are deliberately large but polynomial in the original
input size for the fixed rate. If the original instance is feasible,
its encoded circle contains every encoded read exactly. Each read
probability is at least u^R/N, so the ordered product likelihood
is at least T=(u^R/N)^n.

If a candidate lacks a window within h mismatches of any encoded
read, that read has probability at most u^R r^(h+1); every other
read has probability at most u^R. Its product likelihood is strictly
less than T. If the original instance is infeasible, the decoding
lemma forces every candidate to lack at least one such approximate
occurrence. Thus maximum likelihood >=T iff the original instance
is feasible. The multiset likelihood differs by a known positive
candidate-independent factor, so use its corresponding threshold
if desired. The rational T and its multiset counterpart have
polynomial bit length. Exact evaluation on a proposed candidate
uses polynomially many rational operations on polynomial-bit
integers (n,R,N are polynomial in the reduction input), giving NP
membership under the stated length bound. An exact optimizer would
decide the threshold problem. QED.

This proof does not handle fixed rates >3/4 (where exact matches
are less probable than mismatches). At e=3/4 the objective is
constant and trivial. Earlier input-dependent positive-rate
hardness follows as a weaker special case. The robust reduction
is implemented in algorithms/hardness_reduction.py, including the
constructive approximate-occurrence decoder. It is a proof
construction, not a claim of practical reduction size.

## 2. Deterministic uniform-linear reconstruction, clean reads

Scan reads into a four-way trie; retain the observed words and integer
counts m_x. For every observed x round G m_x/n to nearest integer,
ties upward; unseen coordinates are zero. Build the de Bruijn graph
of nonzero rounded words (vertices are prefix and suffix strings,
interned by separate trie). Check all counts nonnegative, total G,
balance and connected support; output an Eulerian spelling by
Hierholzer, or A^G if the check fails. For empty input use A^G.
Do not enumerate the read universe. The implementation is
algorithms/uniform.py.

The trie scan and interning endpoints cost O(nL); rounding uses
O(log(n+G)) bit integer counters and constant-word operations.
There are at most n observed words. Traverse exactly G edges or
fewer on invalid input, and write G characters. Total O(nL+G)
worst-case word operations with no hidden L-dependent constant.

For the clean law p, write p_hat as the empirical frequency vector
in R^(4^L), and let Z=||p_hat-p||_2. Independence gives

    E Z^2 = (1-||p||_2^2)/n <= 1/n.

Hence E Z<=1/sqrt(n). Replacing one draw changes p_hat by at most
sqrt(2)/n in L2 and changes Z by no more than this. McDiarmid's
bounded differences inequality yields

    P(Z >= 1/(2G)) <= exp(-n/(16G^2)), if n>=16G^2.

Indeed E Z<=1/(4G) in that regime, and the sum of squared
bounded-difference constants is 2/n. On the complementary event
every count is strictly within 1/2 of its correct integer.
If the clean fibre is a singleton, every Eulerian spelling is
the truth modulo rotation. This proves the displayed failure
bound, uniformly in L. It is a bound on probability over iid
draws, not an exact risk formula.

### 2.1. ML has a matching uniform clean sample-complexity bound

Here is a sharper argument than a union over spectra. Suppose all
empirical scaled frequencies x_i=G m_i/n differ from true counts
c_i by less than 1/4. Then every true positive count has a
positive observation count, and absent true words have zero
observations almost surely. Consider maximizing the clean
log-likelihood over ALL nonnegative integer count vectors of sum G,
even dropping de Bruijn constraints.

For a true count c>=1, the marginal objective gain of adding a
copy, after multiplying the objective by G/n, is

    x log((c+1)/c) < (c+1/4) log(1+1/c) <= 1.

The final inequality follows by the trapezoid upper bound on
the integral of the convex function 1/t from c to c+1:
(c+1/4)(1/c+1/(c+1))/2 <=1 for c>=1.
For a true count c>=2 the marginal loss from deleting a copy is

    x log(c/(c-1)) > (c-1/4) log(c/(c-1)) >=1,

using the midpoint lower bound log(c/(c-1))>=1/(c-1/2).
Deleting the last copy of a positive observation makes the
objective minus infinity. Adding copies of absent words has zero
gain. Further additions only decrease marginal gains; further
deletions only increase marginal losses, by concavity of log.
Any different vector of sum G moves equally many units out of
some coordinates and into others, so strictly decreases the
objective. Thus the true spectrum is the unique ML spectrum
even over the larger unconstrained domain. For a singleton
fibre the true rotation class is the unique ML class.

The same concentration argument with margin 1/(4G) and
n>=64G^2 gives P(strict ML failure)<=exp(-n/(64G^2)).
In particular neither clean algorithm needs a log G or
4^L factor in its sufficient sample bound.

### 2.2. Matching minimax lower bound (uniform in L)

For G>=4L and m=floor(G/2), compare A^m C^(G-m) and
A^(m+1) C^(G-m-1). Both have singleton fibres: marginal
2-mer counts force one AC and one CA, hence exactly one
run of each base; 1-mer counts force the run lengths.
They differ only by one count in each of A^L and C^L.
The smaller count of either constant word is at least G/4,
and all boundary words have the same counts. For their clean
laws P,Q, chi-square divergence <=8/G^2. Consequently their
Hellinger affinity rho>=1-4/G^2. A common stochastic noise
channel cannot reduce affinity by Cauchy--Schwarz on each
output coordinate. Affinity tensorizes over independent reads.
For any estimator (randomized or deterministic), the larger
of its errors on the two truths is at least
(1-sqrt(1-rho^(2n)))/2 >= rho^(2n)/4 >= exp(-16n/G^2)/4.
The first inequality is the binary-testing bound using
TV<=sqrt(1-rho^(2n)); the last uses log(1-x)>=-2x for
x<=1/2. Thus n >= (G^2/16) log(1/(4delta)) is necessary
for a uniform error guarantee delta<=1/8. Constants are
independent of L and rate. Together with 2.1 this proves
Theta(G^2 log(1/delta)) minimax sample complexity for both
clean algorithms, uniformly for G>=4L. It does not resolve
the dependence on noise, or all length regimes.

## 3. Randomized uniform-linear reconstruction, noisy reads

Full inverse tensor evaluation requires enumerating 4^L words.
Instead we can sample a single signed pseudo-read per observation.
The idea of stochastic signed inversion is related to the
quasiprobability method for probabilistic error cancellation,
e.g. https://quantum.cloud.ibm.com/learning/en/courses/tools-for-quantum-advantage/error-mitigation .
Here the channel and the estimation target are classical DNA words.

Let lambda=1-4e/3 !=0. The inverse base matrix has diagonal
(1-e/3)/lambda and off-diagonal -e/(3lambda). Define

    s=(1+2e/3)/|lambda| >=1.

Given observed nucleotide y, draw x with probability
(1-e/3)/(1+2e/3) if x=y, and (e/3)/(1+2e/3) for each other x.
Attach the sign of the corresponding inverse matrix entry.
Independently do this at each read position, obtaining x and
product sign sigma. The vector W=s^L sigma e_x (where e_x
is a coordinate unit vector) has conditional mean exactly the
column of the inverse tensor channel corresponding to y.
Therefore E W=p, the original clean law, and ||W||_2=s^L.
This is unbiased signed estimation, NOT a claim that one
randomly corrected read is necessarily a true read.

Generate one signed pseudo-read per input read. Count signed
multiplicities in a trie, multiply by G s^L/n, round, validate,
spell or fall back exactly as in section 2. It is sparse:
unseen pseudo-read coordinates have estimate zero, no matter
how large the ambient read space is. This works on both sides
of the singular rate, including e=1, with the sign of lambda
incorporated at each position.

### 3.1. Statistical guarantee

For Z=||n^(-1) sum W_i-p||_2, independence gives
E Z^2<=s^(2L)/n. The replacement bound is 2s^L/n.
McDiarmid therefore gives, for n>=16G^2 s^(2L),

    P(Z>=1/(2G)) <= exp(-n/(32G^2 s^(2L))).

This yields correct spectrum and, for singleton fibres, correct
genome except on the bad event. The implemented capped sampler
has one additional failure probability <=exp(-nL/2), as proved
below. Consequently the implemented algorithm satisfies

    P(failure) <= min(1, exp(-n/(32G^2 s^(2L))) + exp(-nL/2))

in the stated sufficient-sample regime. It achieves exponential
recovery for every fixed G,L and informative rational rate.
A sufficient n is O(G^2 s^(2L) log(1/delta)) with absolute
constant in the displayed regime. The clean case uses the
stronger deterministic bound of section 2. The extra s^(2L)
penalty is not known to be minimax-optimal as L varies. Even
full deterministic inverse estimation has an upper bound with
|lambda|^(-2L) in place of s^(2L); do not claim equality with
ML's sharp error exponent or its noise-dependent minimax risk.

### 3.2. Uniform worst-case runtime, including randomness and integers

Write fixed e=a/b in lowest terms. To sample each base, draw
uniform integer in [0,3b+2a), assigning 3b-a labels to the
observed base and a labels to each alternative. Use
ceil(log2(3b+2a)) fair bits per attempt, rejecting out-of-range
labels. Each attempt succeeds with probability at least 1/2.
The accepted labels are independent uniform labels. Cap the
total number of attempts across nL positions at 4nL and
fall back if exhausted. Coupling to an unlimited independent
bit stream, exhaustion implies fewer than nL successes in
4nL independent Bernoulli trials; Hoeffding bounds its
probability by exp(-nL/2). This makes worst-case random-bit
work O(nL), not merely expected linear time.

For e>0, s>1. Choose a fixed integer d with s^d>=2.
If L>d*bit_length(n), return the fallback after validation.
This guard never fires in the nonvacuous sample regime
n>=16G^2 s^(2L): that regime implies log2 n>=2L/d.
On the other paths L=O(log(n+1)) with rate-dependent constant,
so (3b+2a)^L and |3b-4a|^L have O(log(n+G+1)) bits.
They can be formed using O(L) constant-word multiplications
and exact rounding uses constant-word arithmetic. The trie
and graph operations are as in section 2, O(nL+G).
If e=0 no power computation is needed. The singular rate
returns a fallback and carries no identifiability guarantee.
Thus total worst-case runtime is O(nL+G), uniformly in L,
on a random-bit word-RAM with fixed rational e. The guard
is essential to the stated arithmetic bound when n is small.
Python is a runnable reference, not a formal model of
constant-word arithmetic or independent physical random bits.

## 4. Bayesian versus asymptotic optimality

Under a uniform prior on the length-G rotation classes and
zero-one loss, a MAP decision is an ML maximizer. Thus no
estimator has strictly smaller prior-averaged risk than ML
at any fixed n. This is not a pointwise dominance claim
for every truth, and nonuniform priors yield MAP rather than
ordinary ML. Bayes optimality is a finite-sample property;
matching minimax sample-complexity order or exponential
consistency does not imply identical decisions or risks.

A computational corollary is worth making explicit. Suppose a
deterministic polynomial-time reconstruction rule were Bayes-optimal
under this uniform prior for every G,L,n. Because the sample space
is finite, equality of prior-averaged risk requires it to output a
posterior maximizer on every observation of positive marginal
probability: any nonmaximizing choice on such an observation gives
a strictly positive contribution to excess risk. In the clean model
these observations are precisely the feasible inputs, and the
promised-feasible hardness argument in 1.1 applies. At any fixed
0<e<3/4 every observation has positive marginal probability, and
the hardness reduction in 1.2 applies directly. Therefore universal
finite-sample uniform-prior Bayes optimality in deterministic
polynomial time would imply P=NP. The same implication holds for
randomized rules with bounded worst-case polynomial running time
using independent fair random bits: Bayes optimality forces every
positive-probability terminal bit transcript on each feasible input
to give a maximizer, so fixing all bits to zero yields a deterministic
polynomial-time optimizer on the promised domain. This does not
assert hardness for a prior restricted to identifiable genomes, or
an unconditional positive lower bound on the excess risk. It
separates universal exact Bayes optimality from the asymptotic
minimax-order guarantee proved here.

For a concrete strict gap take G=4,L=2, clean observed sample
consisting only of AC. The uniform algorithm rounds AC's
count to four, fails balance, and returns AAAA, which assigns
zero probability to the observation. ACAC assigns probability
1/2 and is a maximizer (every AC transition requires a return
to A, so at most two occurrences). This sample has positive
prior probability. Thus the reference direct algorithm is
strictly worse in uniform-prior Bayes risk for this experiment,
despite matching the clean minimax sample-complexity order.
There is even a sharp asymptotic contrast for this reference rule.
For any even G>=4 and L=2, let S=(AC)^(G/2).
Each of AC and CA has count G/2, and attaining that count for
either word forces the entire circle to alternate. Every nonrotation
has strictly fewer of both. Hence exact ML uniquely recovers S on
every nonempty sample from S, while the direct estimator returns
A^G on a sample consisting entirely of AC (probability 2^(-n)).
The direct rule has a finite failure exponent on this truth while
ML has zero failure at all n>=1. This works also for G>=4L.
One could improve fallback behavior, but these are witnesses
for the implemented algorithm, not lower bounds on all efficient
estimators.

## 5. Secondary parameterized work and unresolved questions

The separate fixed-length note and implementation give an
exact optimizer using bounded Graver directions and certified
log comparisons, with a computable L-dependent factor.
They address the secondary parameterized question, not the
uniform-linear target. The fixed-rate hardness theorem in
section 1 does not contradict them. The explicit secondary bound is 2^{O_b(L 16^L)}(nL+G+1), with
proof in the fixed-length note. The fixed-L deterministic rounding probability bound and spelling
implication are kernel-checked in [DirectSpectrumRecovery.lean](../AssemblyP1/DirectSpectrumRecovery.lean).
The uniform-L proofs above, including randomized inversion and the
robust hardness reduction, are analytical. We make no claim of
uniform L-dependent minimax optimality under noise, of
NP-hardness at fixed rates >3/4, or of polynomial-time
algorithms that match every finite-sample ML decision.
No new main manuscript section or change to the abstract
or previous theorem statements is proposed.

References: Vassilevska (2005), cited above; Colin McDiarmid,
*On the method of bounded differences* (1989), and e.g.
https://web.stanford.edu/class/stats300b/Slides/06-concentration.pdf
for its statement; the existing AssemblyP1 structural and
noisy channel theorems. The proof of the signed sampler
and robust encoding above is specific to the current model.


## Reproduction

Run `PYTHONDONTWRITEBYTECODE=1 python3 scripts/verify_uniform_assembly.py`
from the repository root. The verifier independently checks overlapping
encoded reads at all offsets on small instances, constructs noisy
shifted occurrences and decodes them, checks the sparse algorithm at
read lengths up to 300, tests the exact integer-score margin on
small count vectors, and verifies signed sampling expectations with
exact rational arithmetic. It also exercises the capped sampler and
seeded noisy examples. Tests support the proofs but do not replace them.
