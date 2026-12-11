# Block-histogram compression barrier at full read length and 5% noise (#506)

Status: **independently audited analytical result (restricted scope)**, ChatGPT, 2026-12-11.
A restricted statistical/computational-model obstruction, not a lower
bound on general word-RAM time, not a refutation of the uniform target,
and not a Lean or manuscript result.

## 1. Question and statement

In the benchmark of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md), the
full-read boundary B=G=L is difficult even for the two-defect family.
A natural attempt to remove the per-read FFT logarithm is to fold
the noisy read into a shorter vector, e.g. sum symbols in each
residue class, and process only that vector. The following argument
rules out a broad version of this idea at the sharp sample budget.

Let L>=9 and d in {1,...,M}, M=floor((L-1)/2). The genome S_d is
C at positions 0,d and A elsewhere on the length-L circle.
The S_d are distinct primitive rotation classes and have singleton
own-length L-spectrum fibres (full reads). Any nontrivial repetition
factor would divide the two C counts, requiring the excluded
antipodal spacing.

A block-histogram algorithm receives n iid noisy length-L reads.
Before observing the current read, it chooses a partition of its
L positions into b_j>=1 nonempty blocks; the choice can depend on
its independent random seed and all previous read histograms.
It receives only the noisy DNA-letter count vector of each block.
It may apply arbitrary computation to all observed histograms and
choose subsequent partitions adaptively. Equivalently it may
receive any statistic invariant under arbitrary independent
within-block permutations, because a histogram determines every
such statistic. We count b_j as the number of blocks, not the
number of scalar words in a particular encoding.

**Claim.** There is an absolute c>0 (at 5% noise) such that any
such algorithm with maximal rotation error at most delta=2^-t,
t>=3, must satisfy

    (1/M) sum_d E_d[sum_(j=1)^n b_j]
        >= c L^2 (t + log L).

In particular, if every partition has at most b blocks, then

    n >= c L^2 (t + log L)/b.                      (1)

This holds with no bound on subsequent computation, arbitrary
partitions (not necessarily contiguous or balanced), and
adaptation across reads. At n=O(L(t+log L)), it requires a linear
number of blocks on average under a uniform truth. In particular,
a uniform o(L)-bin folding scheme cannot meet the sharp full-read
minimax sample scale. The comparison uses the full-read upper
bound in the [archived full-length upper-bound candidate](../../archive/research/notes/issue-506-20261208/full-length-noisy-sharp-506.md),
or just the benchmark-scale two-defect estimator in the sparse
correlation note. The lower bound (1) itself needs neither upper
bound.

This model does NOT cover partitions chosen after seeing the
current raw read, adaptive observations/refinements inside a
read, general linear sketches (including signed projections),
or algorithms retaining arbitrary position-sensitive information.
It gives no general superlinear time lower bound.

## 2. Full-read likelihood ratios

Use the same channel notation as
[sparse-offset-obstruction-506.md](sparse-offset-obstruction-506.md),
Sec. 5. Let P0=K_A^{tensor L}, K_A the all-A output-letter
law, K_C the output law of C, and

    R(y)=K_C(y)/K_A(y), Z(y)=R(y)-1,
    rho=1/57, v=E_0[Z^2]=45472/855.

At the fixed 5% substitution rate, R takes values 1/57,57,1,1;
under P0 the independent Z_i are centered. For the law P_d
of one noisy full read from S_d, averaging its latent shift gives

    B_d=dP_d/dP0
       = 1 + (2/L) sum_i Z_i + F_d/L,
    F_d = sum_(i in Z_L) Z_i Z_(i+d).

Every product R_i R_(i+d) is at least rho^2, so B_d>=rho^2.
For d in the specified half range, the L unordered pairs
{i,i+d} are distinct, and form a simple 2-regular graph on the
L positions. (Cycles of different lengths are allowed.)

Fix a partition Pi={B_1,...,B_b} of Z_L. Write s_a=|B_a|.
Let H be the block histograms, and use Q_d and Q0 for their
laws under P_d and P0. The density of Q_d relative to Q0 is
E_0[B_d | H], hence at least rho^2. The linear term in B_d is
independent of d and is measurable with respect to H. Thus for
any two different spacings d,e,

    KL(Q_d || Q_e)
      <= chi^2(Q_d,Q_e)
      <= (rho^(-2)/L^2) E_0[(E_0[F_d-F_e | H])^2].        (2)

The conditioning here is under the reference iid all-A law,
not under the truth or an estimated noisy consensus.

## 3. Exact projection onto block histograms

For a<=c let E_ac denote all unordered pairs of distinct positions
with one endpoint in B_a and the other in B_c (both in B_a when
a=c). These disjoint sets partition all unordered pairs. Set

    N_ac = s_a s_c         (a<c),
    N_aa = s_a(s_a-1)/2,
    U_ac = (1/N_ac) sum_({i,k} in E_ac) Z_i Z_k  (N_ac>0).

Under the reference iid law, given H all coordinate permutations
within each block are equally likely. For any pair {i,k} in
E_ac the conditional expectation E_0[Z_i Z_k | H] equals U_ac.
Indeed U_ac itself is determined by the histograms: for a<c
the numerator is the product of the two block sums, and for a=c
it is one half of (block sum)^2 minus the block sum of squares.

Let m_d(ac) be the number of lag-d edges in E_ac. Then exactly

    E_0[F_d | H] = sum_(ac:N_ac>0) m_d(ac) U_ac.

For two distinct unordered pairs the corresponding products
of centered independent Z variables are orthogonal in L^2(P0):
at least one coordinate appears exactly once in their product.
Each pair-product has squared norm v^2. Consequently different
U_ac are centered and pairwise orthogonal even if their block
indices overlap; E_0[U_ac^2]=v^2/N_ac. This gives

    E_0[(E_0[F_d-F_e | H])^2]
       = v^2 sum_(ac:N_ac>0) (m_d(ac)-m_e(ac))^2/N_ac.   (3)

This is an exact identity for every partition.

## 4. Combinatorial bound independent of balance

The 2-regular lag graph gives m_d(ac)<=2 min(s_a,s_c) when
a<c and m_d(aa)<=s_a. For a<c with m=m_d(ac),

    m^2/N_ac <= 2m/max(s_a,s_c)
             <= m(1/s_a+1/s_c).

For a=c with s_a>=2,

    m^2/N_aa <= 2m/(s_a-1)
              <= 4m/s_a = 2m(1/s_a+1/s_a).

For singleton blocks N_aa=0 and m_d(aa)=0, so omit those terms.
In either case the upper bound is at most twice the sum of
reciprocal endpoint-block sizes over the corresponding edges.
Summing over all lag-d edges,

    sum_(ac:N_ac>0) m_d(ac)^2/N_ac
       <= 2 sum_({i,k} lag-d edge)(1/s_block(i)+1/s_block(k))
       = 4 sum_(i in Z_L) 1/s_block(i)
       = 4b.                                             (4)

There are exactly two edges incident to every position, which
justifies the middle equality. No balance or geometric property
of the blocks is required.

Since m_d,m_e are nonnegative, (m_d-m_e)^2<=m_d^2+m_e^2.
Equations (2)--(4) prove the uniform one-read bound

    KL(Q_d || Q_e) <= C b/L^2, C=8 rho^(-2) v^2.           (5)

The bound also applies to any (possibly randomized) processing
of H by data processing. Constants are deliberately unoptimized.
For b=L it has the correct order of the known full-read KL
upper bound; for b=o(L) it quantifies the information lost by
symmetrizing the coordinates.

## 5. Adaptive experiments, confidence, and number of hypotheses

Include the algorithm's independent seed in the transcript, and
condition on past transcripts. The partition chosen for the next
read is then the same function of the observed history under
either truth. The next raw read is independent of that history.
The conditional histogram laws thus obey (5). The KL chain rule
gives the directed bound for the whole transcript laws T_d,T_e:

    KL(T_d || T_e) <= C/L^2 E_d[sum_j b_j].                 (6)

If an algorithm stops early, pad by deterministic stop symbols
with b_j=0, which contribute no KL; the same proof applies.
This is why within-read adaptive partition choices are not
assumed here.

Let D be uniform on the M spacings, and T the transcript. By
convexity of KL in its second argument,

    I(D;T)
       = (1/M) sum_d KL(T_d || (1/M)sum_e T_e)
       <= (1/M^2) sum_(d,e) KL(T_d || T_e)
       <= C/L^2 (1/M)sum_d E_d[sum_j b_j].

An output that is a correct rotation of S_d identifies d. Map
arbitrary other outputs to a fixed guess to obtain an M-valued
decision with error no larger than the rotation error. Fano's
inequality yields

    I(D;T) >= (1-delta) ln M - ln 2.

For M>=4 and delta<=1/8 this is >=(3/8) ln M, which is
Omega(log L) uniformly for L>=9. This proves the log L term.

For any d choose an e!=d. The two disjoint correct output sets
give a binary test with maximal error <=delta. By the
Bretagnolle--Huber bound,

    KL(T_d || T_e) >= ln(1/(4delta)) = (t-2) ln 2.

Together with (6), this bounds E_d[sum_j b_j] from below
for every d by a positive constant times L^2 t. Averaging
and taking the larger of the two lower bounds proves the sum
form in Sec. 1 (changing the absolute constant by at most two).
If all b_j<=b, then sum_j b_j<=nb, proving (1).

Thus if n<=K L(t+log L) with fixed K, the expected average
number of blocks per read under a uniform truth is >=cL/K.
Even a scheme doing full transforms on a vanishing fraction
of reads and retaining only o(L) block histograms on the rest
cannot attain that budget in this restricted model. Reading
all coordinates and forming a short sketch in O(L) time does
not avoid this statistical information loss.

## 6. Exact additional obstruction for residue-class folding

When b divides L, take the partition B_a={i:i mod b=a}.
For spacings d,e with d=+e or -e modulo b, the two histogram
laws are identical. Conditional on the uniform starting
position of the defects, their block labels form the unordered
multiset {a,a+d mod b}, with a uniform. The same multiset law
holds for e. Within a fixed block, iid substitutions make its
letter histogram depend only on the number of C defects in it;
given those block assignments, histograms of different blocks
are independent. Thus their joint laws agree exactly. This
argument covers d or e divisible by b (both defects in one block).
It does not require the asymptotic KL bound.

A single fixed fold therefore cannot distinguish all spacings
when multiple spacings have the same folded distance. Varying
partitions can avoid this particular exact collision, but the
adaptive bound (1) still applies if they are all small histograms.

### Uniformly randomized positions incur a stronger loss

**Independently audited analytical corollary.** If each partition is
uniformly shuffled conditional on the past and its chosen block sizes,
with at most `b` blocks, then `n = Omega(L^3(t + log L)/b^2)`. The shuffle
is fresh before each read. A single uniformly shuffled partition
drawn independently of the truth and reused for all reads satisfies the
same bound when the error probability includes the partition draw.
This rules out a smaller class than (1), including exchangeable random
hashing of positions into a fixed number of bins.

Fix distinct half-range lags `d,e` and write `a_u` for the coefficient of
unordered pair `u` in the contrast `F_d-F_e`. The lag graphs are disjoint
and each is 2-regular. Thus `S = sum_u a_u^2 = 2L`, every vertex has signed
degree zero, and `sum_u a_u = 0`. Summing over *ordered* distinct pairs of
edges sharing a vertex gives `-2S`: expand the square of the signed degree
at each vertex and subtract its diagonal. Summing over ordered disjoint
pairs gives `S`, since the sum over all ordered distinct pairs is `-S`.

For one block-pair cell of size `N>0`, let `p = N/binom(L,2)` be the
probability that a given edge lands in the cell. Under a uniform shuffle,
the joint probabilities that two distinct edges both land in the cell
depend only on whether they share a vertex. Write these probabilities as
`q_shared` and `q_disjoint`. The expected square of the lag-count contrast
in that cell is exactly `S(p - 2q_shared + q_disjoint)`, at most `2Sp`
because `0 <= q_disjoint <= p` and `q_shared >= 0`. Divide by `N` and sum
over the at most `b(b+1)/2` nonempty cells in (3). The expected normalized
projection energy (dividing out `v^2`) is at most
`4b(b+1)/(L-1)`. By (2) the conditional KL of the partition and histogram
is therefore at most `C' b^2/L^3`: the partition itself has the same law
under either truth given the observed history and sizes. Chain this bound
over reads and apply the same Fano and binary testing arguments as in §5.
For one pre-drawn partition used throughout, condition on that partition,
apply (2) to the `n` iid histograms, then average once over the partition.

The shuffle condition is on the entire position assignment, not merely
on random labels for fixed blocks. Structured or history-selected position
assignments need only satisfy (1). The corollary gives no restriction on
position-sensitive sketches outside the histogram model.

## 7. Bounded evidence and remaining gap

Run `python3 docs/research/verify_506_block_histogram_barrier.py`.
The verifier exhaustively checks the combinatorial projection
bound for all partitions of small lengths, checks the exact
conditional-expectation identity and chi-square bound by
enumerating all noisy reads in several tiny examples, and
checks residue-fold equality of the compressed distributions. It also
checks the exact average projection formula over all set partitions
for 129 combinations of block sizes and lag pairs at `5 <= L <= 8`.
These are finite arithmetic checks, not a proof of the general
result or an end-to-end assembly test.

This result excludes a tempting route to amortize FFT costs
by folding each read into a short positive histogram vector.
It does NOT exclude low-precision full transforms, signed
linear sketches, learning a useful partition from the current
read, arbitrary offline algorithms, or any other general
linear-time reconstruction. The strict O(nL) full-read
two-defect algorithm remains open. Milestone 2 is not solved.
Independent audit at exact PR #548 head
`f6eea5b66981736d79680c40074e00dc571c08f4` passed. The auditor
re-derived the likelihood expansion, orthogonal projection,
degree bound, adaptive KL chain rule, Fano/Bretagnolle--Huber
bounds and fold collisions. The bundled verifier reproduced all
26,439 partition cases, 100,169 lag cases and 33,537 histogram
cells. Independent checks included 10,496 direct latent-shift
likelihood identities and a finite adaptive two-read experiment.
These are a mathematical audit and finite checks, not a Lean
proof or an unrestricted computational impossibility theorem.

Independent audit of the uniform-shuffle corollary at exact head
`8e60f865da9933df4c3c92c42e7b69f540513ae9` passed. The reviewer
re-derived the signed edge-pair cancellations, the average projection
bound, the KL chain rule for fresh conditional shuffles, and the
joint-transcript bound for a reused partition. All 129 exact shuffle
cases reproduced. The reused-partition result averages the error over
the partition draw.
