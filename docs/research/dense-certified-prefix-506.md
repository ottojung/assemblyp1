# Certified likelihood prefixes in the dense regime at 5% (#506)

Status: **independently audited analytical result**, ChatGPT, 2026-12-11 UTC.
The first audit of `121d82e` found two repairable lap-closure gaps and
thin verifier coverage; the follow-up audit approved the corrected lap
argument and selector at `00e2dad`, and `7238a89` adds the tight-band
derivation and comparable-law checks. Depends on the audited monotone
rounded-chain reduction of PR #550. This is a positive partial result, not a uniform
solution for all read lengths and genome lengths or a Lean theorem.

## 1. Statement

Use the controlling [#506 benchmark](joint-input-linear-goal-506.md),
including the unknown length and ceiling, exact 5% noise, primitive
singleton own-length spectrum and unrestricted minimax comparator.
Let h be the true length, V=3307/3136, D=4^L and

    K=ceil(L sqrt(V^L)).
    h >= 64K,       h^4 >= D K^2.                         (dense)

There is a candidate deterministic length-blind estimator, with
O(nL+L) worst-case bounded-word work on every input, such that for
every B>L and t>=3 it succeeds with probability >=1-2^-t on all
truths h<=B satisfying (dense) when

    n >= C N*(B,L,1/20,2^-t).

C is absolute. Unlike #550 there is no assumption on the number,
sizes or periods of heavy cycles. The dense restriction is essential
to the present construction and includes a regime exponential in L.
The conclusion compares against the unrestricted minimax benchmark,
not a subclass-specific minimax. It does not assert an explicit
formula for N* or the sharp B=L boundary.

The two ingredients are (i) closure of the rounded candidate chain
under heavy-cycle lap changes within the singleton-fibre class and
(ii) a deterministic finite-list selector using pointwise comparable
laws. The selector certifies prefixes rather than assuming the
length ceiling or running ordinary ML over an unlimited list.

## 2. More precise dense coarse stage

Take U as in [monotone-lap-certificate-506.md](monotone-lap-certificate-506.md),
largest integer with C0 U^4 t <= nL, where C0 is a fixed sufficiently
large integer. Guard U>=L, n>=4, canonical confidence t in [3,n],
and D<=n/4 before dense allocation. Compute K by integer binary
search comparing squares with L^2 V^L; guard U>=64K. All searches
are capped at n+L+1 or U. The adjacent one-C lower bound in
[bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md)
Sec. 7 implies nL >= c C B^4 t under the asserted sufficient
sample condition (B>L); hence U>=h when C is large enough.

Take n1=floor(n/2) training reads and m=n-n1 holdout reads. Compute
the exact inverse tensor estimates z_w from their histogram.
Use u=K/U^2<=1/(64U), a=t+2L+8. Guard
n1 u^2 >= 3 V^L a. Bernstein as in #550 gives event E:
all |z_w-c(w)/h|<u with failure <=2^(-t-7).
The guard is automatic in the sufficient regime because
n1>=C0 U^4 t/(3L), K^2>=L^2 V^L, and a<=3Lt.
D<=n/4 is paid since h^4>=DK^2>=DL^2.
Use A={w:z_w>2u}, guard 1<=|A|<=U, sum_A z_w<=2 and
weak connectivity of its de Bruijn support. On E these hold
and A is the exact support. The minimum z_min is achieved
at a true count-one word by the imported kernel-checked count-one
theorem, and |z_min-1/h|<u.

Enumerate eligible H in [L,U] by the event sweep of #550,
with rounded counts c_H(w)=floor(H z_w+1/2) on A and zero
outside. Require total H, balanced graph, and now the tighter band

    |H z_min-1| <= Uu = K/U.

The true h is eligible on E and c_h=c. All eligible H have
all A counts positive, and every true count-one edge remains
count one because 1-K/U <= H z_w <= 1+3K/U <3/2
for those edges. On E, the training error and eligibility give
`|H/h-1| <= H |z_min-1/h| + |H z_min-1| <= 2K/U`.
Since h<=U, all eligible H differ from h by at most 2K.
There are M<=4K+1<=5K candidates
on E. Guard M<=5K also on bad data; an empty list falls back.
The event sweep uses <=3U increment events in O(U+D) work,
not O(U) dense inverse transforms.

On E, as in #550, the difference of any two ordered candidate
count vectors is a nonnegative balanced integer circulation
supported on true heavy edges (count>=2). The imported
heavy-out uniqueness theorem confines its support to disjoint
simple directed heavy cycles, with constant integer flow on
each. The result below removes the need to assume short periods.

## 3. All rounded candidates are benchmark truths on E

The precise imported structural facts are
[SingletonBESTDegree.not_three_out and heavy_out_unique](../../AssemblyP1/SingletonBESTDegree.lean)
and [HeavyCycleSpectrum.branching_unique_of_primitive_singleton](../../AssemblyP1/HeavyCycleSpectrum.lean).
The latter says each simple heavy cycle of the true spectrum
has at most one out-branching vertex.

**Lap closure lemma.** Let c be a primitive singleton spectrum,
and let C be a simple heavy cycle. Changing its multiplicities
by a common integer (possibly negative), leaving every edge in
the support positive and all other counts unchanged, preserves
the number of cyclic Euler edge-type orderings, provided the
unique alternative outgoing edge at the branching vertex has
multiplicity one. The imported structural facts ensure that
condition here.

Proof: the strongly connected support cannot consist solely of C,
as c has a count-one edge and C is heavy. Hence C has an
out-branching vertex v, unique by the theorem. The local facts
give exactly two outgoing types there: the heavy cycle edge e
and a unique alternative edge f, of count one. Its head may
lie on C, including at v. At every other cycle vertex the only
outgoing edge type is the cycle successor. Anchor an Euler
ordering at its unique f. When the walk next reaches v, any
departure from v must take e because f was already used.
Every such departure follows a full cycle back to v. This
puts all copies of e into one consecutive run of full laps at
the end of the anchored ordering. A return to C away from v
first follows the forced path to v. Removing or inserting
the prescribed number of laps at the end of the anchored
ordering gives inverse maps. The positive new counts ensure
enough full laps exist in the decreasing direction. All other
edge types and the anchor f keep their ordering. The bijection
acts on cyclic edge-type orderings.

For multiple disjoint cycles apply the bijection successively.
The support and anchor counts persist. The same argument
then applies to the next cycle using those two properties.
Every eligible
spectrum is obtained from c by such integer lap changes,
using monotonicity relative to h. It has the same positive
connected support, balanced counts, a count-one word and a
unique cyclic Euler ordering. Its count-one word implies that
the spelling is primitive, since every read count of a proper
power is divisible by its repetition factor. The unique cyclic
Euler ordering implies singleton own-length L-spectrum fibre
among all DNA words of that length. The correspondence of
Euler orderings with spellings uses L>=2 and cyclic overlap.
This is a mathematical argument using existing Lean endpoints;
the closure lemma itself is not yet kernel checked.

Thus for any B containing the truth, every candidate of length
<=B is in the unrestricted comparator class. There is no need
to compute a potentially huge BEST factorial/determinant or
assume singleton membership of an arbitrary rounded graph.
On bad training data the runtime is still guarded; the
membership assertion is used only on E.

## 4. A comparable finite-list selection lemma

Consider M laws q_1,...,q_M on a finite alphabet, with positive
masses and pairwise pointwise ratios in [1/4,4]. They are fixed
before m independent holdout observations. Suppose an initial
prefix is reconstructible by an unrestricted rule with maximum
error <=delta=2^-t at sample size s, t>=3. We do not know s
or the prefix. We will certify a prefix using the laws alone,
then apply approximate log-likelihood ML there. If m>=4096s,
the certified prefix contains the hypothesized prefix.

For ordered distinct i,j define

    d_ij = sum_y (q_j(y)-q_i(y))^2/q_i(y).

For r the rank of j among alternatives ordered by increasing d_ij
within the reconstructible prefix (ties arbitrary), the r nearest
alternatives plus i are also reconstructible. By binary testing
with both errors <=delta and Bretagnolle--Huber,

    s d_ij >= (t-2) ln 2 >= t/6.

Indeed KL(q_j||q_i)<=d_ij. For the r+1 hypotheses with uniform
prior, their mutual information at s samples is bounded by
s d_ij via average KL to the fixed reference q_i. Fano yields

    s d_ij >= (1-delta) ln(r+1)-ln 2.

For r+1>=4 this is at least ln(r+1)/4; for r+1<=3 the binary
bound implies the same. Combining the bounds using ln2>=1/2,

    s d_ij >= (t+log2(r+1))/16.                           (2)

This uses the minimax guarantee for all laws in the prefix,
not just the true law against each pair.

Take dyadic lower approximations dlow_ij with
0<=d_ij-dlow_ij<=1/(100m), and set
e_ij=floor(m dlow_ij/18). Assume computed real-data scores
approximate sum of log ratios to a common reference within 1/4
for every candidate. If j scores >=i under truth i, the likelihood
ratio q_j^m/q_i^m is >=exp(-1/2). By square-root Markov,

    P_i(j scores >= i) <= exp(1/4) rho(q_i,q_j)^m
                       <= 2 exp(-m H^2(q_i,q_j))
                       <= 2^(1-e_ij).

Here H^2=1-rho=(1/2) sum_y q_i(y)(sqrt(q_j/q_i)-1)^2
and ratio<=4 imply H^2>=d_ij/18; e>=2 for the last exponential
conversion (where e denotes Euler's number, not the integer
exponent e_ij). This pair bound does not assume the hypotheses
outside the reconstructible prefix are separated.

Let b=ceil(log2(16(M+1))). If e_ij<t define W_ij=2^(b+2);
otherwise W_ij=max(1,2^(b+1+t-e_ij)), using 1 when the
exponent is negative. The sentinel e_ij<t makes a prefix fail.
For any prefix with row sums over j!=i <=2^(b-2),
a union bound and 2^(1-e_ij)<=2^-t W_ij/2^b give
maximum approximate-ML error <=delta/4.
This is a deterministic computable certificate independent
of the holdout observations. Choose the longest certified
prefix (singleton vacuously certified). Row sums increase
monotonically as candidates are appended, and can be saturated
at 2^(b+2); total update work O(M^2).

In the reconstructible prefix, (2) with m>=4096s and
the dlow error and floor give
e_ij >= t+2log2(r+1)+8 (indeed 4096/288>14).
Thus W_ij <= 1+2^b/[128(r+1)^2]. Its row sum <=
M+2^b/128*sum_(r>=1)(r+1)^(-2) <= 2^b/16+2^b/128
<2^(b-2), using sum <=1 by integral comparison.
So that prefix is certified. The longest certified prefix
contains truth whenever the reconstructible prefix does,
including when there are extra lengths beyond B. The
certificate itself gives its maximum error bound without
assuming anything about those extra hypotheses. This avoids
estimating minimax priors by simulation, and avoids a log M
factor from a global union bound with only binary separation.

## 5. Implement the selector in bounded-word work

For each eligible H enumerate c_H on A (or D bins), forward
transform by the channel integer matrix (diagonal 57,
off-diagonal 1) to get

    q_H(y)=a_H(y)/(H 60^L).

Compute all D masses in O(DL) work per candidate. Numerators
fit O(log U+L) bits and are strictly positive. All eligible
spectra are pointwise comparable even on guarded bad data:
H z_w>=1-K/U>=63/64, and rounded c_H/H differs from z_w
by <=1/(2H). Hence (3/7)z_w <= c_H/H <=(11/7)z_w
(the weaker bound using H z_w>=7/8 suffices).
Every pair of clean masses on A has ratio between 1/4 and 4,
and the positive channel preserves these bounds on noisy
masses. No division by zero.

Compute dlow_ij by summing the per-bin terms of d_ij rounded
DOWN to multiples of 2^-a0, with
a0=ceil(log2(100mD+1))+1. Their exact individual ratios
have O(log U+L) bits; dyadic truncation is integer division.
Total error <=D 2^-a0<1/(100m). All sums and comparisons
use O(log(nD+2)) bits. Do not sum arbitrary exact fractions
with unrelated denominators. Compute e_ij and W_ij with
saturated exponents; t itself is an integer, never allocate
2^t bits. All non-sentinel W values fit O(log M) bits.
Total distance and certificate work O(M^2 D).

For real-data selection compute the holdout histogram in O(mL)
work. Approximate log(q_H(y)/q_1(y)) for each y to absolute
error <=1/(4m), using only bounded-word arithmetic.
For r in [1/4,4], x=(r-1)/(r+1) has |x|<=3/5, and

    ln r = 2 sum_(j>=0) x^(2j+1)/(2j+1).

Take J=ceil(log2(64m))+1 terms: the tail is <=4*2^-J
<1/(16m). Round x toward zero at dyadic mesh eta<=
1/(1024mJ). Recursively compute successive powers of x
by rounded multiplications on that mesh; their absolute
errors are <=8eta by induction from
err_next <=(3/4)err+2eta, since |x|<=3/5.
Round the divided terms toward zero too, and sum exactly
on the mesh. Total series rounding error <=20J eta,
so the per-bin log error is <1/(4m). Each bin takes
O(log(m+2)) bounded-word steps; mesh precision is
O(log(m+2)) bits. Multiply by histogram counts and sum,
giving absolute score error <=1/4. Choose the maximum
score within the certified prefix with fixed tie order.
Euler-spell its rounded spectrum. On arbitrary bad data
all lists/outputs are capped and the final spectrum is
balanced and connected by the earlier checks.

Total work besides O(nL+LD+U) training and output is

    O(MDL + M^2 D + MD log(n+2)).

The dense regime pays this. M<=5K, K>=L, DK^2<=h^4<=U^4.
Since U is maximal, nL<C0(U+1)^4 t, so log(n+2)=
O(log U+log t+1). For log2 U<=K, DK log U<=DK^2;
otherwise U>2^K, D<=4^K, K<=2^K, so DK<=U^3
and DK log2 U<=U^4. Also DK log2 t<=DK^2 t.
Thus work O(U^4 t+nL+L)=O(nL+L).
For all-input guarantees, check explicit work-budget guards
for the displayed quantities before allocating candidate
laws or running the log loops; the estimates show that
these guards pass with a sufficiently large absolute
work constant on E in the dense regime. Saturate all
header products against the work budget.

All powers (including 60^L, 56^L and V^L) have
O(L) bits, L=O(log(n+L+2)) under D<=n/4. Distance and
log products fit a fixed multiple of the logarithmic
benchmark word width; use fixed-size multiword arithmetic
where needed. No real arithmetic or variable-length
likelihood products. The canonical confidence-tape
sentinel t>n can be decoded without reading its remaining
bits. If n=0 return A^L.

## 6. Apply the selector and limitations

Conditional on E, training fixes the list and all its laws.
By Sec. 3 every eligible H<=B is an actual comparator
hypothesis, and the prefix contains h. Restricting an
unrestricted minimax rule at s=N*(B,L,1/20,delta) to the
prefix cannot increase its risk (map any outside output
to a fixed candidate). Its success criterion identifies the
length since each candidate has a unique rotation class.
Taking C large in Sec. 1 pays m>=4096s, and all coarse
guards by the adjacent-length lower bound. By Secs. 4--5
the conditional failure probability is <=delta/4. With
the training failure <=2^(-t-7) this is <delta. The
algorithm is deterministic, length-blind, and does not
know s. It uses no promise about the lengths beyond B
for the risk bound of the selected prefix.

This is a partial dense-regime theorem. It does NOT remove
the dense restriction, solve the full-read boundary, prove
a sharp numerical N*, or formalize anything in Lean.
The key novelty within the project is the lap-closure
argument and the comparable-law prefix certificate; these
require independent scrutiny before reliance. The archived
unknown-length-competitiveness note used expensive simulated
minimax prefix certification; we replace it only for this
candidate chain with uniformly comparable laws.
No claim of novelty in the general Fano or ML bounds.

Run `python3 docs/research/verify_506_dense_prefix.py`.
It checks small singleton-fibre lap closures and monotone
rounded chains, comparable noisy likelihood ratios, dyadic
distance/score certificates and fixed-point log arithmetic.
It also checks tight bands on examples in the actual dense
regime, including a self-loop anchor. These are finite checks
only, not risk or runtime proofs.

An independent audit at `121d82e` confirmed the selector and
word bounds, and identified the need to cover anchor edges
whose heads lie on the cycle, to attribute primitivity to the
count-one edge, and to exercise the actual tight band in the
verifier. These corrections are incorporated above. The
result retains its dependency on #550 and remains analytical.
