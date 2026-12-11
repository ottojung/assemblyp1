# Sparse lag-change encoding at arbitrary unknown length and 5% noise (#506)

Status: **independently audited analytical partial result**, ChatGPT, 2026-12-11 UTC.
Session-46 independent audit of PR #544; see the companion audit record.
This generalizes [bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md)
using a different sparse representation of each clean window. It remains
a subclass result and does not solve the B=L boundary or milestone 2.

## 1. Claim

Fix positive integer design constants P,Q. In the benchmark (primitive
circular DNA genome S of unknown length h>=L>=2, singleton own-length
L-spectrum fibre, exactly 5% iid symmetric substitutions), suppose

    there is p in [1,min(P,L-1)] with
    D_p(S) = #{i in Z_h : S[i] != S[i+p]} <= Q.             (T)

Neither p, h, B, nor a periodic background is supplied. There is a
candidate deterministic length-blind estimator using O_{P,Q}(nL+L)
worst-case bounded-word work, with error <=2^-t for t>=3 if

    n >= C_{P,Q} h^4 t/L.

The proof covers arbitrary h/L. As in the companion bounded-defect note,
the adjacent-length lower bound N* >= c B^4 t/L pays this sample budget
for B>L, including B=L+1. It is not competitive at B=L, does not cover
unbounded P,Q, and is not a uniform solution. This is not a statistical
lower bound on the subclass.

For p=1, D_1 counts changes between consecutive letters; thus arbitrary
long runs, not just defects in one constant background, are included.
If S differs at at most r positions from a p-periodic circle, then
D_p<=2r, since a differing p-shift pair must touch one of the r edited
positions. For p<L, primitivity gives D_p>=1. This avoids phase
classification, which could otherwise introduce a length-dependent
bias even when reads are long.

## 2. Encoding windows and exact noisy statistics

For a clean word W of length L and fixed p<L define its prefix
v=(W[0],...,W[p-1]) and labelled mark set

    E(W) = {(j,W[j+p]) : 0<=j<L-p, W[j]!=W[j+p]}.

These data encode W injectively: process positions i=p,...,L-1,
copy W[i-p] if there is no mark at i-p, otherwise write the marked
letter (which must differ from W[i-p]). Under D_p<=Q, every read
has at most Q marks because the possible j are distinct circular
positions and L<=h.

A mark labelled a at j means the event
W[j+p]=a and W[j]!=a. A partial labelled mark pattern requires the
specified marks and leaves all other marks unrestricted. A joint
prefix/partial-mark pattern additionally fixes the first p letters.

For any event f on a set I of k distinct observed coordinates, let
f be its indicator on clean assignments and define

    X_f(Y) = sum_(z in DNA^I) f(z) prod_(i in I) M(z_i,Y_i),

where M(a,y)=59/56 for a=y, -1/56 otherwise. Conditional on the
latent clean read, E[X_f] = f(W|I), by inverse-channel identity
and independence at distinct coordinates. This is valid even
when several mark constraints share a coordinate, or a mark
shares a coordinate with the prefix: collect the union I first,
evaluate the conjunction on the same z, and invert only ONCE
per distinct coordinate. Multiplying separate inverted mark
events at overlapping positions would generally be biased.

For p<=P and degree at most Q marks plus a prefix, k<=P+2Q.
Pair support uses at most four distinct coordinates even if Q=1.
Use the uniform bound R=8^(P+2Q+4) for |X_f|, since the sum
has at most 4^k terms of magnitude <=2^k. All such evaluations
are O_{P,Q}(1) word operations and denominators divide 56^k.

## 3. Discover the lag and normalized mark support

Use the companion note's deterministic guarded ceiling U: the largest
integer with C U^4 t<=nL for a sufficiently large design constant C.
Fallback A^L if confidence encoding is invalid, t>n, or U<L.
Under the sufficient budget U>=h; on all passing inputs U<=n.

Set u=1/(16 Q U), F=512 Q^2 R^2. For every p in [1,min(P,L-1)]
estimate these fixed-placement probabilities on a shared first block:

- any mark at offset 0 (probability D_p/h);
- each labelled mark at offset 0;
- each two-labelled-mark event at offsets 0,d, 1<=d<L-p.

There are at most 21 P L arms. Put b0=ceil(log2(32 P L)),
m0=F U^2(t+b0+8). Hoeffding at tolerance u and union bound give
probability <=2^(-t-7) that any estimate has error >=u.
This includes pairs with overlapping coordinates, handled by Sec. 2.

Choose p minimizing the estimated any-mark mass (fixed tie order).
On the good event, the chosen p minimizes the true D_p, because
different integer counts differ in mass by >=1/h>=1/U. Thus under
(T), 1<=D_p<=Q. Collect positive labelled pair events at this p
using threshold 1/(2U), and reject if more than Q(Q-1) such
events. On good data this is exactly their support: every positive
pair arises from an ordered pair of marked circular positions.
Choose any positively estimated single labelled mark, with the
same threshold. On good data its multiplicity c0 lies in [1,Q].

Generate candidate normalized partial mark patterns with leftmost
offset zero: include each single label, and for each possible first
label enumerate subsets of its positive pair list of size <=Q-1,
with distinct offsets and their associated labels. Sort offsets.
There are <=K=4*2^(Q(Q-1)) candidates. Every positive normalized
mark pattern is included because each pair with its first mark is
positive. Degree>Q patterns have probability zero. Translate each
candidate by j whenever all its mark positions lie in [0,L-p-1].
There are at most K L nonempty translated partial patterns.
Include the empty partial pattern. Cap all lists and offsets.

For each translated partial pattern (including empty) and each
prefix v in DNA^p, estimate the joint prefix/partial-mark mass on
a fresh block m1=F U^2(t+b1+8) reads, where
b1=ceil(log2(4^P(1+KL))). The uniform event of accuracy <u for every
joint arm fails conditionally with probability <=2^(-t-7), by
Hoeffding and union bound after fixing the first-block outcome.
All positive joint masses are covered. There are O_{P,Q}(L) arms.
We do NOT assume mark probabilities alone determine prefix phase.

## 4. Estimate one rare mark mass finely and certify the denominator

Let the selected label a from Sec. 3 have global mark-event multiplicity
c0=#{i : S[i+p]=a and S[i]!=a},
and let p0=c0/h. On fresh reads average its inverse statistic over
all q=L-p observed placements:

    Z(Y) = q^(-1) sum_(j=0)^(q-1) X_{mark a at j}(Y).

Unconditionally E Z=p0. Conditional on the latent start, noise
covariances vanish for disjoint pairs {j,j+p}; a pair intersects
at most three of these pairs including itself. Therefore conditional
variance <=3R^2/q. The conditional mean is the clean count of
label-a marks in the observed q positions divided by q, at most
Q/q. Thus total variance

    Var(Z) <= 3R^2/q + Q^2/q^2 <= V/L,
    V = 3 R^2(P+1) + Q^2(P+1)^2.

Indeed q>=L/(P+1) for p<=min(P,L-1). No background phase estimate
or approximate conditioning enters this identity.

Take g=t+4 independent groups of m_f=ceil(2^14 V U^4/L) reads,
with marker and p fixed by the earlier independent data.
Chebyshev at tolerance 1/(16U^2) gives failure <=1/64 per group.
For each group choose the closest rational c/H, 1<=c<=Q,
L<=H<=U, to the empirical mean. Distinct fractions differ by
>=1/U^2; coincident fractions are compared as values, not as
numerator/denominator pairs. The true p0 is in the list. Majority
cancellation on the rational values gives p0 with conditional
failure <=2^g(1/64)^(g/2)<=2^(-t-4), as in the companion note.
Work O_{P,Q}(g m_f L + g U).

Given the certified rational p0, test all H in [L,U] for which
H p0 is an integer in [1,Q] (at most Q candidates, obtained
as H=c/p0). Require for every joint prefix/partial-mark estimate
that H times the estimate is within 1/(4Q) of a nearest integer
in [0,H]. Choose the least passing H, else fallback.

On good data the true h passes. For any candidate,
H/h=c'/c0 with numerator and denominator at most Q. If H times
a true joint mass is not integer, its distance to an integer
is at least 1/Q. The estimated scaled mass is within 1/(16Q)
of the truth. Thus passing implies exact integrality of EVERY
joint mass, including omitted (zero) events. For a fixed prefix v,
the probability of any exact encoded window (v,E) is an integer
linear combination of its joint partial-pattern masses by subset
inversion (Sec. 5). Hence H times every exact clean window probability
is integer. The existing kernel-checked count-one theorem
[SingletonBESTDegree.exists_count_one](../../AssemblyP1/SingletonBESTDegree.lean)
applies to the primitive singleton-fibre promise. For a count-one
window its scaled mass is H/h; thus any passing H is a multiple
of h. Since h passes, the least passing length equals h.

This integer-consistency argument applies even when no mark event
has count one and when prefix-only masses are large. Counts in
the prefix-only tests are allowed up to H, not capped by Q.

## 5. Decode and assemble the sparse encoded spectrum

For every prefix v, use its list of partial labelled mark sets F
(including empty) with their rounded joint integer counts c_v(F).
In descending cardinality compute

    e_v(F)=c_v(F)-sum_(F' strictly contains F) e_v(F').

On good data all exact positive mark sets are in the list.
The count c_v(F) sums the multiplicities of windows with prefix v
and mark set containing F, so descending induction gives their
exact multiplicities. Empty F is included independently for each v;
it accounts for clean windows with no marks. Containment compares
labels as well as positions.

Reject negative counts, invalid or repeated positions, inconsistent
mark labels during the deterministic decoding of Sec. 2, and
a total multiplicity not equal to H. On good data none occurs.
Use the decoded length-L windows with their counts to construct
the prefix/suffix de Bruijn graph, validate balanced connected
positive support, and spell an Euler circuit with total H edges,
as in the companion note. The spectrum is exact at H=h, so the
singleton-fibre promise implies a rotation of S.

There are O_{P,Q}(L) prefix/mark candidates, each mark set of
size <=Q. Naive pairwise containment checks per prefix cost
O_{P,Q}(L^2); decoding each in O_{P,Q}(L) and trie/graph construction
cost O_{P,Q}(L^2+HL). Output length <=U. All malformed-data
paths have the same caps and bounded fallback.

## 6. Budget and status

Let b_L=ceil(log2 L),
c0'=ceil(log2(32P)), c1'=ceil(log2(4^P(1+K))).
Since b0<=b_L+c0', b1<=b_L+c1', U>=L>=2, and t>=3,

    m0+m1 <= F U^2(2t+2b_L+c0'+c1'+16)
          <= F(c0'+c1'+30) U^4 t/L.

Also g m_f <=3(2^14 V+1) U^4 t/L. Take for example
C=F(c0'+c1'+30)+3(2^14 V+1)+1 in Sec. 3's ceiling guard.
Recheck all cumulative budgets before allocations, so they fit n.
The two coarse stages cost O_{P,Q}((m0+m1)L), including all indexed
pattern evaluations. Fine certification costs O_{P,Q}(g m_f L+gU).
Postprocessing O_{P,Q}(L^2+UL) is covered by nL>=C U^4 t.
On bad or undersampled input the guarded header and fallback cost
O_{P,Q}(nL+L). Fixed design constants, exact inverse numerators,
sums, rational comparisons and guard products fit a fixed
P,Q-dependent multiple of log(nL+L+2) bits, or saturate before
use. No real arithmetic is required.

Failure probability by conditional union is at most
2^(-t-7)+2^(-t-7)+2^(-t-4)<2^-t.
The lower-bound comparison is exactly the adjacent-length argument
in companion Sec. 7, not a new assumption about minimax order.

Run `python3 docs/research/verify_506_sparse_lag_changes.py`.
It tests the encoding, normalized support, joint prefix/mark
inversion, rational integer selection and exact channel inversion
at overlapping coordinates on small examples, plus guard arithmetic.
These are finite checks only. Independent audit found no blocking defect under the stated hypotheses;
see the companion audit record. No B=L competitive branch, no growing-P/Q
claim, no uniform result, no Lean or manuscript promotion.
