# All-length rare-filter reconstruction with bounded local ambiguity (#506)

Status: **unreviewed analytical proof candidate**, ChatGPT, 2026-12-11 UTC.
Extends the companion [filtered-spectrum-506.md](filtered-spectrum-506.md)
and [filtered-unique-window-506.md](filtered-unique-window-506.md).
It removes their near-full length restriction at the expense of a
stronger explicitly stated local separation condition. No uniform
minimax theorem, no Lean formalization of this algorithm, and no
completed milestone are claimed.

## 1. Statement

Fix any algorithm-design integer Q>=1, epsilon=1/20, and A=Q+32.
For an integer V>=2 define

    b_V=ceil(log2 V), a(V)=ceil(sqrt(A L b_V)), R=2^Q.

Let S be any primitive circular DNA genome of unknown length h>=L>=2,
with singleton own-length L-spectrum fibre. W_s is its clean length-L
window at start s. Assume

    for every a0 in Z_h,
    #{s : Hamming(W_a0,W_s) < 24(Q+1) a(32Qh)} <= Q.       (C*)

There is a candidate deterministic length-blind algorithm with
O_Q(nL+L) worst-case bounded-word work and error <=2^-t, t>=3,
under sufficient sample budgets

    n >= C_Q L(t+ceil(log2 L))   if h=L,
    n >= C_Q h^3 t              if h>L,

where constants depend only on fixed Q and the fixed channel. The
group budget is M=O_Q(U^3) with U<=32Qh, so M<=K_Q h^3 for a fixed
K_Q (b^2<=4U), and the pilot costs O(h^3 t) reads in the first half;
since (t+2)/t<=5/3 for t>=3, a fixed C_Q>2(t+2)/t K_Q(32Q)^3
dominates both. Neither
h nor B is supplied. The first branch has the full-length benchmark
scale, and the second fits the existing analytical lower bound
Omega(B^4 t/L) for B>L (B>=h>=L). This is a statement on (C*) only,
not a claim to solve the uniform benchmark. For large h relative to L,
(C*) may be restrictive or empty. Q cannot grow with L or h here.

The all-length argument uses the already kernel-checked theorem
[SingletonBESTDegree.exists_count_one](../../AssemblyP1/SingletonBESTDegree.lean):
under exactly the primitive singleton-fibre promise and L>=2,
some length-L window has count one. Unlike the near-full proof,
it needs no lower bound on the fraction of such windows.

## 2. A guarded coarse scale pilot

We use independent PAIRS of noisy reads for this pilot; no shared
anchor. Each pair costs 2 reads, and trials consume the
floor(n/2)-read first half cumulatively; on an odd n the parity
read is unused. At trial H=L,2L,4L,..., let p_H be the probability
that the
unshifted Hamming comparison of the pair is <=p0 L+2a(H),
where p0=29/300 and lambda=14/15. Conditional on the two starts the
comparisons are independent and have mean p0 L+lambda^2 d, with d
the Hamming distance between the two latent windows.

For any H<=2h, a(H)<=a(32Qh). When starts coincide, the comparison
passes with probability >=1-eta_H, where
eta_H=exp(-2 a(H)^2/L). For each fixed first start, (C*) permits at
most Q close second starts; all others have d>=24(Q+1)a(32Qh).
Their mean exceeds the threshold by at least a(H), so their pass
probability is <=eta_H. Averaging over the latent starts and both
independent noisy reads gives

    (1-eta_H)/h <= p_H <= Q/h+eta_H,   eta_H <= 1/(64H).    (1)

There is no conditioning on an estimated clean read and no union
over h possible starts in this pilot.

Take m_H=64 H(t+b_H+4) fresh pairs and accept the first trial whose
empirical pass fraction is >=1/(4H). If H<=h/(16Q), (1) gives
p_H<=1/(8H); Bernstein at deviation 1/(8H) bounds the probability
of false acceptance by 2 exp(-m_H/(32H)). If H is the first trial
>=h, then H<2h unless equal h and p_H>=1/(2H). The multiplicative
lower tail at half its mean is <=exp(-m_H p_H/8)
<=exp(-m_H/(16H)), so rejection is at most the same bound.
In either case it is <=2^(-t-b_H-4), by e>=2.
Sum over trials up through the first H>=h (b_H>=1+j at trial j):
probability of any of these wrong decisions <=2^(-t-4).
Intermediate trials in (h/(16Q),h) may accept or reject freely.

On the good pilot event, if trials up through the first H>=h
are affordable whenever needed, the first accepted H* satisfies

    h/(16Q) < H* < 2h  (or H*=h),
    U=16QH*,       h<=U<=32Qh.                            (2)

The pilot stops at the first acceptance or if the next trial
would exceed its read budget. It never scans unbounded scales.
The total number of reads needed through the first H>=h is
O(h(t+log h)); this follows from summing the geometric H and
bounding all b_H by ceil(log2(2h)). For every h>=L>=2, this
is O(h^3 t). No pilot run at scales H>2h is needed on the good
event. On other inputs the total work is bounded by its guard:
scan each pair in O(L), double H with saturated arithmetic, and
return a failure token before any unaffordable next trial.

## 3. Recover local windows with an approximate length scale

Condition on a good pilot with U as in (2) and use independent
remaining reads. Write b=b_U, a=a(U), V=32Q(Q+1).
The separation condition (C*) ensures at most Q starts within
24(Q+1)a of any anchor. It gives an analogue of the two-grid
stable-filter argument with thresholds

    T_j=p0 L+(8j+4)a, j=0,...,2Q+1,
    T_j^-=T_j-2a, T_j^+=T_j+2a.

Use a noisy anchor R0. Conditional on its latent start a0,
the good-anchor event that every anchor-to-clean-window distance
is within a of its mean has failure <=2h exp(-2a^2/L)
<=2U 2^(-2Ab)<=1/(1024 U^4). For a good anchor,
the conditional mean of a fresh noisy comparison at the anchor
start is <=p0 L+a. Every far mean is above the largest expanded
band, since

    24(Q+1)lambda^2-lambda > 16Q+15.

The expanded bands [T_j-3a,T_j+3a] are pairwise disjoint.
At most Q means belong to the close-start set, so among the
first Q+1 bands and also among the last Q+1 bands at least one
is empty. For every j the central latent set T_j^lat (starts
whose conditional mean <=T_j) has size in [1,Q], contains the
anchor, and is a subset of every central latent set indexed
by a higher j. Its endpoint probabilities satisfy

    p_j^- <= c_j/h+eta, p_j^+ >= c_j/h-eta,
    p_j^- <= p_j^+ <= (Q+1)/h <= V/U,

with eta=exp(-2a^2/L)<=1/(1024 R U^2).
The proof is as in the companion note; it only uses a tail
bound for the fresh noisy comparison at each fixed latent
start and the empty-band pigeonhole argument.

### Coarse filter and discovery

Select a stable pair from ONLY the first Q+1 bands, using
independent m0=C0 U b reads at tolerance e_c=1/(1024 R U).
Use Bernstein with variance <=V/U. For example

    C0=2(V+1)(1024R)^2 [10+ceil(log2(4096(Q+1)))].

The union failure for all endpoint estimates at tolerance e_c
is <=1/(1024 U^4). Pick the first pair whose empirical gap
is <=4e_c. As previously, the selected low-threshold filter
F has mismatch probability <=9e_c from its ideal latent filter.

For every pattern P of at most Q coordinates, the signed inverse
statistic X_P=F(Y) prod_i M(P_i,Y_i) satisfies

    |E X_P - w_P| <=9R e_c=9/(1024U),
    E X_P^2 <=R^2 V/U,

where w_P is its ideal latent cluster count divided by h.
This does not assume conditional independence of the filtered
letters. Use fresh m1=C1 U b reads with

    C1=512 R^2 (V+1) [Q+10+ceil(log2(4096(Q+1)4^Q))].

Bernstein at tolerance 1/(16U), with centered bound 2R and
variance <=R^2 V/U, followed by the union over <=(Q+1)(4L)^Q
patterns, gives failure <=1/(1024 U^4). On the good event
every empirical mass differs from w_P by <1/(8U).
The smallest positive true mass is 1/h>=1/U, hence threshold
1/(2U) identifies positivity without knowing h. As in the
companion notes, use at most Q leaves, at most Q-1 split
positions on a leaf, and query all four extensions by each
successive coordinate. Recover every complete window in a
leaf using additional single-coordinate extensions, retaining
the leaf pattern mass estimate. No integer rounding by h is
needed yet. Require the mechanical depth, leaf-count and
positivity guards, and fall back on failure.

Each recovered window is a complete distinct clean window with
its GLOBAL multiplicity divided by h, estimated to <1/(8U).
Indeed identical clean windows have identical conditional
comparison means, hence every occurrence is included in the
central latent set whenever one is. The cluster includes the
anchor start. All queries use the same precomputed discovery
filter bits, so the O_Q(L) queries cost O_Q(m1 L) total.

## 4. Cover starts and locate a count-one window

Use J=16 U b independent anchors, each with fresh coarse training
and discovery blocks. Missing any start has probability <=
h exp(-J/h)<=U exp(-16b)<=U^-15. Union bound for failed coarse
subroutines is <=3J/(1024 U^4)<=3/(64 U^2).

When all succeed and every start is covered, the union of
returned windows is the complete clean spectrum, and every
stored mass estimate is within 1/(8U) of its true global
mass. Use a four-way trie, capped at U distinct words, retaining
one mass estimate per word. Also keep the noisy anchor R0 and
complete word w of the minimum mass estimate across all
subroutines, updating this candidate only if a lower estimate
is observed. There is no need to know the latent anchor start.
All positive masses are integer multiples of 1/h, and their
distinct values are separated by >=1/U. The count-one theorem
in Section 1 ensures a mass 1/h exists. Thus the minimum
estimate belongs to a true count-one word w (even if its
anchor itself was not count-one). All original discovery blocks
may now be discarded, except the stored estimates, chosen noisy
anchor and chosen word.

The sample cost is J(1+m0+m1)=O_Q(U^2 b^2)=O_Q(U^3),
using b^2<=4U. Work is O_Q(J(1+m0+m1)L) including trie insertions
and comparisons. This is why a coarse stage across many anchors
does not require U^4 samples. We will refine ONLY the chosen
anchor with independent U^3-sized blocks.

## 5. A finer filter that retains the chosen count-one window

We cannot simply reuse the coarse filter for denominator
recovery, since its bias is O(1/U) rather than O(1/U^2).
Nor can we arbitrarily replace it by a new stable filter:
that might lose the selected word. The second grid resolves both
problems.

For the stored chosen anchor use fresh training data and select
a stable threshold pair from ONLY the last Q+1 bands. Set
e_f=1/(1024 R U^2). Use m_f=C_f U^3 reads with

    C_f=128(Q+1)V(1024R)^2.

Conditional on the full coarse probability space, the bound below
is uniform over good coarse outcomes (including latent anchor
starts); on the good event the chosen anchor is good and the
training reads are independent.
Chebyshev at tolerance e_f and a union over 2(Q+1) endpoints
give failure <=1/64. The empty band in the upper grid guarantees
a stable pair exists. The new filter mismatch probability from
its central latent set is <=9e_f. Its central threshold exceeds
every lower-grid threshold, so its central set contains the
coarse set where w was found. In particular w is not lost.

Recover its cluster windows/pattern leaves again with a fresh
m1-sized discovery block, using the same coarse positivity
tolerance 1/(2U) and the finer filter. The Bernstein uniform
event remains valid (bias is smaller); its failure is
<=1/(1024 U^4). Find the unique leaf whose recovered complete
word equals the stored w; if absent return group fallback.
The corresponding pattern P isolates exactly the occurrences
of w in the fine cluster. On all preceding good events its
ideal mass is 1/h, since the selected word was globally
count-one. There is no need to infer the original coarse
latent set or guess an unknown numerator.

Use fresh m_c=C_c U^3 reads with C_c=2^18 R^2 V to certify
z=mean X_P for the fixed fine filter and selected pattern.
Conditional variance is <=R^2 V/U, so Chebyshev at tolerance
1/(64 U^2) gives failure <=1/64. The fine-filter bias is at
most 9R e_f=9/(1024U^2). Consequently

    |z-1/h| < 25/(1024 U^2) < 1/(8h^2),

and reciprocal rounding gives h exactly. On invalid z or
rounded h outside [L,U], fall back.

## 6. Assemble and amplify

Round each previously stored coarse mass times the now estimated
integer h. If the length and coarse events are correct, the
rounding is exact because h<=U and the mass error <1/(8U).
Validate positive counts, total h, balanced connected support
of the directed de Bruijn graph, and spell an Euler circuit.
This is ordinary trie/graph construction O(hL+h) with explicit
edge counts, no enumeration of all words or determinant. Under a
passed group guard M<=n, hence U^3<=M<=n and U<=n; the support cap
U, decoded length <=U and O(U^2) canonicalization fit the
input-size caps and the paid O_Q(ML) budget.
The singleton-fibre promise guarantees the correct spelling
up to rotation. Canonicalize via least cyclic rotation; even
O(h^2) direct enumeration fits the paid group budget.
On arbitrary data cap stored support at U, require the decoded
length in [L,U], cap total edge count accordingly, and return
an explicit bounded fallback on invalid inputs.

The total group failure bound, conditional on a good pilot, is

    3/(64 U^2) + U^-15 + 1/64 + 1/(1024 U^4) + 1/64
    < 1/16    for U>=2.

The group sample budget is the fixed expression
M=J(1+m0+m1)+m_f+m1+m_c = O_Q(U^3).
All blocks are disjoint. Repeat g=t+2 independent groups,
given the fixed pilot result. On a strict majority of correct
canonical genomes Boyer-Moore returns the truth, and
the majority failure is <=2^g (1/16)^(g/2)=2^(-t-2).
Comparing variable-length canonical outputs costs O(U) each.
The group uses O_Q(M L) work: coarse and fine filters cache
score bits, bounded-degree queries use indexed symbols,
and graph/spelling/output fit this paid budget.

## 7. Full length at the smaller budget and one guarded algorithm

Split input into first and second halves. Run the pilot within
the first half, and compute the group budget M and guard gM
on the second half if the pilot returned a valid scale.
If the pilot or budget guard fails, use the full-length branch
of the companion filtered-spectrum note (Section 3) on all n
reads at confidence exponent t+2. That branch satisfies its
bounded-close-window premise when h=L under (C*), and needs
only O_Q(L(t+log L)) samples. It is defined even if the true
h is not L.

If the guard passes, run the all-length groups on the independent
second half. When h>L and n>=C_Q h^3 t, the pilot reaches the
first H>=h as needed and on its good event U<=32Qh; the second
half affords all groups. For h=L with n at the smaller sufficient
budget, either fallback is correct with failure <=2^(-t-2),
or on the good pilot event the all-length branch has the
same conditional error. Choosing fallback based on data does
not require independence: the bad fallback event is a subset
of failure of the deterministic full-length algorithm defined
on all n reads. The pilot bad-decision probability is <=2^(-t-4)
for every affordable trial up to the first H>=h. If budget stops
earlier, either a prior acceptance was in the valid scale interval
or the fallback is taken. Union bound gives total failure <=2^-t.

For all inputs, canonical confidence t is saturated as a `>n`
sentinel (a value t>n can never pass a sample guard); the
sufficient budgets force t<n, so it never fires on the
correctness path.
the pilot consumes only guarded prefix pairs; before doubling
H and computing U or budgets, saturate against n. If U>n,
the long branch is unaffordable and fallback is taken.
All fixed constants, exact comparisons and inverse sums with
denominators 56^r, r<=Q, fit fixed Q-dependent bounded word
width O_Q(log(nL+L+2)). The pilot precomputation at each
affordable scale is O(log(nL+L+2)) integer operations or
can compute ceil log2 by successive doubling, and the total
over O(log n) trials is O(log^2(n+L+2)) <= O(nL+L);
for n small compute a trial header only after its basic
sample guard, and use O(log L) time for the initial header.
The long branch checks its full group guard before any
allocations or accesses. Trie sizes, candidate lengths,
counts, loops and outputs are capped even on invalid data.
Thus total worst-case O_Q(nL+L); no true length/ceiling input
and no random bits beyond the actual iid reads.

### Statistical comparison (including B=L+1)

For completeness, the all-length adjacent-one-defect lower bound
from the archived companion
[unknown-length-competitiveness-506.md](../../archive/research/notes/issue-506-20261208/unknown-length-competitiveness-506.md),
Section 1, can be seen directly at this noise rate. Write g=B-1,
h=B, so g>=L. The two primitive singleton-fibre truths A^(g-1)C and
A^(h-1)C (a word with exactly one C is primitive, and its own-length
L-spectrum fibre is a singleton: in the de Bruijn graph of the
spectrum the L C-containing edges form one forced directed cycle
through the all-A vertex and the L-1 C-vertices, the remaining h-L
edges are A^L loops, and every Euler circuit spells A^(h-1)C up to
rotation; the same argument applies to A^(g-1)C) have noisy read laws

    q_j=P0(1+Z/j),   Z=sum_(i=1)^L (P_i/P0-1),

where P0 is the all-A product law, and P_i is the corresponding
one-C-at-i product law. Under P0 the summands are independent
mean-zero variables with variance v5=45472/855 each. Every ratio
P_i/P0 is at least 1/57, hence q_h/P0>=1/57, even at h=L+1.
It follows that

    KL(q_g || q_h) <= chi^2(q_g,q_h)
                   <= 57 L v5/(g^2 h^2).

For a test with both errors <=delta=2^-t, Bretagnolle-Huber
gives n KL>=ln(1/(4delta))=(t-2)ln 2. Since t>=3 and
g>=B/2, the unrestricted minimax sample threshold obeys

    N*(B,L,delta) >= (ln 2)/(684 v5) * B^4 t/L.

The lower bound applies even when the estimator knows B. For B=L
use the fixed-full-read lower bound in
[sparse-offset-obstruction-506.md](sparse-offset-obstruction-506.md).
These are analytical statistical comparisons; they are not a
claim of a new Lean minimax theorem or an upper bound for genomes
outside (C*).

## 8. Bounded checks and limitations

Run `python3 docs/research/verify_506_filtered_all_lengths.py`.
Recorded counts: 60,914 pilot scale cases; 1,859,746 two-grid
containment cases; 11,622 variance/guard cases; 6,504 oracle spectrum
cases.
The tests check pilot scale/guard arithmetic on sampled scales,
two-grid containment on randomly sampled means (not an exhaustive
grid), variance and amplification scale inequalities, and
oracle-level assembly count recovery with clean-Hamming proxy
clusters on small examples. They do NOT assert the pilot
Bernstein/Chernoff tail exponents, the K0/K1 union bounds, or the
coverage union; those are supplied by the analytical argument, not
by the script. They do not
establish concentration or theorem validity independently.
The algorithm is an unreviewed analytical candidate. Independent
review must check its conditional sample splitting, early pilot
stop, fine-grid containment, word-RAM guards and dependence on
the kernel-checked count-one lemma. It remains only a subclass
route: highly ambiguous genomes, e.g. sparse defects in a long
background, are not addressed.
