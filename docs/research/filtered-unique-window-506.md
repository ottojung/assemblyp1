# Filtered count-one window length certificate at exactly 5% noise (#506)

Status: **unreviewed analytical proof candidate** (ChatGPT, 2026-12-11 UTC).
This is an extension of the stable-threshold idea in draft PR #538,
with a conditional integration with the bounded-ambiguity generator in
draft PR #536. Neither dependency is assumed merged. The length
certificate below is self-contained. No Lean result, uniform minimax
result, or completed milestone is claimed.

## 1. Claim

Fix an algorithm-design constant Q >= 1. Let S be a primitive oriented
circular DNA word of unknown length h, with 2 <= L <= h and 5h < 6L,
observed through iid uniform starts and independent 5% substitutions.
Define
k = h-L, b = ceil(log2 L), b_h = ceil(log2 h), R = 2^Q,
A = max(Q+32, A_gen), a = ceil(sqrt(A L b)),
a_h = ceil(sqrt(A h b_h)). Here A_gen is any fixed alignment constant
required by the chosen candidate generator; for the certificate alone
take A_gen = 0.

Suppose a subgroup H0 of Z_h of order <= Q exists such that

    D_s(S) >= 2k + 12(Q+1) a_h  for every s outside H0,          (A)

where D_s is the full circular Hamming distance to shift s. Neither
S, h, H0, nor a separation parameter is supplied. There is a
deterministic guarded length certificate using O_Q(nL+L) worst-case
bounded-word operations on every explicit input, returning h with
probability at least 1-2^(-t-2) when n >= C_Q L^3(t+2), t>=3.
The constants may depend on fixed Q and the fixed channel, not L,h,t.

For 1<=Q<=31, conditional on the independently reviewed and integrated
#536 near-full candidate generator, the length certificate can be
combined with that generator to give a single-output length-blind
estimator on (A) with O_Q(nL+L) work, sufficient samples
O_Q(L(t+log L)) when B=L and O_Q(L^3 t) when B>L and h is in the band.
This is only a subclass guarantee, not a uniform #506 solution. The
previous Q<=6 restriction arose from trying to infer the denominator of
a single unknown numerator fraction c/h. Here we identify a count-one
window and estimate its mass instead; no rational numerator ambiguity.

The separation condition can also be stated directly: for every anchor
start a0, at most Q starts s have Hamming(W_a0,W_s)<12(Q+1)a.
This condition follows from (A) by deleting at most k coordinates.
The proof below only needs this cardinality bound, not subgroup closure.
The companion [filtered-spectrum-506.md](filtered-spectrum-506.md)
uses this observation to avoid the candidate-generator dependency
and derive a stronger, self-contained subclass result. Both notes
remain unreviewed analytical candidates.

## 2. Many unique windows (no singleton-fibre lemma needed)

For a primitive circle of length h, let p(j) count distinct cyclic
length-j windows, including p(0)=1. The prefix map from occurring
(j+1)-windows to j-windows is surjective, so p(j+1)>=p(j).
If j>=1 and p(j+1)=p(j), each j-window has a unique right extension.
The sequence of j-windows along the circle then follows a deterministic
successor map. Since the sequence returns to its initial state after h
steps, it is a cycle, of period d dividing h and with d<=p(j).
If p(j)<h, then d<h and the first letters of those windows repeat with
period d, contradicting primitivity. For j=0, equality means one
occurring letter, also contradicting primitivity when h>=2.
Thus p(j) grows by at least one whenever it is below h, and
p(L)>=min(L+1,h).

If u of the p(L) types have multiplicity one, counting all h starts
gives h>=u+2(p(L)-u), i.e. u>=2p(L)-h.
At h=L every window is unique. Otherwise, in the strict near-full
band, u/h >= (2L+2-h)/h > 2/3. Hence a uniform anchor start has a
globally unique clean length-L window with probability at least 2/3.
This is true even without the singleton-spectrum-fibre condition.
The certificate needs only this probabilistic event; it never observes
the anchor's clean window or its latent start.

## 3. A stable rare-event filter

Use a noisy anchor R0 with latent start a0. Let W_s be the clean
length-L window at start s, and let d_s=Hamming(W_a0,W_s).
Write lambda=14/15, eps=1/20, p0=29/300. The conditional mean of
Hamming(R0,W_s) given a0 is eps L+lambda d_s. Hoeffding and a union
bound over h<2L windows give a good anchor event

    |Hamming(R0,W_s)-(eps L+lambda d_s)| < a  for all s,

of failure <=4L exp(-2a^2/L) <= 4L 2^(-2Ab) <=1/64.
For a fresh noisy read Y at start s, conditional on R0,a0,s the
unshifted Hamming score has mean

    mu_s=eps L+lambda Hamming(R0,W_s).

For a good anchor, mu_a0 <= p0 L+a. For s-a0 outside H0,
d_s >= D_(s-a0)-k >=12(Q+1)a and hence
mu_s > p0 L+(8Q+7)a, because 12(Q+1)lambda^2-lambda>8Q+7.
Each of the Q+1 thresholds T_j=p0 L+(8j+4)a, j=0,...,Q, has
endpoints T_j^-=T_j-2a and T_j^+=T_j+2a. The disjoint
expanded bands [T_j-3a,T_j+3a] contain no outside-coset mean;
at least one contains no mean at all (at most Q coset starts).
Every central-threshold latent set T={s:mu_s<=T_j} contains a0
and has size c in [1,Q].

Set eta=exp(-2a^2/L), e=1/(1024 R L^2). Since A>=Q+32 and
L<=2^b, eta<=2^(-2Ab)<=e. The one-sided score error at a distance
>=a from its mean is <=eta, conditional on R0,a0,s. For a fixed
threshold pair let p^- and p^+ be its conditional acceptance
probabilities. Then

    p^- <= c/h+eta,   p^+ >= c/h-eta,
    p^- <= p^+ <= Q/h+eta <= (Q+1)/h.

The last inequality follows from e<=1/h. For the empty expanded
band both probabilities are within eta of c/h.

Take an independent training block of m0=C0 L^3 reads, where
C0=128 (Q+1)^2 (1024 R)^2. Compute empirical endpoint frequencies
z_j^-,z_j^+. Their per-read variances are <=(Q+1)/h, so Chebyshev
and a union bound give probability at least 1-1/64 that every
frequency is within e of its conditional mean (condition on the good
anchor). Select the first pair with empirical gap <=4e; if none,
return a group fallback. An empty band supplies such a pair. For
the selected pair p^+-p^-<=6e, hence p^->=c/h-7e.

Let F(Y) be the low-threshold acceptance indicator for the selected
pair, and I(s)=1{s in T}. Conditional on the anchor and selected
training data on the good event, a fresh read has false positive
probability FP<=eta. Writing FN for its false negative probability,

    FN-FP = c/h-p^- <=7e,
    P(F(Y)!=I(s)) = FN+FP <=7e+2eta <=9e.                    (1)

This bound is crucial: we do NOT assume that conditioning on passing
the filter preserves coordinate independence. Instead we compare
the actual filter with the ideal latent-start filter by (1).

## 4. Recover all distinct latent windows in the small cluster

For a coordinate pattern P assigning letters to r<=Q distinct
positions in [0,L), define

    X_P(Y) = F(Y) prod_(i in dom P) M(P_i,Y_i),
    M(x,y) = 59/56 if x=y, -1/56 otherwise.

Empty products are one. |X_P|<=R. Under the ideal filter I(s), the
expectation of the inverse product is exactly

    w_P = #{s in T : W_s matches P}/h,

since substitutions at distinct coordinates are independent before
filtering and E M(x,Y_i)|W_s = 1{W_s[i]=x}. By (1),

    |E X_P - w_P| <= 9 R e = 9/(1024 L^2).                 (2)

The actual second moment is <=R^2 p^- <=R^2(Q+1)/h, regardless
of the dependence between acceptance and the inverse product.

Use a fresh discovery block of m1=C1 L^3 reads, with
C1=512 R^2 [Q+10+ceil(log2(128(Q+1)4^Q))].
Conditional on the anchor and selected training data, fixed X_P
statistics are iid. Hoeffding at tolerance 1/(16L) gives failure
<=2 exp(-m1/(512 R^2 L^2)) for each pattern. There are at most
(Q+1)(4L)^Q patterns of degree at most Q (including empty).
Using L>=b, L<=2^b, and the chosen C1, the uniform failure is
<=1/64. By (2), every discovery estimate is then within 1/(8L)
of its ideal mass, simultaneously, including adaptive queries.
Thus classifying a pattern as positive exactly when its estimated
mass exceeds 1/(2L) recovers its true positivity: the least
positive mass 1/h is >5/(6L).

Start a leaf list with the empty pattern. Process the L positions
in order. For each currently existing leaf, query its four extensions
by the current position. If precisely one is positive, retain the
old leaf. If several are positive, replace the leaf with those
extended patterns. If none are positive, fall back. Stop and fall
back if a split would create more than Q leaves or a pattern deeper
than Q-1. Process only the leaves existing before the current
position, not newly inserted children. On the uniform good event:

- each leaf identifies a nonempty subset of T, the leaves partition T;
- all members of each leaf agree on every coordinate processed so far;
- each genuine split increases the number of leaves, which never
  exceeds c<=Q. There are at most Q-1 splits, so all queried extensions
  have degree <=Q, and the mechanical guards never trigger.

At the end, leaves correspond exactly to distinct clean windows among
T (with multiplicities counted over starts), and their ideal masses are
positive integer multiples of 1/h. If the anchor window is globally
unique, at least one leaf has ideal mass exactly 1/h. Select a leaf of
minimum estimated mass, querying its pattern if needed. Because the
uniform discovery error is <1/(8L), the order between distinct integer
multiplicities is correct (gap >=1/h>5/(6L)). Thus the selected leaf
has ideal mass 1/h on the unique-anchor and all preceding good events.
No prior knowledge of h, the clean anchor, or the multiplicities was used.

Each query uses a constant number of coordinates and an O(L) score
to test F, BUT the score is computed once per discovery read and stored
as one bit, before all queries. A query then costs O_Q(m1), so all
O_Q(L) queries cost O_Q(m1 L); recomputing the score for every query
would invalidate this bound. Alternatively store the accepted read
indices, retaining the original read positions for random access.

## 5. Certify the mass and round the reciprocal

Use an independent certification block of m2=C2 L^3 reads, where
C2=2^18 R^2(Q+1). The filter and chosen pattern are fixed by prior data.
Estimate z=mean X_P. On the preceding good events, Chebyshev using
the actual second moment gives

    P(|z-E X_P| >= 1/(64 L^2))
       <= 4096 R^2(Q+1)/C2 = 1/64.

Together with (2), |z-1/h| < 25/(1024 L^2) < 1/(8h^2)
(the latter uses h<2L). Then z>0 and
|1/z-h| < (1/8)/(1-1/(8h)) < 1/2. Return the nearest integer
to 1/z, unless z<=0 or that integer lies outside the band, in
which case fall back to L.

The probability of a unique anchor is >=2/3. The good-anchor,
filter-training, uniform discovery and final-certification failures
cost at most 4/64 by conditioning and union bound; they need not
be independent of anchor uniqueness. Thus the group returns h with
probability >=29/48 >3/5. Repeat g=64(t+2) disjoint groups and
Boyer-Moore majority cancellation on their length outputs.
Hoeffding gives failure <= exp(-2g/100) <=2^(-t-2).
No majority verification is required for the success event.

## 6. Word-RAM guard and conditional composition

Let M0=1+m0+m1+m2. The group work is
O_Q(M0 L): threshold training and certification each scan one score
per read, and discovery precomputes filter indicators in O(m1 L)
then issues O_Q(L) constant-degree queries at O_Q(m1) each.
Before processing groups check g M0<=n (or <=floor(n/2) in a
two-block composition). Saturate products against the sample count
to avoid overflow. On failure return L (or take the separate guarded
full-length path below). The confidence tape is canonical binary t
and is saturated as a `>n` sentinel: a value t>n can never pass a
sample guard. The sufficient
budgets force t<n (g M0<=n with g=64(t+2) and M0>=1),
so the sentinel never fires on the correctness path.
Arithmetic is exact rational: a query of degree r has common
denominator 56^r, integer numerator products, and sums of at most
m1 or m2 terms. Threshold comparisons are integer cross-products
with denominator 300. Rounding and guard products use bounded
integer arithmetic with a sufficiently large fixed Q-dependent
multiple of log(nL+L+2) bits; fixed Q constants may use a constant
number of words. No real arithmetic is charged as a unit operation.
Computing a by integer square root takes O_Q(log(nL+L+2)) steps;
all scratch indices and output lengths are bounded on bad inputs.
Hence worst-case O_Q(nL+L), and for n>=gM0 the stated sample bound.

For conditional composition only -- this paragraph is conditional on
#536, which is not assumed merged, and must not be quoted as a
standalone result -- take A_gen from #536 and increase C2
if necessary by a fixed constant depending on its single-proposed-
length guard. That guard is O_Q(h(t+2+b_h)) samples; since h<2L
and b_h<=h, it is at most K_Q L^3(t+2) for a fixed K_Q (L>=2), so
C2>K_Q (and a fixed multiple of K_Q in the overall sample
constant) dominates it. Split reads in half; if gM0>floor(n/2),
use its
full-length bounded-ambiguity generator at t+2 on all reads; else
estimate h on the first half and reconstruct at the estimated length
on the independent second half. By (A), both applicable generator
hypotheses follow at the true h. The passed certificate guard pays
the proposed-length generator's O_Q(h(t+2+b_h)) sample guard since
h<2L, b_h<=2L, and M0 is a sufficiently large fixed multiple of L^3.
Errors add by union bound, not by conditioning the generator on its
own alignment events. For B=L, sufficient n=O_Q(L(t+b)) covers the
fallback and any passed certificate path; for B>L, sufficient
n=O_Q(L^3 t) ensures the certificate path. The latter is at the
scale of the existing analytical adjacent-length lower bound
Omega(B^4 t/L) in the band. This comparison is conditional on that
lower-bound proof, and says nothing about all truths at that B.
For B=L, the existing full-read lower bound in #532 gives the
benchmark scale L(t+log L), not a minimax theorem for this subclass.

The standalone certificate proof works for arbitrary fixed Q, with
exponential constants in Q. The combined reconstruction is limited
to the near-full generator's Q<=31 and its other hypotheses.
The proof does not address unbounded ambiguity, short reads, the
entire primitive singleton-spectrum-fibre class, or the uniform
5% minimax target. No formalization or manuscript promotion.

## 7. Reproducible bounded checks

Run `python3 docs/research/verify_506_filtered_unique_window.py`.
The script checks finite primitive circles over the BINARY alphabet
only for the count-one window lemma, exact filtered inverse-pattern
bias under small finite noisy distributions, leaf-refinement /
minimum mass selection with bounded rational perturbations, and
constant/rounding arithmetic. It does NOT assert the C1 discovery
union bound or any concentration event; those are supplied by the
analytical argument, not by the script.
Recorded checks: 36,278 unique-window cases; 7,975 leaf-refinement cases;
88 exact filtered inverse-bias cases; 72,044 constant/rounding cases.
These are bounded tests only. An independent mathematical review
is needed before this proof candidate can be treated as reviewed.
