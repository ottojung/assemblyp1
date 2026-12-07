# Sharp clean minimax rate for every evaluation length bound

Issue #506, 2026-12-07. Analytical proof candidate; extends the
[previous clean rate](unknown-length-minimax-506.md) beyond B>=2L.
This direct estimator does not require the simulated minimax selector.
No Lean or manuscript claim yet.

## Theorem

For all \(B\ge L\ge2,\ 0<\delta\le1/8\), under the primitive singleton
own-length spectrum-fibre promise,
\[
 N^*(B,L,0,\delta)=
 \begin{cases}
  1,& B=L,\\
  \Theta\left(\dfrac{B^2(B-L)}{L}\log(1/\delta)\right),&B>L.
 \end{cases}
\]
The upper bound is attained by one deterministic polynomial-bit-time
estimator taking only the clean reads, L and δ (no G or B).
Constants are absolute, independent of B,L,δ. For B>=2L,
the earlier separate algorithm also achieves the same order in
uniform word-RAM input-linear time. The new proof makes no
input-linear claim for intermediate B.

Write \(F(G,L)=G^2(G-L)/L\) for G>L. This is increasing in G.
Near full length, \(L<G\le2L\), the order is \(G(G-L)\);
for G>=2L it is \(G^3/L\), up to absolute factors.
The adjacent one-C lower bound in the companion note establishes
\(\Omega(F(B,L)\log(1/\delta))\) for every B>L. It is enough to prove
the pointwise upper at n>=C F(G,L)log(1/δ), plus the full-length case.

## 1. A new structural observation: few chain representatives

For a primitive circular genome of length G, write P(k) for its
number of distinct circular k-windows, including P(0)=1.
For k<G, P(k)>=min(k+1,G). Indeed P(k+1)>=P(k); if equal, every
k-window has exactly one successor, and the strongly connected
support graph is a simple directed cycle (including the k=0 case).
The circular sequence then repeats that cycle, so primitivity
forces P(k)=G. Thus strict growth until G yields the claim.

Let r=G-L>=1. The true L-spectrum support graph E has at most G
edges and at least L+1 distinct edges (use P(L)>=min(L+1,G)).
It has V=P(L-1)>=L vertices. The total excess multiplicity
\[
 \sum_{e\in E}(c_e-1)=G-|E|\le r-1.
\]
In particular the total count on heavy edges c_e>=2 is <=2r.

A junction is a vertex whose indegree or outdegree in edge *types*
is not one. All vertices have both degrees >=1. The number of
out-junctions with outdegree>1 is <=|E|-|V|, likewise in-degree;
hence at most 2r junctions. If there is no junction, the support
is one directed cycle and its primitive spelling has count one
on all edges. Otherwise compress paths through vertices having
one incoming and one outgoing type into directed chains between
junctions, including self-returning chains and chains of one edge.
These chains partition E: follow unique successors at internal
vertices; a chain cannot enter a disjoint all-internal cycle
in a strongly connected graph. Their number is at most the sum
of outgoing edge-type degrees at junctions, <=8r (DNA outdegree<=4).
At every internal vertex, balance forces equality of the two
incident integer counts. Thus all edges on a chain have one
common multiplicity. Select one representative edge per chain,
deterministically from E. The sum of true counts on representatives
is at most 8r+(r-1)<=9r. A count-one edge exists by the previously
proved singleton-fibre structural lemma; hence at least one chain
representative has count one.

## 2. Length-blind candidate support generation

Check the full-length shortcut first: if all n>=1 reads are rotations
of the first read, return that read. This is always correct for G=L.
For G>L, not all population read types are rotations of each other:
equal compositions of all consecutive windows would imply invariance
of S under shift L, contrary to primitivity. Every positive
rotation-class mass >=1/G, so probability of the incorrect shortcut
is <=(1-1/G)^(n-1). For n>=C F(G,L)log(1/δ) this is <=δ/8.
Analyze the subsequent data-split estimator unconditionally, then
union bound with this shortcut event.

Split observations into three disjoint blocks of comparable size
n1,n2,n3. Too few reads: fallback. Generate candidate supports using
first block only. All retained supports must contain the first read
u (a true support necessarily does).

(a) Near-full generator: for each pair of distinct first-block sample indices in a fixed disjoint pairing (their genomic intervals may overlap),
enumerate all h=L,...,2L and relative circular starts d=0,...,h-1.
Place both reads on the h-circle, retain a spelling only when
assignments agree and cover the entire circle; record its complete
L-spectrum support. The candidate support need not initially be
the support of a singleton spelling. Deduplicate supports.
For L<G<=2L, a uniform independent pair covers the truth iff
its displacement lies in [G-L,L], with probability at least 1/G.
Thus at n1>=C G log(1/δ), the correct support occurs except with
probability <=δ/8. This is paid by F(G,L)>=G for r>=1.
All candidates arising from these supports will be capped at h<=2L.

(b) Large-genome generator: include the observed first-block support
E_obs ONLY if min(n1,n2)>=K L² t, where t is a rational/integer
constant-factor upper approximation to log(16/δ), and K an
absolute constant sufficiently large. This guard uses no G.
For G>2L and n>=C F(G,L)t, the guard passes, since F(G,L)>=G²/2>=2L².
With probability >=1-δ/8 E_obs equals the entire true support (coupon
collector; n1>=C G²t suffices), and second-block empirical law obeys
\(\|\hat p-p\|_\infty\le1/(100G)\) by the dimension-free L2 bound
and bounded differences in the companion note. For G<=2L when
the guard passes, the same statements hold since n1,n2>=K L²t>=K G²t/4.
Consequently on this good event E_obs is the true support. In the
latter near-full case this generator is unnecessary for success,
but its guard is important: it prevents a spurious estimated
length arbitrarily larger than G in the later selection analysis.

Candidates originating only from (a) are capped at 2L; candidates
from (b) can have any length in the finite estimated interval below.
Use deterministic support ordering and graph-chain representatives so
the same support cannot generate multiple different counts at a fixed h.

## 3. Recover candidate counts from chain representatives

For every candidate support E, require nonempty connected strongly
connected graph, containing u. Compute its junctions and chains.
If nonbranching, use its single-cycle primitive spelling with
all counts one, provided length>=L and applicable cap.
Otherwise estimate the empirical probabilities \(\hat p_e\) on
the selected representative edges from the independent second block.
If m=min representative frequency is zero, skip support.
Enumerate integer h in [0.9/m,1.1/m], h>=L and subject to the
support's cap. Round h times each representative empirical
frequency to a positive integer, assign it to all edges of that
chain, and validate balance, total h, connectivity and
\[
 \max_{\text{representatives }e}|a_e/h-\hat p_e|\le m/20.
\]
Retain only primitive singleton-spectrum candidates by gcd-one and
exact weighted matrix-tree/factorial test (see noisy companion).
Return one Eulerian spelling per valid count vector, deduplicate
by full integer spectrum/rotation class.

For the true support, the chosen representatives depend only on
the support, not on the second block. If branching, their count sum
<=9r. For any representative of count c_e, Bernstein for the
empirical frequency gives
\[
 P(|\hat p_e-p_e|>1/(100G))\le
 2\exp[-n_2/(C_0G c_e)]
\]
with absolute C0 (variance <=c_e/G). There is no need to observe
every edge of the support. For n2>=C G r t, the union bound is
<=δ/8: put x_e=9r/c_e>=1, use exp(-A x_e)<=exp(-A)/x_e for A>=1
and sum 1/x_e<=1. This is the step that eliminates a spurious
log G factor when r is small. For the large-genome generator one
may alternatively use its global concentration event.
Since a representative count equals one, m in [0.99,1.01]/G.
Thus true length G is enumerated and its exact counts retained
(same rounding and closeness proof as earlier clean note).
The cap 2L allows the true G when the support is generated by (a).

On these good events every candidate from (b) has h<=1.12G;
every one from (a) has h<=2L<=2G. Hence **all retained candidate
lengths <=2G** in the probability argument, despite not being
given G. Also, every retained law on the true support has h in
[0.89G,1.12G] and coordinate distance <=0.061/G from truth,
unless the support is nonbranching and the candidate equals truth.
The coordinate statement follows from equality of multiplicities
along chains and the representative estimates.

## 4. Length-sensitive separation on the true support

Use the earlier clean proof: if a different retained candidate
has the true support, write smaller/larger lengths g,h, Δ=h-g>0
and counts c,d. If some count decreased, its normalized difference would be >=1/h>0.6/G, contradicting the 0.061/G coordinate closeness to truth. Thus d-c>=0, and every changed edge
had multiplicity >=2 in the true spectrum (a count-one edge in
either spectrum remains count one, by coordinate closeness).
The earlier periodicity argument gives
\(H^2(c/g,d/h)\ge c_0L\Delta/G^3\) with absolute c0.
Here H² is one minus Hellinger affinity.

If r>G/4 this is at least (c0/4) Δ/F(G,L).
If r<=G/4 we can do better using the total heavy mass bound.
Let K be the set of changed edges, let a=sum_{K}c_e, and
M=sum_{E\\K}c_e. Counts outside K are unchanged. Since one of the two compared
spectra is the truth, M is indeed their count in the truth; in
any case the weaker bound below suffices: a<=2r whether the
truth is the smaller or larger spectrum, and g>=0.89G, so
M=g-a>=0.89G-2r>=0.39G.
If truth is the smaller spectrum, a<=2r; if truth is larger,
a+Δ<=2r, so again a<=2r. The respective probabilities of group K
are p_K=a/g and q_K=(a+Δ)/h. Their difference is ΔM/(gh)>=c Δ/G;
their sum is <=C(r+Δ)/G. By Cauchy-Schwarz, grouping into K and
its complement cannot increase Hellinger distance, and
\[
 H^2\ge \tfrac12(\sqrt{q_K}-\sqrt{p_K})^2
 \ge (q_K-p_K)^2/[4(p_K+q_K)]
 \ge c_1\Delta^2/[G(r+\Delta)]
 \ge c_2\Delta/(Gr)
 \ge c_2\Delta/F(G,L).
\]
The penultimate inequality uses r>=1 and Δ>=1. Consequently
every distinct-length retained candidate on the true support
has \(H^2\ge c_3\Delta/F(G,L)\). A same-length retained candidate
has the true counts (unique rounding), hence the same rotation
class by the singleton promise. At most two retained same-support
candidates per Δ, one on either side of G.

## 5. Third-block selection without knowing the length

Maximize the exact third-block likelihood multiplied by
\(\beta^{h-L}\) for fixed \(\beta=1/64\) (or a smaller fixed
rational). This is only a finite candidate-list optimization,
not exact geometric MAP over all genomes. Let p be the true
retained law and q a wrong retained candidate of length h.
Conditional on the first two blocks, Markov on the square-root
likelihood ratio gives
\[
 P_p[\mathcal L_q\beta^{h-L}\ge
       \mathcal L_p\beta^{G-L}]
 \le 8^{G-h}\exp(-n_3 H^2(p,q)).
\]
Likelihood of the truth is positive almost surely even for
clean zeros. The third block is independent of the candidate list.

For same-support wrong candidates use §4 and sum the geometric
series over Δ with at most two candidates per Δ. The factor
8^{Δ} for shorter lengths is absorbed by choosing
n3>=C F(G,L)t. Result <=δ/8.

For different-support candidates, every retained candidate length
h<=2G on the good events. A support difference gives
\(H^2(p,q)\ge1/(2\max(G,h))\ge1/(4G)\), since at least one type
has positive integer count in exactly one law. Every retained
rotation class contains the common read u, hence at length h
there are at most \(4^{h-L}\) such classes (rotate to place u
first, then append h-L letters). This is a counting bound,
not enumeration of the exponential universe. Therefore
\[
 \sum_{h=L}^{2G}4^{h-L}8^{G-h}
 =4^r\sum_{h=L}^{2G}2^{G-h}\le2\,8^r.
\]
The union bound gives <=2*8^r exp(-n3/(4G))<=δ/8 for
n3>=C G(r+t), paid by C F(G,L)t. This avoids a log G penalty
when r is small. The cap h<=2G on good events is essential:
without it, longer near-equal laws and extremely small δ can
invalidate this simple argument.

Sum the shortcut, generation, concentration and selection error
probabilities (at most six δ/8 terms, use generous constants).
For G=L the shortcut succeeds surely as soon as n>=1.
Thus the asserted uniform rate holds.

## 6. Computational complexity

Candidate support enumeration uses O(nL²) pair placements, each
covering at most 2L positions and computing a spectrum by explicit
O(L²) work; polynomial. The observed support generator adds one.
Each support's inferred length hmax<=1.1 n2 since m>=1/n2
whenever positive, or its pair cap 2L. Chain compression,
count propagation, determinant/factorial membership validation,
Euler spelling, deduplication and candidate scoring all polynomial
in nL. Exact likelihood comparisons can expand integer powers,
with O(n log h+h) bits including the factor 64^{-(h-L)}, so
no exact-real oracle is needed. Dyadic confidence exponent t
can be compared to n with a guard: after the full-length shortcut,
if t>n return fallback, harmless in the guarantee regime.
Use a conservative integer t for the concentration/log terms.
All outputs have length O(n+L), including fallback.

This is deliberately a polynomial-bit-time existence proof.
The earlier deterministic word-RAM input-linear result remains
stronger computationally for B>=2L. Further work should implement
and independently audit the full new estimator and seek lower
runtime in the near-full range. The theorem is about clean reads,
not the noisy variable-L minimax formula.



## 7. Reference implementation and finite evidence

Run `PYTHONDONTWRITEBYTECODE=1 python3 docs/research/verify_506_clean_sharp.py`.
The deterministic reference implements pair-supported candidate generation,
chain compression, representative rounding, exact gcd/BEST membership
test using a directed weighted Laplacian determinant, Eulerian spelling
and exact rational penalized scores. A complete binary necklace census
through G=12 checked the membership test on all spectra against actual
rotation-class fibre enumeration, and checked the new chain bounds on
5,451 primitive singleton spectra (1,847 branching). Six sampled
assembly regression cases passed, covering G=L, L<G<2L, G=2L and
G>2L. A deterministic check also passed with deliberately incomplete
first-block support; the two-read generator supplied the correct
support. An initial small-n sample regression failed the strict
representative-frequency filter, as possible below the sufficient
sample bound; the passing sampled regressions use larger n. No
practical or input-linear runtime claim follows from these tests.
