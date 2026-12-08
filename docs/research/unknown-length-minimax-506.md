# Unknown-length minimax assembly: clean sharp order and fixed-L noisy sharp order

Date: 2026-12-07. Issue #506. Epistemic status: analytical proofs, pending independent review and Lean verification; not manuscript results yet.

## Benchmark

For \(B\ge L\ge2\), let \(\mathcal C(B,L)\) be circular DNA rotation classes of lengths \(L,\dots,B\) that are primitive and have singleton length-\(L\) spectrum fibres at their own length. The data are \(n\) iid oriented uniform-start reads, with known symmetric substitution rate when applicable. Define \(N^*(B,L,\varepsilon,\delta)\) as the minimum sample size for maximal error at most \(\delta\) on this class; the unrestricted comparator may know \(B,L,\varepsilon,\delta\) but not the true length. Our estimator is not given \(B\) or \(G\). Take \(0<\delta\le1/8\).

The prior criterion singles out this class but does not by itself define minimax risk. No finite \(n\) suffices uniformly over the unbounded union (see the lower bound). Pointwise eventual consistency and finite-cap minimax competitiveness are distinct.

## 1. Structural lemma: heavy edges are vertex-disjoint paths/cycles

Let \(c\) be the read count spectrum of a singleton fibre at length \(G\). Its directed order-\((L-1)\) de Bruijn multigraph is connected and balanced on positive support. Each Euler circuit spells a circular genome with this spectrum. We use edge *types*, not distinguishable edge copies.

At every vertex \(v\), at most one outgoing edge type has multiplicity at least two. Suppose two types \(a,b\) each occur at least twice. Start an Euler circuit at \(v\); split it into consecutive first-return excursions to \(v\). Each excursion begins with one outgoing edge type. The excursions can be permuted arbitrarily, giving Euler circuits with the same count spectrum. Their cyclic sequences of outgoing types at \(v\) must agree up to rotation if the genome spellings are rotations. But one ordering groups excursions by type (each type appears in one cyclic block), and another splits the \(a\) excursions into two nonempty blocks separated by \(b\) excursions (also split into two nonempty blocks). Put other types after these blocks. The number of cyclic \(a\)-blocks differs, contradiction. Thus the heavy outgoing degree is at most one. Reverse the Euler circuit and apply the same excursion argument to incoming types to obtain heavy indegree at most one.

Consequently the subgraph of edge types with multiplicity >=2 is a disjoint union of directed paths and directed cycles (isolated vertices immaterial). If the support branches, some outgoing edge has count one. If the support does not branch, it is a simple directed cycle, whose counts are all equal; primitivity forces that common count to be one. Thus every primitive singleton-fibre genome has
\[
 \min_{w:p_S(w)>0}p_S(w)=1/G.
\]
This is stronger than the previously used gcd-one fact; no assertion about general primitive genomes without singleton fibres.

## 2. Uniform lower bounds for unknown length

For \(g\ge L\), compare \(S=A^{g-1}C\) and \(T=A^gC\) of lengths \(g\) and \(h=g+1\). Both are primitive and singleton because their spectra determine the single C. The clean read law is a mixture of \(A^L\) and the \(L\) distinct one-C words, with total one-C mass \(L/g\) or \(L/h\) and identical conditional law given one C. For \(g\ge L\), \(h>L\), the directed KL from smaller to larger is bounded by chi-square:
\[
 D(p_g\Vert p_h)\le \frac{L}{g^2(h-L)}.
\]
This remains valid at \(g=L\) (the clean smaller law has no all-A mass).
For every \(B=h\ge L+1\) the resulting lower bound is
\[
 N^*(B,L,0,\delta)\ge c\frac{B^2(B-L)}{L}\log(1/\delta),
\]
since \(g=B-1\ge B/2\). For \(B\ge2L\), the KL upper bound simplifies to \(O(L/B^3)\). Any estimator with error <=δ under both induces a binary test, so Bretagnolle--Huber yields
\[
 N^*(B,L,0,\delta)\ge c (B^3/L)\log(1/\delta)
\]
with absolute c for δ<=1/8.

For \(0<\varepsilon<1,\ \varepsilon\ne3/4\), let \(P_0=K_A^{\otimes L}\), \(P_j\) be its replacement by \(K_C\) at coordinate j. Then \(q_g=P_0+g^{-1}\sum_j(P_j-P_0)\). Under \(P_0\), the likelihood-ratio increments \(P_j/P_0-1\) are independent centered variables, and their variance is
\[
 v_\varepsilon=\chi^2(K_C\Vert K_A)
 =(1-4\varepsilon/3)^2(1/(1-\varepsilon)+3/\varepsilon).
\]
Since \(q_h\ge(1-L/h)P_0\),
\[
 D(q_g\Vert q_h)
 \le \frac{L v_\varepsilon}{g^2h^2(1-L/h)}.
\]
Hence \(N^*(B,L,\varepsilon,\delta)\ge c_\varepsilon (B^4/L)\log(1/\delta)\) for \(B\ge2L\). No exponential-in-L constant. These are information-theoretic lower bounds even for arbitrary algorithms given B. Fixing L and sending B to infinity also proves that no finite sample size gives uniform risk <=δ over all lengths. The noisy formula excludes ε=1 (zero entries in K_A); the clean formula is separate.

## 3. Sharp clean upper bound uniformly in L (length-blind)

Theorem (analytical): a single deterministic estimator, not given G, B, or δ, recovers every S in the promise class with probability at least 1-δ if
\[
 n\ge C(G^3/L)\log(1/\delta),
\]
for an absolute C and every \(2\le L\le G\). It can be implemented in uniform word-RAM \(O(nL+G)\) time (indeed with an O(n)-length output cap on failure). Consequently for B>=2L it attains minimax \(N^*=\Theta((B^3/L)\log(1/\delta))\) up to absolute factors, against unrestricted length-blind competitors even supplied B.

### Algorithm

First, if at least one read exists and all reads are rotations of the first
read, return that first read. Rotation equality is testable by linear-time
string matching in a doubled word, hence the scan costs O(nL). This
shortcut gives the exact full-length guarantee discussed below.
Otherwise split reads into two halves n1,n2 (return fixed fallback on too few). Obtain empirical first-half law \(\hat p\) on its observed support E, and its smallest positive coordinate m. Enumerate integer candidate lengths \(k\in[0.9/m,1.1/m]\) with k>=L. For each, round \(k\hat p(w)\) to integer \(a_w\) on E. Retain only if all a_w>0, sum a=k, counts balanced and connected, and \(\max_{w\in E}|a_w/k-\hat p(w)|\le m/20\). Candidate law zero outside E. There is at most one candidate per length. Select the candidate with greatest approximate second-half log likelihood (additive error <=1/8 in the total log score), then return an Eulerian spelling. Return fixed fallback if none or if a second-half type is outside E. No need to decide singleton-fibre status of other candidates. Use a runtime guard as below.

### Full-length boundary

If G=L, all error-free reads are rotations of S, so the shortcut is
correct for every n>=1. The class at B=L includes multiple primitive
rotation classes, hence N*(L,L,0,δ)=1 for δ<=1/8. No length is given to the
estimator even in this special case.

For a primitive G>L, the complete true support cannot lie in one
length-L rotation class. Otherwise all consecutive length-L windows would
have equal nucleotide counts, implying S_i=S_{i+L} at every circular
position. Invariance under shift L would give a nontrivial period
gcd(G,L)<G, contradicting primitivity. Thus on the first-half
complete-support accuracy event F below the shortcut cannot fire
incorrectly. More explicitly, for G>L the largest rotation-class mass is at most
1-1/G, so an erroneous shortcut has probability at most
(1-1/G)^(n-1); this is at most δ/8 in the sufficient sample regime.
Alternatively the wrong shortcut is impossible on F. Enlarge the
absolute sample constant to pay this union term. The probability
order and runtime estimates are unchanged. The difficult near-full-length interval L<B<2L is not
claimed sharp: the lower bound above is B²(B-L)/L, versus the general
upper B³/L.

### First-half accuracy

On \(F:\|\hat p-p_S\|_\infty\le1/(100G)\), support E equals true support (clean observations cannot introduce new types); by §1, \(m\in[0.99,1.01]/G\). The dimension-independent bound \(\mathbb E\|\hat p-p_S\|_2^2\le1/n_1\) and bounded differences for the L2 norm (a change of one read changes the norm by <=sqrt(2)/n1) give \(\Pr(F^c)\le\delta/2\) when \(n_1\ge C_0 G^2\log(2/\delta)\), with absolute C0. True G lies in the enumerated interval, rounding recovers the true counts, and the true law is retained.

Every retained candidate has length between \(0.9G/1.01\) and \(1.1G/0.99\), and law within \(0.01/G+1.01/(20G)<0.061/G\) of \(p_S\) coordinatewise. Thus both lengths lie in [0.89G,1.12G]. If its length equals G, its spectrum is the true one.

For any distinct-length candidate, write the counts of smaller and larger lengths as c,d, lengths g,h, and Δ=h-g>0. They have identical positive support. If d_w<c_w, then c_w/g-d_w/h>=1/h>=1/(1.12G), impossible. Therefore k=d-c is a nonnegative balanced integer circulation, sum k=Δ. A count-one edge in either spectrum must have count one in the other: otherwise their probabilities differ by at least 2/(1.12G)-1/(0.89G)>0.6/G. In particular changes are supported on heavy edges of the true genome. By §1, the positive support of k is a disjoint union of directed simple cycles, each of length <=Δ and total number of edges <=Δ. There is at least one unchanged count-one edge.

### Separation by periodicity

Let \(M=\sum_{w:k_w=0}c_w\), the number of unchanged-edge occurrences in the smaller circular spelling. Always M>=1. If Δ<=L/4, we have M>=L-2Δ>=L/2.

Proof: there is a transition from a changed cycle edge to an unchanged edge in the smaller cyclic Euler spelling, since both occur. Index the first unchanged edge by 0. Its first L-1 symbols form a vertex on a changed cycle of period p<=Δ. That cycle extends to a bi-infinite p-periodic sequence. The last symbol of edge 0 differs from the next letter of the periodic continuation (otherwise edge 0 would be the same outgoing cycle edge). For any t=0,...,L-1-2Δ, the length-L window at offset t shares L-1-t>=2Δ symbols with this periodic sequence and contains the divergent symbol. If it belonged to any changed cycle of period q<=Δ, it would be a substring of a q-periodic sequence agreeing with the former p-periodic sequence for at least p+q symbols. Two bi-infinite p- and q-periodic sequences that agree on p+q consecutive symbols agree everywhere: agreement implies the first sequence is q-periodic by comparing positions i and i+q for i=0,...,p-1 and using its p-periodicity, then equality on q positions suffices. This contradicts the divergent symbol. Thus L-2Δ distinct circular starts (since L<=g) give unchanged edges.

For squared Hellinger distance in the convention \(H^2=1-\sum\sqrt{p q}=(1/2)\sum(\sqrt p-\sqrt q)^2\), unchanged edges give
\[
 H^2(c/g,d/h)\ge \frac{M}{2}(1/\sqrt g-1/\sqrt h)^2
 \ge \frac{M\Delta^2}{8h^3}.
\]
For Δ<=L/4 use M>=L/2; otherwise M>=1 and Δ>L/4. In both cases
\[
 H^2\ge L\Delta/(32h^3) \ge c_1 L\Delta/G^3
\]
for an absolute c1>0 (e.g. 1/48). This is the key length-dependent separation. It does not hold for arbitrary spectra; both the first-half closeness filter and singleton truth matter.

### Second-half testing

Condition on first half satisfying F. For any retained law q different from truth p, with length difference Δ, second-half likelihood ratio satisfies
\[
 \Pr_p[\log(\mathcal L_q/\mathcal L_p)\ge -1/4]
 \le e^{1/8}\left(\sum_w\sqrt{p_wq_w}\right)^{n_2}
 \le e^{1/8}\exp(-c_1 n_2 L\Delta/G^3).
\]
This is Markov on square-root likelihood ratio. Approximate log scores accurate to 1/8 imply a selected wrong law meets that event. At most two candidates for each Δ≥1, so the sum is a geometric series, bounded by δ/2 for \(n_2\ge C_1(G^3/L)\log(2/\delta)\). No extra log G factor. Since L<=G, this also pays the first-half G² cost. The selected true spectrum has unique circular spelling, so the output is correct modulo rotation.

### Uniform runtime

On any input, m>=1/n1, so hmax=floor(1.1/m)<=1.1n1. Trie/hash-free direct alphabet tries count both halves and build prefix/suffix vertex identifiers in O(nL); graph edge identifiers are shared across all candidates. Candidate enumeration, rounded count checks and balanced-degree checks use O(hmax |E|) word operations, and connectivity can be checked once on common E. Scoring uses aggregated second-half counts, not one likelihood computation per read per candidate. Tabulate approximations to log j for integers j=1..hmax with absolute error <=1/(32n); compute sum of counts times log a_w minus n2 log k. The total error <=1/16, allowing further rounding <=1/16. Fixed-point word arithmetic on O(log(n+2))-bit words (constant multiples allowed) suffices. A constructive O(log(n+2))-operations per log uses binary range reduction and log y=2 sum_{t>=0} ((y-1)/(y+1))^(2t+1)/(2t+1) for 1<=y<2 (ratio<=1/3), plus log 2; O(log n) terms and O(log n) guard bits ensure the stated precision. Score sums fit O(log n) bits at this scale. Integer rounding, products of O(n) values, and the guard fit constant many words. Thus precomputation O(hmax log(n+2)), scoring and validation O(hmax |E|), final Euler spelling O(hmax+|E|L). Before expensive processing, return fallback if hmax(|E|+ceil(log2(n+2)))>K nL for an absolute K (choose a generous fixed constant; multiplication fits). On F, hmax<=1.12G and |E|<=G, and n>=C G^3/L>=C G². Then \(G^2+G\log(n+2)=O(nL)\) uniformly (use monotonicity of log(n+2)/n for n>=2 and n>=G²). Guard never triggers in the success regime. Output fallback A^L costs O(L) if needed; selected length <=1.1 n1. Thus runtime O(nL+G) on arbitrary reads from a true length G>=L, with no L-dependent hidden factor and no true G used. This is an analytical RAM bound, not a measured performance result.

## 4. Fixed-L noisy upper bound, length-blind

For fixed L and fixed rational informative ε, form full observed histogram on 4^L words and invert tensor substitution matrix. Let \(\tilde p\) be the resulting exact rational clean-law estimate. Each coordinate is a bounded iid statistic (inverse product); let \(b=(1-\varepsilon/3)/|1-4\varepsilon/3|\). For \(t=b^L\sqrt{2\log(2\,4^L/\delta)/n}\) (a conservative bound), Hoeffding and union bound give \(\max|\tilde p-p|\le t\) with probability >=1-δ. The algorithm accepts δ, not G or B. It discards coordinates <=2t, takes m=min of the remaining entries, and sets \(\hat G=\mathrm{round}(1/m)\). If \(t\le1/(10G^2)\), zero coordinates are excluded, all positive coordinates retained, and §1 gives |m-1/G|<=t. Thus |1/m-G|<=G² t/(1-Gt)<1/2; length rounding exact. Then round \(\hat G \tilde p\) on retained coordinates and validate spectrum, return Euler spelling. If no entries or invalid spectrum or length >n+L return fallback; this cap does not affect the guarantee. Confidence threshold can use rational conservative bounds, e.g. dyadic δ and an integer power of two >=sqrt(log/n), with fixed constant overhead. Complexity O_{ε,L}(n+G) in a bounded-word model with fixed rational channel: histogram/inversion finite dimension, exact arithmetic word sizes O(log(n+2)+log(1/δ)) or cap trivial inputs with confidence too demanding. Runtime claim here is fixed-L; do not mistake for a uniform-L algorithm.

Hence for each fixed L, fixed \(0<ε<1, ε≠3/4\), and B>=2L,
\[
 N^*(B,L,\varepsilon,\delta)
 =\Theta_{\varepsilon,L}(B^4\log(1/\delta)),
\]
attained by one efficient algorithm that is not given G or B. Upper constant exponential in L, lower constant improves as 1/L: an explicit sharp uniform-in-L noisy rate remains open. The companion note proves constant-factor competitiveness in a restricted positive-noise range without giving such an explicit rate.

## 5. Bounded computational falsification

Run `python3 docs/research/verify_unknown_length_structure.py` from the
repository root. A complete binary necklace census through G=16 and
quaternary necklace census through G=7, including periodic competitors
when computing each full fibre, checked 106,324 primitive singleton
instances. The heavy-degree bound and minimum-count-one condition passed
all instances. The script checked 23,725 positive heavy-cycle
increments (one cycle with multiplicity 1, 2, 3 or two distinct cycles
with multiplicity 1), including the exact integer lower bound
M>=max(1,L-2Δ) and a numerical Hellinger sanity check. This finite
evidence is not the proof.

## 6. Follow-up: constant-factor noisy competitiveness

See [the companion proof candidate](unknown-length-competitiveness-506.md)
for the strengthened lower bound valid for B>=L+1 at fixed positive noise,
and a polynomial-time algorithm attaining the unrestricted minimax order
for rates below (33-3 sqrt(21))/50, without an input ceiling. The proof
does not give an explicit sharp noisy sample-count formula or a linear-time
algorithm. All these statements are research proofs, not Lean claims.

## 7. Next frontier

* Noisy first-half estimation using #505 prefix peeling with a data-derived cap, and candidate length testing exploiting changed short periodic cycles, not generic inversion.
* Sharp variable-L noise penalty: compare \(B^4/L\) with known-G hard parity pairs; neither suffices to establish a matching general upper.
* Independent proof check, exhaustive small spectrum census for structural lemma and separation. Avoid generalizing to near-identity or alignment accuracy, arbitrary nonprimitive genomes, or exact geometric MAP optimization.
* Prior art: De et al., *Noisy population recovery in polynomial time*, arXiv:1602.07616; Polyanskiy et al., *Sample complexity of population recovery*, COLT 2017; Shomorony et al., *Do read errors matter for genome assembly?*, arXiv:1501.06194. These are relevant, but not an exhaustive novelty audit of the above genome-specific unknown-length result.


## Subsequent sharper clean result

The [all-length sharp clean proof](clean-sharp-all-lengths-506.md) replaces
the unresolved near-full interval L<B<2L with an explicit uniform
analytical minimax formula B²(B−L)/L times log(1/δ) for every B>L,
and one clean read for B=L. The new deterministic polynomial-time
estimator uses two-read support generation, chain representative
concentration and penalized finite-list likelihood. The present
note remains the input-linear construction for B>=2L and the
fixed-L noisy result. Formal verification remains pending.

## Subsequent fixed-L leading constant

The [fixed-L-exact-minimax-506.md](fixed-L-exact-minimax-506.md)
proof candidate gives the exact limiting minimax risk and sample
coefficient as B grows at fixed L, including epsilon=1, and a
deterministic length-blind fixed-L input-linear estimator attaining
that limit. Its variable-L scope is strictly weaker than the
general competitiveness target.
