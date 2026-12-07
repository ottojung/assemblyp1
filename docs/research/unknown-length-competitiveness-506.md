# Constant-factor statistical competitiveness without knowing length

Issue #506, 2026-12-07. **Analytical proof candidate**, independent audit and implementation still needed. This is a polynomial-time existence theorem, not a practical or linear-time algorithm. It attains the minimax sample-complexity order by comparison with the unknown optimum, not by a closed formula for it.

## Theorem

Fix a rational substitution rate
\[
0<\varepsilon<\varepsilon_0=(33-3\sqrt{21})/50\approx0.385.
\]
There exists a single randomized polynomial-bit-time estimator A, receiving only n explicit oriented iid noisy length-L reads and confidence δ (dyadic, 0<δ<=1/8; arbitrary confidence by rounding), not G or a length ceiling B, such that for every B>=L+1>=3,
\[
 n\ge C_\varepsilon N^*(B,L,\varepsilon,\delta)
 \quad\Longrightarrow\quad
 \sup_{S\in\mathcal C(B,L)}P_S[A\not\sim S]\le\delta .
\]
Cε depends only on the fixed noise rate, not B,L,δ. The comparator N* permits unrestricted randomized computation and may even know B. The truth class C is primitive singleton own-length spectrum fibres. The case B=L is excluded (the comparator then receives the exact length via B). Clean variable-L result is treated separately in unknown-length-minimax-506.md.

This is a constructive **statistical competitiveness** result for low/moderate fixed noise, including conventional small substitution rates. It does not establish a sharp explicit expression for N*, constant competitiveness at higher informative rates, practical speed, or exact MAP maximization.

## 1. Strong length lower bound for all B>=L+1

Use the same one-C pair as in the companion note, g=B-1>=L, h=B. For positive noise, every likelihood ratio K_C(y)/K_A(y) is at least \(r_\varepsilon=\min\{1,(\varepsilon/3)/(1-\varepsilon),(1-\varepsilon)/(\varepsilon/3)\}>0\). With P0=K_A^⊗L and Pj its replacement by K_C at site j, the noisy law \(q_h=(1-L/h)P_0+h^{-1}\sum_j P_j\) satisfies \(q_h\ge r_\varepsilon P_0\) even when L/h is near one. Under P0, independent centered increments Pj/P0-1 have variance \(v_0=\chi^2(K_C\Vert K_A)\). Thus
\[
D(q_g\Vert q_h)\le \chi^2(q_g,q_h)\le
\frac{Lv_0}{r_\varepsilon g^2h^2}.
\]
Binary testing gives \(N^*\ge c_\varepsilon (B^4/L)\log(1/\delta)\ge c_\varepsilon B^3\log(1/\delta)\). The latter inequality is the key resource budget. In particular the theorem can require n>=B and n>=C log(1/δ), and still compete up to a constant. This improves the companion lower bound near B=L, without any noise-dependent factor growing with L.

## 2. Generate a polynomial-size candidate list

Split n into independent halves n1,m. For every integer proposed length h=L,...,n, run the deterministic integer-marginal reconstruction from #505 on the first half, with h as proposed denominator; if invalid, discard. Use fixed orders for coordinates, symbols, group ties and candidate processing throughout. At each prefix length j, expand positive recovered prefixes into their four children, at most 4h. Maintain the set of unassigned children, and isolate one via successively restricting a coordinate to a smallest nonempty letter group whenever that coordinate distinguishes remaining candidates; at least halve the set at every step. At most \(d_h=\min(L,\lfloor\log_2(4h)\rfloor)\) coordinates. Estimate the corresponding cylinder probability using the product inverse statistic, round h times the empirical mean and subtract previously assigned matching integer counts. Peel all candidate prefixes, abort on negative counts or failed total/parent consistency, cap support at h. At the final stage require balanced connected spectrum, and obtain Euler spelling. These caps hold even for false h. At most one candidate per h.

We must retain only candidates in the benchmark class. Check gcd of counts is one; this ensures primitivity of every spelling, and by the structural count-one lemma includes the true class. Then use the exact fibre formula already in the paper: for gcd-one, \(N(c)=\tau_r(c)\prod_v(d_v-1)!/\prod_w c_w!\). The directed weighted in-tree count is an integer determinant (directed matrix-tree theorem, with loops excluded in the Laplacian). Compute factorials and determinant by ordinary polynomial-bit-time integer arithmetic: h<=n, at most h positive edges/vertices and O(h log h) factorial bit lengths; determinant via fraction-free elimination or rational Gaussian elimination. Retain iff numerator=denominator. This check is not an exponential enumeration. Distinct retained lengths cannot have identical noisy read laws: the
substitution matrix has eigenvalues 1, λ, λ, λ, so its tensor power
is invertible at informative ε. Equality would imply c/h=d/g
as clean laws, and gcd-one integer counts then force h=g.
Equivalently the clean minimum positive probability is 1/G. Same length has at most one candidate. Sort list by increasing length.

### Generation sample bound, improved via Bernstein

Let \(\lambda=1-4\varepsilon/3>0\), \(b=(1-\varepsilon/3)/\lambda\), \(v=1+\varepsilon(1-\varepsilon)/\lambda^2\). A coordinate inverse statistic \(Z=(1_{Y=a}-\varepsilon/3)/\lambda\) has absolute value <=b, mean 1 if latent base a else 0. Its second moment given a is v, while given another base it is \((\varepsilon/3)(1-\varepsilon/3)/\lambda^2\le v\). Products on <=d coordinates are conditionally independent, so second moment <=v^d, absolute value <=b^d. Bernstein bounds the probability of rounding an h-scaled cylinder count incorrectly by δ/(16hL) when
\[
 n_1\ge C(h^2v^{d_h}+h b^{d_h})\log(16hL/\delta).
\]
For the true h=G, the exact oracle path contains <=4GL deterministic queries. Until the first error, the empirical procedure follows this fixed path; union bound over the oracle queries is valid without fresh samples and yields truth in the list with probability >=1-δ/4. The estimator uses no G oracle: runs every h.

The chosen epsilon interval ensures v<2: \(\lambda^2>\varepsilon(1-\varepsilon)\iff25\varepsilon^2-33\varepsilon+9>0\), and also b<2, since ε0<3/7 and b<2 iff ε<3/7. Hence with \(\alpha=\log_2 v<1,\gamma=\log_2 b<1\), \(G^2v^{d_G}+G b^{d_G}=O_\varepsilon(G^{2+\alpha}+G^{1+\gamma})\). Since L<=G and \(\log G=O_\varepsilon(G^{1-\alpha})\), the generation sufficient bound is \(O_\varepsilon(G^3\log(1/\delta))\). Section 1 shows it is at most Cε N*. This absorbs the apparent log G factor without allowing a hidden L-dependent constant. The true candidate is generated independently of later real data. All list work is polynomial in explicit input size, with exact rational arithmetic and capped h.

## 3. Finite-list selection lemma with unknown ceiling

**Lemma.** Given a list of M<=n computable, samplable iid laws, labelled by increasing lengths, independent of m real observations (m=floor(n/2)), suppose some prefix containing the truth is uniformly reconstructible by an unrestricted rule at sample size s=N* and error δ. Suppose m>=K s (absolute K sufficiently large), m>=64 t, where δ=2^(-t), t>=3. Then a randomized polynomial-time selector, not told that prefix or s, identifies the true law with failure <=3δ/4, including its simulation randomness. It is enough that likelihoods on m observations are polynomial-bit-time evaluable and individual read simulations are polynomial time. We prove with two confidence regimes.

### Moderate confidence: δ>=1/n

Compute a certified approximate minimax decision for every prefix, using nature's multiplicative weights and the learner's exact MAP best response. For a prefix of size k, set α=η=δ/64 and T=max(1,ceil(log(k)/α²)) (replace log by rational upper bound). Initialize positive rational weights w_i=1. Each round t, choose the deterministic MAP rule \(d_t(x)=\arg\max_i w_iP_i^m(x)\), a best response to the normalized weights. Estimate each risk \(r_{t,i}=P_i^m(d_t(X)\ne i)\) by independent synthetic datasets of m observations, obtaining \(\hat r_{t,i}\in[0,1]\). Use O(α^-2 log(M²T_max/δ)) simulated datasets per round per truth, so all estimates in all prefixes/rounds are within α with probability >=1-δ/8 (Hoeffding conditional on the history, union bound). Update \(w_i\leftarrow w_i(1+\eta\hat r_{t,i})\). Record each round's prior.

Let \(V\) be minimax risk for this prefix at m samples. Each MAP weighted risk is <=V (for every weight vector, a minimax rule has weighted risk <=V; existence by finiteness). The elementary multiplicative weights bound follows by upper-bounding log total weight growth by η times average weighted empirical risk, lower-bounding log individual growth by η times cumulative empirical risk minus Tη²/2. It gives
\[
 \max_i T^{-1}\sum_t\hat r_{t,i}
 \le V+\alpha+\eta/2+\log(k)/(\eta T)
 \le V+2.5\alpha.
\]
This is on the simultaneous risk-estimate event. The uniform mixture of these MAP rules has true max risk at most the displayed empirical maximum plus α.

Certify a prefix if its empirical maximum <=δ/2. Select the longest certified prefix; choose one of its recorded MAP rules uniformly and apply it to the untouched real m-read block. A prefix uniformly reconstructible at s,δ has V<=δ/8 at m>=7s: use majority over seven independent s-read blocks (error <=64δ^4<=δ/8). Thus the prefix containing truth from the lemma is certified. Even if the selected prefix is longer and contains lengths beyond the benchmark, its certificate gives error <=δ/2+α. Training failure <=δ/8. Together with bounded random draw error <=δ/16, total <=3δ/4. All simulation counts, T, and bit sizes polynomial in n,L because δ^-1<=n. We do not need to enumerate observation space or solve an exponentially large game.

### High confidence: δ<1/n

Simulation to additive δ would not be polynomial. Instead estimate pairwise Hellinger distances. Let \(\tau=4t/m\), return fallback if τ>1/16 (guard never fires in theorem by taking m>=64t). For each pair, sample from (P_i+P_j)/2 and average
\[
 1-\frac{2\sqrt{P_i(y)P_j(y)}}{P_i(y)+P_j(y)}\in[0,1].
\]
Expectation is \(H^2(P_i,P_j)=1-\rho(P_i,P_j)\). Approximate square roots by rational bisection to error <=τ/8 (use ratio \(4P_iP_j/(P_i+P_j)^2\) in [0,1]), and use O(τ^-2 log(M²/δ)) samples so all estimated H² within τ/2 with failure <=δ/8. Since τ>=1/m, this is polynomial in n and t; enforce t<=n (satisfied in theorem, otherwise fallback).

If a prefix admits risk δ at s, every pair in it admits binary test with both errors <=δ. Thus TV(P_i^s,P_j^s)>=1-2δ and TV<=sqrt(1-ρ^{2s}), so \(\rho^{2s}\le4\delta\). With t>=3, \(H^2\ge1-\exp(-(t-2)\ln 2/(2s))\). For m>=1024s and τ<=1/16 this is >=4τ: use \(1-e^{-x}\ge\min(x/2,1/2)\), \(t-2\ge t/3\). Certify a prefix if every pair's estimated H²>=2τ (singleton vacuous). The prefix containing truth is certified on the simultaneous estimation event. Select longest certified prefix; actual distances within it are >=1.5τ. Ordinary ML over this finite list has max error <=M exp(-1.5mτ) by pairwise square-root LR and union bound. Since M<=n<2^t, this is <=δ/8. Thus high-confidence case is also polynomial time and avoids simulating exponentially rare errors.

### Exact arithmetic and bounded randomness

For the genome laws in question, evaluation of one observed word is a sum over <=h explicit start windows of rational channel products; likelihood on m reads has polynomial bit length O(m(L+log n)) for fixed rational ε. MAP scores multiply by rational weights whose bit lengths grow polynomially in T and simulation counts. Comparisons may expand exact products because the input is explicit and polynomial runtime, not unit-word linear runtime. Mixture law samples draw one known genome start and independent channel errors; rational draws can be implemented with binary rejection, truncated after O(log(U/δ)) attempts per draw where U is a deterministic polynomial upper bound on the total number of calls (including final rule selection). Couple to ideal sampling; failure probability <=δ/16, return fallback on truncation. No hidden exponential running time or infinite rejection tails. Confidence input t dyadic exponent; if t>n immediately return fallback, harmless in guaranteed regime by lower bound. Arbitrary δ can be replaced by a dyadic δ'∈[δ/2,δ]; seven independent runs and majority have error <=64δ^4<=δ/8<=δ/2, so N*(δ')<=7N*(δ); absorb this constant into Cε.

## 4. Apply the lemma to unknown-length genome reconstruction

Conditional on the first-half list containing the truth, the prefix consisting of all retained lengths <=B is a subset of C(B,L). The unrestricted comparator for the full class has error <=δ at s=N*. It also works for this prefix by mapping any output outside the prefix to one of its members (does not destroy a correct decision). Thus all hypotheses of selection lemma hold when n>=Cε N*; choose Cε sufficient to pay generation and m>=1024s,64t and n>=B. The selection procedure is not told B, and the list may contain genomes much longer than B; its longest-certified-prefix mechanism is what avoids an illicit supplied ceiling. Generation failure <=δ/4, selection failure <=3δ/4. This proves theorem.

## 5. What remains

* Independent scrutiny of all quantifiers, exact prefix certification, variance threshold, runtime and randomization. The toy check `python3 docs/research/verify_506_prefix_selector.py` evaluates the prefix logic on a finite Bernoulli experiment using exact-risk enumeration (floating-point numerical sanity only): both branches select the easy length prefix and exclude a later near-duplicate. This is not an end-to-end assembler or a kernel proof.
* The proof pays for an intentionally high polynomial runtime; a practical or input-linear competitor is still open. Exact minimax classifier is not assumed computationally available, only MAP on the generated list.
* The unknown optimum N* has not been characterized in closed form uniformly in L; theorem is constant-factor competitiveness with it, not a claimed explicit sharp noisy rate.
* ε>=ε0: generator bound not known dominated by N*. Need better generator or stronger lower bounds. B=L: different benchmark, since B reveals the true length; not covered.
* Literature audit needed: see also *ϵ-Minimax Solutions of Statistical Decision* (https://joseluismontielolea.com/epsilon_minimax.pdf) for multiplicative-weights approximate decision rules, and *Sample Complexity of the Boolean Multireference Alignment Problem*, arXiv:1701.07540, for the full-length cyclic-read boundary.  MW, least-favorable priors, Monte Carlo finite-hypothesis selection and sparse population recovery are established methods. The specific composition with unknown-length genome minimax lower bound and exact candidate membership test is the proposed contribution, not these general tools.


## Subsequent stronger generator

[Variance-guided peeling](variance-guided-peeling-506.md) analytically
extends the positive-noise range from below 38.5% to below
(81−3 sqrt(57))/112 ≈ 52.1%. It replaces only candidate generation;
the finite-list selection proof and its limitations are unchanged.
The [clean all-length sharp proof](clean-sharp-all-lengths-506.md) is
a separate direct estimator and does not rely on this selector.


## Independent review and full-length extension

The independent round-2 reviewer found no fatal flaw in the finite-list
selection argument. Their channel-invertibility, explicit confidence
amplification, and deterministic tie-breaking clarifications are now
incorporated. The separately reviewed variance-guided generator gives
a complete in-repository generation argument, avoiding reliance on
the older issue-only #505 description. These remain analytical proofs.
The [full-length noisy proof candidate](full-length-noisy-sharp-506.md)
now treats B=L and integrates it into one hybrid length-blind estimator.
