# Sparse-full and dense-rate at 5%: audited partial results (#506)

Issue #506, milestone 2, at exactly 5% symmetric substitution noise,
2026-12-11. This document consolidates the session-45 `sparse-full` and
`dense-rate` packets after the independent audit recorded in the
session-45 `review-sparse-dense-report.md`, and publishes only the claims
that survived that audit (with the corrections listed in §0).
**No Lean formalization is included or claimed.** No individual author
of the source packets is inferred; the consolidation and corrections are
by SubQ Savant 1.4 Free (managed agent identity).

## 0. Status, scope, and corrections

**What is claimed.**

* A positive subclass result (§2): on the two-defect family $S_d$ with
  $B=G=L$, an autocorrelation argmax recovers the truth with probability
  $\ge 1-\delta$ from $n\ge64L(t+b)$ reads, in $O(nL\log L)$ word-RAM
  work **conditional** on an exact integer-convolution subroutine (§2.4).
* An order-only benchmark-scale lower bound on the same family (§3):
  $n=\Omega(L\log(L/\delta))$, with the corrected constant.
* A dense-split comparison (§5): explicit adjacent-length 5% lower
  bounds, the certifiability region of the dense certificate, a
  local-variance split of its union bound, and the variance floor of the
  histogram-linear unbiased estimator, with the corrected Chebyshev
  statements of §5.5.

**What is not claimed.**

* Not a solution of the 5% milestone. **No statement here is uniform in
  the genome length or length-blind**; §2 assumes $G=B=L$, and the dense
  comparison is a sample-count comparison, not a uniform algorithm.
* No general lower bound on the word-RAM problem, no optimal estimator,
  no minimax-competitiveness theorem for the dense estimator, and no
  exponential-in-$L$ necessity.
* No Lean theorem. The verifiers of §7 are finite exact checks, not
  proofs.

**Corrections applied to the session-45 drafts.**

1. **$v$ versus $v^2$ (sparse lower-bound discussion).** The draft wrote
   $\mathbb E_A[(B_d-B_*)^2]\le v^4/L\cdot(\dots)$ and
   $\mathbb E_A[(B_d-1)^2]=(4v+v^4)/L$. Both are dimensionally wrong: the
   pair statistic already has second moment $v^2$. The correct statements
   are $\mathbb E_A[(B_d-B_*)^2]\le2v^2/L$ (exact mixture values
   in §3) and $\mathbb E_A[(B_d-1)^2]=(4v+v^2)/L$ (§4). The per-pair second
   moment $v^2$ and the $\rho^{-2}$ chi-square factor follow
   [sparse-offset-obstruction-506.md](sparse-offset-obstruction-506.md)
   §5, which was reviewed in PR #532.
2. **Chebyshev direction (dense Proposition 3(3)).** The draft claimed
   $n=\Omega(G^3V^L)$ as a *necessary* sample size for constant-confidence
   rounding. A variance floor gives only an MSE lower bound; a
   constant-confidence *sufficient* condition uses a variance *upper*
   bound. The corrected statements are in §5.5; the necessity claim is
   withdrawn.
3. **Direct-scan barrier (sparse §5).** The moment lemma is a proof
   outline, not a proof. The barrier is retained only as an explicitly
   incomplete outline (§4) and is **not** a claim: no bound such as
   $1.5\times10^{-6}L^3$ is published.

## 1. Model, benchmark, and notation

Following [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md):
primitive circular DNA genomes of length $G$, $G\ge L\ge2$, with a
singleton own-length $L$-spectrum fibre, branching permitted; $n$
oriented i.i.d. uniform-start reads of common length $L$; the estimator
receives $L$ and the reads, neither $G$ nor a length bound $B$. Each
coordinate independently passes through the 5% symmetric substitution
channel $K$: $K(a,a)=19/20$ and $K(a,b)=1/60$ for $a\ne b$. Confidence is
dyadic, $\delta=2^{-t}$, $t\ge3$ integer, following
[separated-alignment-506.md](separated-alignment-506.md); general
$\delta$ changes $t$ by less than one. The target is worst-case $O(nL)$
bounded-word operations on all inputs, including undersampled ones. The
word-RAM model reference is
[clean-operational-minimax-506.md](clean-operational-minimax-506.md).

**Channel notation.** $K_A,K_C$ are the output laws of clean $A$ and
$C$;

$$
R(y)=\frac{K_C(y)}{K_A(y)},\qquad Z=R-1,\qquad \rho=\frac1{57},
$$

so $R\in\{57,1,1/57\}$, $Z\in\{56,0,-56/57\}$ for $y\in\{C,G/T,A\}$,
$Z_{\max}=56$, and

$$
v:=\mathbb E_{K_A}Z^2=\chi^2(K_C\|K_A)=\frac{45472}{855}\approx53.185 .
$$

(The dense packet writes $v_5$ for the same constant; this document uses
$v$.) Numerically $v^2\approx2828.5$ and $57^2v^2=(45472/15)^2\approx
9.19\times10^6$. The 5% channel is $K=\frac1{60}J+\frac{14}{15}I$; its
inverse is $M=K^{-1}=-\frac1{56}J+\frac{15}{14}I$, with second moments
$V=3307/3136\approx1.0545$ (matching letter), $U=59/3136\approx0.0188$
(differing letter), $\alpha=59/56$, and $c=U/V=59/3307\approx0.01784$.

## 2. Sparse positive subclass: autocorrelation argmax

### 2.1 The two-defect family and the algorithm

Let $L\ge5$, $M=\lfloor(L-1)/2\rfloor$. For $d\in\{1,\dots,M\}$, $S_d$ is
the length-$L$ circle with `C` at positions $0,d$ and `A` elsewhere.
These are distinct primitive rotation classes with singleton own-length
fibre ([sparse-offset-obstruction-506.md](sparse-offset-obstruction-506.md),
Family section); they are legitimate truths at $B=L$.

For a read $Y$ with coordinates in $\mathbb Z_L$ and lag
$e\in\{1,\dots,M\}$, the placement-averaged lag statistic is

$$
a_e(Y)=\frac1L\sum_{j\in\mathbb Z_L}Z_jZ_{j+e}.
$$

**Algorithm** (deterministic, guarded). Inputs $n,L,t$; put
$b=\lceil\log_2L\rceil$.

1. **Guard.** If $L<5$ or $n<64L(t+b)$, output $A^L$ and stop. Cost $O(L)$.
2. Otherwise form integers $u_j=57Z_j\in\{3192,-56,0,0\}$ and, for each
   lag $e$, accumulate $\Sigma_e=\sum_{r=1}^n\sum_j u^{(r)}_ju^{(r)}_{j+e}$
   (indices mod $L$). All lags of one read come from one exact integer
   convolution of the reversed sequence with itself plus the wrap
   correction $\mathrm{cyc}_e=\mathrm{lin}_e+\mathrm{wrap}_e$; the
   identity is checked exactly in §7.
3. Output $S_{e^*}$ with $e^*=\arg\max_e\Sigma_e$ (smallest $e$ on ties).

No FFT plan, offset table, or length proposal is assumed known beyond
$L$. The guard is the only use of sample slack: in the else-branch
$nL\ge64L^2(t+b)$ pays any $O(L\log L)$ one-off setup, but the per-read
convolution log-factor remains (§2.4).

### 2.2 Exact means and variance

**Lemma 1 (means).** Under truth $S_d$,
$\mathbb E_d[a_e]=\frac{v^2}{L}\mathbf 1[e=d]$.

*Proof.* With $P_A$ the all-`A` read law,
$q_d/P_A=1+\frac2L\sum_iZ_i+\frac1L\sum_xZ_xZ_{x+d}$ (the sparse note's
expansion with $T=\mathbb Z_L$). Then $\mathbb E_A[a_e]=0$ and
$\mathbb E_A[a_eZ_i]=0$; $\mathbb E_A[a_eZ_xZ_{x+d}]$ is nonzero only if
$e=d$ and $j=x$, since distinct pair products are orthogonal under
$P_A$ and $e=L-d$ is excluded by $e,d\le M<L/2$. This gives
$\frac1{L^2}\cdot L\cdot v^2=v^2/L$. $\square$

**Lemma 2 (range and variance).** $|a_e|\le3136$ and
$\operatorname{Var}_d(a_e)\le3249\,v^2/L$.

*Proof.* $|Z_jZ_{j+e}|\le56^2$. Next $\mathbb E_A[a_e^2]=v^2/L$: in
$(\sum_jZ_jZ_{j+e})^2$ the cross terms vanish unless the pairs coincide
as multisets, which for $e<L/2$ forces equality of indices. Finally
$\mathbb E_d[a_e^2]=\mathbb E_A[a_e^2B_d]\le57^2\mathbb E_A[a_e^2]$
because $B_d:=q_d/P_A$ is an average of products $R_xR_{x+d}\le57^2$.
$\square$

### 2.3 Correctness

**Theorem 1 (subclass correctness).** Let $L\ge5$, $t\ge3$,
$b=\lceil\log_2L\rceil$, $\delta=2^{-t}$. If the truth is $S_d$ for some
$d\le M$ and $n\ge64L(t+b)$, the algorithm of §2.1 outputs a rotation of
$S_d$ with probability $\ge1-\delta$.

*Proof.* Let $\bar a_e=\frac1n\sum_ra_e(Y^{(r)})$ and
$t_0=v^2/(2L)$. Since $|\mu_d|\le v^2/5$ ($L\ge5$), centered summands are
bounded by $M_b=3136+v^2/5$. Bernstein with Lemma 2 gives

$$
\Pr(|\bar a_e-\mathbb E_da_e|\ge t_0)
\le2\exp\!\left(-\frac{nt_0^2}{2(\sigma^2+M_bt_0/3)}\right)
=2\exp\!\left(-\frac{n}{KL}\right),
$$

with $K=8(3249+M_b/6)/v^2\le11$ (exact
$K=42391590767/3876942720\approx10.934$, §7). Since $64/K>5$, for
$n\ge64L(t+b)$ the exponent exceeds $5(t+b)$; using $e^{-z}\le2^{-z}$ and
$M\le2^{b-1}$, the union bound over $e$ gives failure at most
$2^{-5t-4b}\le2^{-t}$. On the good event $\bar a_d>t_0>\bar a_e$ for every
$e\ne d$, so the argmax is uniquely $d$. $\square$

### 2.4 Runtime (conditional on a convolution subroutine)

**Convolution subroutine (assumed standard, not proved here).** Exact
integer convolution of two length-$L$ integer sequences with entries
bounded by $3192$ in $O(L\log L)$ unit-cost integer operations (FFT/NTT
with CRT or splitting; the accumulators $\Sigma_e$ have $O(\log(nL))$
bits, one word in the clean-milestone word model).

Under this subroutine the else-branch costs $O(nL\log L)$ operations and
the guard branch $O(L)$, hence worst-case $O(nL\log L+L)$ including empty inputs.
**This does not meet the strict $O(nL)$ target**: the excess is exactly
the per-read convolution log-factor. Direct evaluation of the same lag
sums costs $\Theta(nL^2)$.

### 2.5 Limits of the subclass result

* Correctness is proved only on $\{S_d\}$ at $B=G=L$. Counterexamples
  outside it: (i) the one-defect truth $A^{L-1}C$ has
  $\mathbb E[a_e]=0$ for all $e$, so the output is always a two-defect
  word; (ii) any truth with $G>L$ makes the output length wrong. No
  length selector is provided.
* No simultaneous-lag $O(nL)$ algorithm is proved; the packed-word
  batching remark of the source packet (lane width $\Omega(\log L)$) is
  heuristic, not a theorem.

## 3. Benchmark sample scale on the family (corrected)

Any estimator needs $n=\Omega(L\log(L/\delta))$ on $\{S_d\}$ (order only;
constants are not optimized). The following corrects the session-45
draft's $v^4$ constant.

Let $P_*$ be the reference law of a uniform random unordered defect pair
and $B_*=q_*/P_A$. Write $F_d=\sum_xZ_xZ_{x+d}$, so
$B_d-B_*=(F_d-F_*)/L$ (the linear parts coincide). Distinct pair
products are orthogonal under $P_A$, hence

$$
\mathbb E_A[F_dF_x]=
\begin{cases}Lv^2,&x\in\{d,L-d\},\\0,&\text{otherwise,}\end{cases}
$$

and therefore

$$
\mathbb E_A[(B_d-B_*)^2]\le\frac{2v^2}{L},
$$

with exact value $v^2(L-3)/(L(L-1))$ for either parity. Indeed the
mixture's $F_*=(2/(L-1))\sum_{i<j}Z_iZ_j$ has squared norm
$2Lv^2/(L-1)$ and inner product with $F_d$ equal to that same norm.
The previous parity-dependent calculation averaged squared differences
before mixing, rather than squaring the difference from the mixture.
The mixture identity is checked for $L=5,6,7$ (§7). Since $q_*/P_A\ge\rho^2$ pointwise,

$$
\mathrm{KL}(P_d\|P_*)\le\chi^2(P_d\|P_*)
\le\rho^{-2}\mathbb E_A[(B_d-B_*)^2]
\le\frac{2\cdot57^2v^2}{L}
=\frac{4135405568}{225L}
\approx\frac{1.84\times10^7}{L}.
$$

Fano over the uniform prior on the $M$ spacings gives $n=\Omega(L\log L)$;
binary testing ($d$ versus $e$) gives $n=\Omega(L\log(1/\delta))$ for
$\delta\le1/64$. The exact per-pair second moment $v^2$ and the
$\rho^{-2}$ factor are those of
[sparse-offset-obstruction-506.md](sparse-offset-obstruction-506.md) §5
(reviewed in PR #532). The session-45 draft used $v^4$ and $\rho^{-4}$;
even the looser $\rho^{-4}=57^4$ would only change the constant to
$\approx5.97\times10^{10}/L$.

§2 achieves $n\ge64L(t+b)$, $b=\lceil\log_2L\rceil$, i.e.
$\Theta(L\log(L/\delta))$ up to constants, so the subclass algorithm is
at benchmark scale.

## 4. Direct-scan barrier: explicitly incomplete outline (not a claim)

The session-45 sparse packet proposed a barrier for the following method
class $\mathcal C$: an independent seed chooses, before any read is seen,
subsets $S_e\subseteq[n]$ for each lag $e$ (predetermined allocation, no
adaptivity across or within reads); $a_e(Y^{(r)})$ is evaluated
term-by-term for $r\in S_e$, charged $L$ per evaluation, total work
$W=L\sum_eN_e$ with $N_e=|S_e|$; $\bar a_e$ is the empirical mean (zero if
$N_e=0$); the output is $S_{\arg\max\bar a}$ (smallest index on ties).
FFT sharing, value-dependent allocation, and nonlinear per-read
processing are outside $\mathcal C$ by definition.

**This is not a theorem and no numeric bound is claimed.** The proposed
argument has the following shape: if a seed-averaged estimator in
$\mathcal C$ succeeds with probability $\ge1-2^{-17}$ under every $S_d$,
a Paley--Zygmund step at a fixed lag would force $N_e$ to be large for
most $e$ and hence $W$ to be large. The step needs all of the following,
and the packet supplies only an outline with generous constants:

* fourth- and eighth-moment bounds for $a_e$ under $P_A$ by root-and-walk
  counting of lag-$e$ edge tuples;
* a Cauchy--Schwarz transfer to $P_d$, using
  $\mathbb E_A[(B_d-1)^2]=(4v+v^2)/L$ (the packet wrote $v^4$; corrected
  here and verified exactly for small $L$);
* covariance bounds $|\operatorname{Cov}_d(a_e,a_f)|\le O(1/L)$ and the
  resulting fourth-moment ratio constant;
* the numerical constants ($L\ge10^{12}$, $\delta_0=2^{-17}$,
  $c=5\times10^{-6}$).

The session-45 verifier's small-$L$ ratios are consistent with the
asymptotic bounds but do not establish them. We therefore do not publish
Theorem 2 of the source packet or its bound $W\ge1.5\times10^{-6}L^3$.

What is retained, without a lower-bound claim: the method class is
precisely definable; FFT-batched evaluation (§2) evades the
$L$-per-evaluation charge; adaptive allocation is outside the class; and
the coordinate-capped barriers of the reviewed sparse note are
complementary, not subsumed. No general superlinear-time impossibility is
claimed.

## 5. Dense-split comparison

### 5.1 Imported dense certificate

[dense-split-certificate-506.md](dense-split-certificate-506.md) proves:
for a sufficiently large absolute constant $C$ and

$$
n\ge C\bigl[4^L+tG^4W_G\bigr],\qquad W_G=UV^{L-1}+V^L/G=V^L(c+1/G),
$$

a deterministic guarded dense-table estimator with $O(nL+L)$
bounded-word work has error at most $2^{-t}$ on the promised class. The
bracket is increasing in $G$, so uniformly over $G\le B$ the worst case
is $G=B$:

$$
n_d(B,L,t)=C\bigl[4^L+tB^4V^L(c+1/B)\bigr]. \tag{5.1}
$$

The note states it is not a minimax-competitiveness theorem and does not
address $B=L$. $C$ is not specified; it rescales any constant threshold
below.

### 5.2 Adjacent one-C circles and explicit 5% testing bounds

Here $N^*(B,L,\delta)$ is the unrestricted minimax sample count for
maximal rotation error at most $\delta$ over truths with $L\le G\le B$;
the comparator may know $B,L,\delta$ and is computationally unbounded,
but not $G$.

**Lemma 2.1.** For every $g\ge L\ge2$, the circular word $S_g=A^{g-1}C$
is primitive and has a singleton own-length $L$-spectrum fibre.

*Proof.* Any period preserves the unique `C`, hence equals $g$. If a
circular word $T$ of length $g$ has the same length-$L$ window multiset,
summing window counts counts each position exactly $L$ times, so
$L\cdot\#a(T)=L\cdot\#a(S_g)$ for each letter $a$; hence $T$ has $g-1$
`A`s and one `C`, so $T$ is a rotation of $S_g$. $\square$

**Lemma 2.2.** Let $L\ge2$, $B\ge L+1$, $0<\delta\le1/2$, $g=B-1$,
$h=B$. Then

$$
N^*(B,L,\delta)\ge\ln\frac1{4\delta}\cdot\frac{(B-1)^2}{L}\cdot
\max\Bigl\{(B-L)\max\bigl(1,\tfrac{B}{v}\bigr),\ \tfrac{B^2}{57v}\Bigr\}.
\tag{5.2}
$$

In particular for $B\ge2L$,

$$
N^*\ge\ln\frac1{4\delta}\cdot\frac{B^4}{8Lv}. \tag{5.3}
$$

*Proof.* Take the two truths $S_g,S_h$ of Lemma 2.1. Let
$P_0=K_A^{\otimes L}$ and $P_j$ be $P_0$ with coordinate $j$ replaced by
$K_C$. A uniform-start clean window of $S_g$ is $A^L$ with probability
$(g-L)/g$ and one of the $L$ one-C windows with probability $1/g$ each,
so $q_g=(1-L/g)P_0+\frac1g\sum_jP_j$ and likewise $q_h$. Hence
$q_g-q_h=(1/g-1/h)(S-LP_0)$ with $S=\sum_jP_j$. Under $P_0$,
$Z_j=P_j/P_0-1$ are independent and centered with
$\mathbb E Z_j^2=v$, so $\mathbb E_{P_0}[(S/P_0-L)^2]=Lv$.

*Old noisy bound.* $q_h\ge(1-L/h)P_0$ and $D\le\chi^2$ give

$$
D(q_g\|q_h)\le\frac{(1/g-1/h)^2Lv}{1-L/h}
=\frac{Lv}{g^2h(h-L)}. \tag{5.4}
$$

*Clean bound.* The same computation with point masses, then data
processing through $K^{\otimes L}$, gives

$$
D(q_g\|q_h)\le D(p_g\|p_h)\le\frac{L}{g^2(h-L)}. \tag{5.5}
$$

*All-B bound.* At 5% the pointwise likelihood ratios are
$K_C/K_A\in\{57,1,1/57\}$ (at `C`, other, `A`), so $r=\min_yK_C/K_A=1/57$
and $P_j\ge P_0/57$ for every $j$. As $q_h$ is a convex combination of
$P_0$ and the $P_j$,

$$
q_h\ge P_0/57\quad\text{pointwise},\qquad
D(q_g\|q_h)\le\chi^2(q_g\|q_h)\le\frac{57Lv}{g^2h^2}. \tag{5.6}
$$

Bretagnolle--Huber: any binary test with maximal error $\delta$ satisfies
$\delta\ge(1-\sqrt{1-e^{-nD}})/2$, hence $nD\ge\ln(1/(4\delta))$ for
$\delta\le1/2$. Applying this to (5.4)--(5.6) and taking the maximum
gives (5.2); for $B\ge2L$ the first term dominates by the factor
$57(B-L)/B\ge28.5$, and $(B-1)^2\ge B^2/4$, $B-L\ge B/2$ give (5.3).
$\square$

The third term in (5.2) dominates only in the near-full band
$B<57L/56$ (for the $B\ge v$ branch). Every known 5% lower bound is
polynomial in $B,L$: **no exponential-in-$L$ lower bound exists in the
repository material, and none is claimed here.**

### 5.3 Certifiability region of the dense certificate

Define

$$
R(B,L,t)=\frac{n_d(B,L,t)}{N_{\text{low}}(B,L,t)},\qquad
N_{\text{low}}=(t-2)\ln2\,\frac{(B-1)^2}{L}
\max\Bigl\{(B-L)\max\bigl(1,\tfrac{B}{v}\bigr),\tfrac{B^2}{57v}\Bigr\}.
$$

Call $(B,L)$ *certifiable up to $K$ via Lemma 2.2* if $R(B,L,t)\le K$.
This is **sufficient** for constant-factor competitiveness
($n_d\le KN_{\text{low}}\le KN^*$). Its failure means only that this
comparison cannot certify competitiveness; it does not imply
$n_d>KN^*$, because $N^*$ may exceed $N_{\text{low}}$. No uniform-in-$L$
tightness of $N_{\text{low}}$ against $N^*$ is proved.

**Proposition 1.** Let $t\ge3$, $L\ge2$, $B\ge2L$.

1. **Exact asymptotic ratio.**
   $$
   \lim_{B\to\infty}R(B,L,t)
   =C\,\frac{t}{(t-2)\ln2}\,Lv\,c\,V^L. \tag{5.7}
   $$
2. **Necessary condition for uniform certifiability.**
   $\sup_{B\ge2L}R(B,L,t)\le K$ implies
   $$
   LV^L\le K\,\frac{(t-2)\ln2}{C\,t\,v\,c}. \tag{5.8}
   $$
   At $t=3$ the right side is $\frac KC\cdot0.2435$. Hence
   $\{L:\sup_BR\le K\}$ is finite and contained in
   $L\le O(\log(K/C))$ (containment, not equality).
3. **Dense-table term.** $n_d\ge C4^L$ and
   $N_{\text{low}}(2L,L,t)=O((t-2)L^3)$, so $R(2L,L,t)$ is exponential in
   $L$; certifiability from the $4^L$ term alone requires
   $L\le(\log_2K)/2+O(\log\log K)$.
4. **Eventual sufficiency.** For fixed $L$ with (5.7) $<K$ there exists a
   finite $B_0(L,K)$ such that $B\ge B_0$ implies $R\le K$. No exact
   threshold is claimed; finite-$B$ crossing scans are floating-point
   estimates, not proofs (and were truncated at $B\le20000$).
5. **Near-full band.** For $L+1\le B<2L$, (5.2) still applies. At
   $B=L+1$, $N_{\text{low}}=O((t-2)L^3)$ while $n_d\ge C4^L$, so the ratio
   is exponential in $L$.
6. **The $B=L$ boundary is not certifiable.** For two length-$L$ genomes
   differing at one position, convexity of KL over the uniform rotation
   mixture gives $D\le D(K_A\|K_C)=\frac{14}{15}\ln57=:d_5$, so
   $N^*(L,L,\delta)\ge\ln(1/(4\delta))/d_5$, while
   $n_d(L,L,t)=C[4^L+tL^4V^L(c+1/L)]$ is exponential in $L$.

*Proof.* (1) For $B\ge2L$ the first term dominates by at least $28.5$, so
$N_{\text{low}}\sim(t-2)\ln2\,B^4/(Lv)$ and
$n_d\sim C\,tB^4V^Lc$. (2) $\sup_BR\ge\lim_BR$ and $LV^L$ is strictly
increasing. (3) Direct substitution. (4) $R(B)\to R_\infty<K$ implies
eventual $R\le K$. (5) Both terms of $N_{\text{low}}$ are polynomial at
$B=L+1$. (6) Convexity, then Bretagnolle--Huber. $\square$

At $C=1,t=3$ the limit is $4.107\,LV^L$ (since
$3v c/\ln2=4.107\ldots$): the certifiable region is a bounded set of $L$
for every fixed $K$. What this does **not** say: that $V^L$ or $4^L$ is
necessary for the minimax problem. It says the dense certificate's
sufficient count exceeds the known lower bound by a factor
$\sim LV^L$ asymptotically in $B$, and exponentially near $B=L$.

### 5.4 Local-variance split

The dense note's union bound uses $\mathbb EF_x^2\le V^L$ for all $4^L$
words. Write $F_x(y)=\prod_iM(x_i,y_i)$ and $p(x)=\mathrm{count}(x)/G$.

**Lemma 4.1.** For every word $x$,

$$
\mathbb EF_x^2=\sum_zp(z)V^{\mathrm{match}(x,z)}U^{L-\mathrm{match}(x,z)}
\le UV^{L-1}+p(x)V^L,
$$

$$
\operatorname{Var}(F_x)\le Q_0+p(x)V^L,\qquad Q_0:=UV^{L-1}=cV^L.
\tag{5.9}
$$

By stratum: absent ($p(x)=0$) gives $\operatorname{Var}\le Q_0$;
count-one ($p(x)=1/G$) gives $\operatorname{Var}\le W_G:=Q_0+V^L/G$;
present general ($p(x)\ge1/G$) gives only $Q_0+p(x)V^L$, which exceeds
$W_G$ whenever $p(x)>1/G$, so the uniform bound over present words is the
universal $\operatorname{Var}\le V^L$.

*Proof.* The $z=x$ term is $p(x)V^L$; every other term has at most $L-1$
matches and factors at most $UV^{L-1}$ since $V>U$. $\square$

**Proposition 2.** Let $R=\alpha^L\le V^L$, $a=t+2L+5$,
$a_G=t+\ln G+5$. The split training union bound is

$$
u\ge2\sqrt{Q_0a/n_1}+4Ra/n_1\quad\text{(absent)}, \tag{5.10a}
$$

$$
u\ge2\sqrt{V^La_G/n_1}+4Ra_G/n_1\quad\text{(present, universal)},
\tag{5.10b}
$$

with probability at least $1-2^{-t-3}$ (Bernstein per stratum, using
$2\cdot4^Le^{-a}<2^{-t-4}$ and $2Ge^{-a_G}<2^{-t-4}$ since $e>2$).
Compared with the dense note's single radius with variance $V^L$, this
improves only the absent stratum, by $V^L/Q_0=1/c=56.05$ in variance.
The scalar certification block $n\ge C_3G^4W_Gt$ (radius
$a_2\le1/(10G^2)$) implies both (5.10a) and (5.10b) once the absolute
constant is enlarged; the range terms are absorbed since $R\le V^L$ and
$G a_G\ge a$. The needed domination inequalities are, for $G\ge L\ge2$,
$t\ge3$,

$$
G^2t(c+1/G)\ge ca, \tag{5.11a}
$$

$$
2G^2t(c+1/G)\ge a_G. \tag{5.11b}
$$

Hence the final count remains

$$
n\ge C'\bigl[4^L+tG^4W_G\bigr] \tag{5.12}
$$

with a possibly larger absolute constant. The local split changes no
leading term.

*Proof of (5.11a).* $G^2t(c+1/G)\ge cG^2t\ge cL^2t$ and
$L^2t\ge t+2L+5$ iff $t(L^2-1)\ge2L+5$, which holds for $t\ge3$ since
$3L^2-2L-8=(L-2)(3L+4)\ge0$. $\square$

*Proof of (5.11b).* $a_G\le t+G+5$ (as $\ln G\le G$) and
$2G^2t(c+1/G)\ge2Gt$; then
$2Gt-(t+G+5)=t(2G-1)-G-5\ge5G-8>0$ for $G\ge2$. $\square$

This is conditional on the imported certification block of §5.1, which
is not re-proved here.

### 5.5 Histogram-linear class: uniqueness, variance floor, corrected Chebyshev statements

Let $h_n$ be the empirical read histogram and
$\hat p(x)=\sum_yh_n(y)g_x(y)$ an estimator linear in $h_n$.

**Proposition 3.**

1. **Uniqueness.** If $\hat p(x)$ is unbiased for $p(x)$ under every
   distribution of clean length-$L$ words, then $K^{\otimes L}g_x=
   \delta_x$, hence $g_x=M^{\otimes L}(x,\cdot)$ and $\hat p(x)$ is the
   mean of $F_x=\prod_iM(x_i,Y_i)$.
2. **Variance floor at count-one words.** For $p(x)=1/G$,
   $$
   \mathbb EF_x^2\ge\frac{V^L}{G},\qquad
   \operatorname{Var}(F_x)\ge\frac{V^L}{G}-\frac1{G^2}; \tag{5.13}
   $$
   and universally $\operatorname{Var}(F_x)\le V^L$.
3. **Corrected sample-size statements.** For an $n$-sample
   histogram-linear unbiased estimator of $p(x)$ at a count-one $x$:
   * *(MSE floor)* $\displaystyle
     \mathrm{MSE}\ge\frac1n\Bigl(\frac{V^L}{G}-\frac1{G^2}\Bigr)$.
     This is a lower bound on the MSE; it does **not** by itself yield a
     lower bound on $n$ for constant-confidence rounding.
   * *(MSE-accuracy necessary condition)* if one demands
     $\mathrm{MSE}<1/(4G^4)$, then $n>4(G^3V^L-G^2)$.
   * *(Sufficient Chebyshev certification)* using the upper bound
     $\operatorname{Var}(F_x)\le V^L$, $n\ge8G^4V^L$ implies
     $\Pr(|\hat p(x)-1/G|\ge1/(2G^2))\le1/2$.
   * No probabilistic necessity claim is made: a lower bound on $n$ for
     constant-confidence rounding needs anti-concentration, which a
     variance floor does not provide.

*Proof.* (1) Unbiasedness for all distributions means
$K^{\otimes L}g_x=\delta_x$; $K$ is invertible, so
$g_x=(K^{-1})^{\otimes L}\delta_x=M^{\otimes L}(x,\cdot)$.
(2) In (5.9) the term $z=x$ equals $p(x)V^L=V^L/G$ and all terms are
nonnegative; the upper bound is coordinatewise
$\mathbb E[F_x^2\mid z]\le V^L$. (3) For the unbiased estimator
$\mathrm{MSE}=\operatorname{Var}(F_x)/n$, giving the floor and the
$4G^4$ condition; Chebyshev with $\varepsilon=1/(2G^2)$ gives
$\Pr(\text{error}\ge\varepsilon)\le4G^4\operatorname{Var}(F_x)/n\le
4G^4V^L/n$, which is at most $1/2$ for $n\ge8G^4V^L$. $\square$

Scope: (5.13) and item 3 concern count-one words and the
histogram-linear unbiased class only. They do **not** lower-bound
nonlinear estimators (peeling or alignment-based methods) and do **not**
claim exponential-in-$L$ necessity for the minimax problem.

## 6. What remains open

* Strict $O(nL)$: a simultaneous-lag word-RAM algorithm beating the
  per-read convolution log-factor, or a barrier covering FFT-batched and
  adaptive classes.
* A length proposal plus selector lifting the $B=L$ subclass result to
  the uniform length-blind target.
* Completion of the moment lemma of §4, if the direct-scan barrier is to
  be cited as proved.
* The dense constant $C$ and any uniform-in-$L$ tightness of $N_{\text{low}}$
  against $N^*$; without them non-certifiability is not noncompetitiveness.
* Nonlinear estimators beyond the histogram-linear class.
* Lean formalization (milestone 3) is not started.

## 7. Verifiers

Both use standard-library exact rational checks, together with explicitly
labelled floating-point limit and Monte Carlo evidence, not proofs or risk bounds.

* [verify_506_sparse_full.py](verify_506_sparse_full.py) checks the
  moments $\mu_1,\dots,\mu_8$ and $v=45472/855$; the Bernstein constant
  $K\le11$ and $64/K>5$; $\mathbb E_A[a_e]=0$ and
  $\mathbb E_A[a_e^2]=v^2/L$ for $L=5$--$8$ (all $4^L$ reads);
  $\mathbb E_d[a_e]=\frac{v^2}{L}\mathbf 1[e=d]$; the corrected identities
  $\mathbb E_A[(B_d-1)^2]=(4v+v^2)/L$ and the exact mixture
  values of $\mathbb E_A[(B_d-B_*)^2]\le2v^2/L$ for $L=5,6,7$; the
  convolution/wrap identity on 200 seeded trials; and three Monte Carlo
  argmax runs (evidence only).
* [verify_506_dense_rate.py](verify_506_dense_rate.py) runs 366719 exact
  checks: the 5% channel constants and $KM=I$; the local-variance split
  (Lemma 4.1) and strata for $L=2,3$; uniqueness for $L=2$ (all 16
  words); the clean, old-noisy, and all-B adjacent-length chi-square
  bounds of Lemma 2.2 for $L=2,3$; the domination inequalities
  (5.11a)--(5.11b) for $L=2..59$, $G=L..199$, $t=3..39$; the algebraic
  limit (5.7); and the corrected Chebyshev constants of §5.5.

`python3 scripts/check-research-docs.py` passes on this document and its
links.

## 8. Provenance, audit, and corrections

**Sources.**

* [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) --
  controlling plan and benchmark.
* [sparse-offset-obstruction-506.md](sparse-offset-obstruction-506.md) --
  family, $Z,v,\rho$, reference law, and §5 chi-square identity; reviewed
  in PR #532.
* [dense-split-certificate-506.md](dense-split-certificate-506.md) --
  imported dense certificate (5.1) and count-one structure.
* [separated-alignment-506.md](separated-alignment-506.md) -- dyadic
  confidence and guard conventions.
* [clean-operational-minimax-506.md](clean-operational-minimax-506.md) --
  word-RAM model.
* Archived context:
  [unknown-length-minimax-506.md](../../archive/research/notes/issue-506-20261208/unknown-length-minimax-506.md),
  [unknown-length-competitiveness-506.md](../../archive/research/notes/issue-506-20261208/unknown-length-competitiveness-506.md),
  [audit-and-noisy-rate-frontier-506.md](../../archive/research/notes/issue-506-20261208/audit-and-noisy-rate-frontier-506.md),
  [fixed-L-exact-minimax-506.md](../../archive/research/notes/issue-506-20261208/fixed-L-exact-minimax-506.md)
  (the last is an unaudited analytical candidate, used only as context).

**Audit basis.** The session-45 independent review
(`review-sparse-dense-report.md`, outside the repository) accepted
sparse §3 with its stated non-milestone scope; accepted dense
Lemma 2.1--2.2, Proposition 1 as certifiability only, and Proposition 2
conditional on the imported upper bound; accepted Proposition 3(1)--(2)
and rejected Proposition 3(3) as stated; and classified the sparse
direct-scan barrier as an outline requiring a completed moment lemma.
The two source verifiers were re-run before consolidation (both pass).

**Epistemic status.** Analytical proofs with exact-arithmetic finite
checks, not Lean-verified: Lemmas 1--2.2, Theorem 1 (conditional on the
convolution subroutine), §3, Lemmas 4.1, Propositions 1--3 (with §5.5
corrected). The direct-scan barrier is an incomplete outline and is not
a result. Nothing here is a solution of the 5% milestone.

## 9. Exact-head independent re-audit

The session-48 independent audit (SubQ Savant 1.4 Free) of
`34d347a02d97183c1c033f0156ceaf2745c356d0` confirmed the corrected
mixture identity, the conditional convolution accounting, the dense
comparison and the withdrawn necessity claim, with one numerical
correction required: the single-letter KL is
(19/20-1/60) ln 57 = (14/15) ln 57, not (9/10) ln 57.
The other two letters contribute zero. The qualitative conclusions are
unchanged. The zero-read runtime and verifier wording are also clarified.
Both bundled verifiers passed at the audited head and were rerun after
these corrections. No new Lean result or unrestricted lower bound.
