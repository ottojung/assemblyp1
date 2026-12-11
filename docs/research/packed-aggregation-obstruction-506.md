# Packed-word and sampled-pair aggregation at the full-read two-defect boundary (#506)

Status: **analytical research note** for issue #506, milestone 2, at exactly
5% symmetric substitution noise, 2026-12-11. Prepared by SubQ Savant 1.4
Free (managed agent identity, Subquadratic); no individual researcher is
inferred. **No Lean formalization is included or claimed, and this note is
not a solution of the 5% milestone.** It reports one exact reduction, three
aggregation schemes with their budgets, and the concrete obstruction of each
scheme. No general lower bound on the word-RAM problem is claimed.

Scope is the **full-read two-defect boundary**: circular genomes of length
$G=L$, the family $S_d$ with $C$ at positions $0$ and $d$ and $A$ elsewhere,
$1\le d\le M=\lfloor(L-1)/2\rfloor$, reads of length $L$, and the 5% channel.
These $S_d$ are distinct primitive rotation classes with singleton own-length
full-read fibre, as recorded in
[sparse-offset-obstruction-506.md](sparse-offset-obstruction-506.md)
(Family section). The target is worst-case $O(nL)$ bounded-word work at the
sharp sample scale $n=\Theta(L(t+b))$, $b=\lceil\log_2L\rceil$, $\delta=2^{-t}$,
$t\ge3$, on the word-RAM of
[clean-operational-minimax-506.md](clean-operational-minimax-506.md)
(word width $16(\lfloor\log_2(nL+L+2)\rfloor+8)$ bits, so $\Theta(\log L)$
bits at the sample scale).

Accepted results used on `main`:
[sparse-dense-audit-506.md](sparse-dense-audit-506.md) (the mean and variance
of the per-read lag statistic and its packed-word remark),
[short-sketch-information-506.md](short-sketch-information-506.md) (per-read
message lower bounds),
[block-histogram-barrier-506.md](block-histogram-barrier-506.md) (folding
barrier) and [dense-split-certificate-506.md](dense-split-certificate-506.md)
(the dense-table regime, which does not cover $B=L$).

## 0. Summary

1. **Exact reduction (§2).** The $d$-dependent part of the per-read lag score
   is exactly the cyclic autocorrelation of the sparse vector
   $w=57R-1\in\{3248,56,0\}$, supported on the observed non-$A$ letters. Its
   support has size $s=\Theta(L)$ with probability $1-e^{-\Omega(L)}$
   ($\mathbb E s=L/20+28/15$). The constant background cancels.
2. **Packed words (§3).** A carry-free Kronecker embedding needs lane width
   $b\ge\log_2(L\cdot3248^2+1)=\log_2L+O(1)$. The packed operand is therefore
   $\Theta(L\log L)$ bits, i.e. $\Theta(L)$ machine words, and its product costs
   $\Theta(L\log L)$ word operations with FFT multiplication (or
   $\Theta(L^2/\log^2L)$ with schoolbook). Packing all reads into one integer
   gives one product of a $\Theta(nL\log L)$-bit integer, whose FFT cost is
   again $\Theta(nL\log L)$ word operations. Packed arithmetic reproduces the
   FFT order and does not reach $O(nL)$.
3. **Sampled pairs (§4).** A value-dependent streaming estimator that samples
   $m$ non-$A$ positions per read and pairs each with the whole support costs
   $ms\le mL$ word operations and is exactly unbiased for the lag profile.
   Its per-read signal-to-noise ratio at lag $d$ is $\Theta(\sqrt m/L)$,
   whereas the exact lag vector has $\Theta(1/\sqrt L)$. With the $O(L)$
   budget $m=O(1)$, this scheme needs $\Theta(L^2(t+b))$ reads and is
   **not uniform in $L$**, although it is a genuine $O(nL)$ design at the
   sharp scale for a finite range of $L$.
4. **Summed reads (§5).** Summing all reads and taking one FFT costs
   $O(nL)$ total, but its signal-to-noise ratio is $\Theta(1/\sqrt L)$
   **independently of $n$**: the cross-read terms carry noise proportional to
   $n$, not $\sqrt n$. It cannot be uniform.
5. **Frontier (§6).** Every explored $O(L)$-per-read aggregation has
   per-read SNR $O(1/L)$ or $O(1/\sqrt L)$ independent of $n$. The missing
   object is an $O(L)$-word-RAM-computable per-read statistic with per-lag
   SNR $\Omega(1/\sqrt L)$, equivalently a linear-time computation of a
   sufficient version of the cyclic autocorrelation. This is a gap statement,
   not a lower bound.

## 1. Model and notation

The $5\%$ channel is $K(a,a)=19/20$ and $K(a,b)=1/60$ for $a\ne b$ on the DNA
alphabet. Reads are oriented, uniform-start, i.i.d., of common length $L$,
from a truth $S_d$ on the circle $\mathbb Z_L$. The estimator outputs a
circular word, compared up to rotation. Following
[sparse-offset-obstruction-506.md](sparse-offset-obstruction-506.md) §5 and
[sparse-dense-audit-506.md](sparse-dense-audit-506.md) §1, put

$$
R(y)=\frac{K_C(y)}{K_A(y)},\quad Z=R-1,\quad \rho=\frac1{57},\quad
v=\mathbb E_{K_A}Z^2=\frac{45472}{855}\approx53.185,
$$

so $R\in\{57,1,1/57\}$ at $y\in\{C,G/T,A\}$ and $Z\in\{56,0,-56/57\}$.
For a read $Y$ and $e\in\mathbb Z_L$ write

$$
F_e=\sum_{j\in\mathbb Z_L}Z(Y_j)Z(Y_{j+e}).
$$

The audited identity (sparse note §5, sparse-dense audit §2.2) is
$\mathbb E_d[F_e]=v^2\mathbf 1[e=d]$: the per-read lag vector has a mean spike
of height $v^2$ at the true spacing and mean zero elsewhere.

## 2. Exact reduction to a sparse autocorrelation

Define $w(y)=57R(y)-1=57Z(y)+56$. Then

$$
w(A)=0,\qquad w(G)=w(T)=56,\qquad w(C)=3248,
$$

and for a read $Y$

$$
W_e=\sum_{j\in\mathbb Z_L}w(Y_j)w(Y_{j+e}).
$$

**Proposition 2.1 (exact reduction).** For every read and every $e$,

$$
W_e=57^2F_e+112\sum_j w(Y_j)-3136\,L.
$$

Hence $W_e-W_f=57^2(F_e-F_f)$ for all $e,f$: the arg-max over lags is the
same for $W$ and $F$, and so is the arg-max of the per-read log-likelihood
score $B_d=1+\frac2L\sum_jZ_j+\frac1LF_d$.

*Proof.* Expand $(57Z_j+56)(57Z_{j+e}+56)$ and sum over $j$; the two linear
sums both equal $57\cdot56\cdot2\sum_jZ_j$, and $\sum_jZ_j=(\sum_jw(Y_j)-56L)/57$.
$\square$

Let $S=\{j:Y_j\ne A\}$ and $s=|S|$.

**Proposition 2.2 (support size).** At a clean letter $a$,
$\Pr(Y_j\ne A)=1-K(a,A)$, which is $1/20$ for $a=A$ and $59/60$ for
$a\in\{C,G,T\}$; the indicators are independent. Hence

$$
s=L/20+28/15+O_P(\sqrt L)=\Theta(L)\ \text{with probability }1-e^{-\Omega(L)}.
$$

*Proof.* Independence is that of the noisy letters. The mean is
$(L-2)/20+2\cdot59/60=L/20+28/15$, the variance is at most $L/4$, and
Hoeffding gives the concentration. $\square$

Thus $W$ is the cyclic autocorrelation of a vector with $s=\Theta(L)$
nonzero entries taking two values. Proposition 2.1 and 2.2 are the exact
starting point for every scheme below. (At $G=L$ the read is the whole
genome rotated, so this is also the complete per-read rotation-invariant
second-order information.)

## 3. Packed-word arithmetic

### 3.1 Kronecker embedding and the lane width

For a read $w=(w_0,\dots,w_{L-1})$ and an integer lane width $b\ge1$, pack

$$
P=\sum_{j=0}^{L-1}w_j\,2^{bj},\qquad
\tilde P=\sum_{j=0}^{L-1}w_j\,2^{b(L-1-j)}.
$$

The coefficient of $2^{b(L-1+k)}$ in $P\tilde P$ is the signed linear
autocorrelation $\sum_{j-j'=k}w_jw_{j'}$, and the cyclic value is
$W_e=\mathrm{lane}(L-1+e)+\mathrm{lane}(e-1)$ for $1\le e<L$
(the second term is the wrap $j-j'=e-L$).

**Proposition 3.1 (lane width).** The base-$2^b$ digits determine all
coefficients of $P\tilde P$ iff $2^b$ exceeds every coefficient. Since
$|w_j|\le3248$ and there are at most $L$ terms, every coefficient has
absolute value at most $L\cdot3248^2$, so

$$
b\ge b_{\min}:=\lceil\log_2(L\cdot3248^2+1)\rceil=\log_2L+23.34\ldots
$$

is sufficient. It is necessary for the worst-case digit map; in particular for
the all-$C$ read and $b=b_{\min}-1$ the zero-lag coefficient
$L\cdot3248^2\ge2^b$ (at lane $L-1$) carries into lane $L$, whose decoded value
then differs from its true coefficient.

*Proof.* Base-$2^b$ digits of a nonnegative integer are unique. The all-$C$
witness has zero-lag coefficient $\sum_jw_j^2=L\cdot3248^2$ at lane $L-1$; if
$2^b\le L\cdot3248^2$ that lane overflows and increments lane $L$. The
verifier checks the witness exactly. $\square$

### 3.2 Budget of the packed multiplication

With $b=b_{\min}$ the packed operand has

$$
bL=L\log_2L+\Theta(L)
$$

bits, i.e. $\Theta(L)$ words at word width $\Theta(\log L)$. Multiplication
of two $\Theta(L)$-word integers costs $\Theta(L\log L)$ word operations with
FFT-based multiplication, or $\Theta(L^2/\log^2L)$ with the schoolbook
algorithm. Both are at least the per-read FFT cost $\Theta(L\log L)$ of
[sparse-dense-audit-506.md](sparse-dense-audit-506.md) §2.4; the packed route
**matches** it and does not remove the logarithm. The reason is the lane
width: exact extraction forces $\Theta(\log L)$ bits per lag, so the operands
are never a constant number of words per lag.

Reducing the lane width below $b_{\min}$ does not help: by Proposition 3.1 the
digits are then corrupted by carries and cannot be decoded exactly.

### 3.3 Packing all reads at once

Place read $r$ at offset $2Lr$, and place the reversed read $r$ at offset
$2L(n-1-r)$:

$$
P=\sum_{r=0}^{n-1}\sum_{j=0}^{L-1}w^{(r)}_j\,2^{b(2Lr+j)},\qquad
\tilde P=\sum_{r=0}^{n-1}\sum_{j=0}^{L-1}w^{(r)}_j\,2^{b(2L(n-1-r)+L-1-j)}.
$$

The exponent of a term in $P\tilde P$ is
$2L(n-1)+2L(r-r')+L-1+(j-j')$. For $r=r'$ and $j-j'=e\in[0,L)$ this is the
lane $2L(n-1)+L-1+e$, with coefficient exactly the linear autocorrelation
$\sum_r\sum_j w^{(r)}_jw^{(r)}_{j-e}$. Every term with $r\ne r'$ is shifted by
at least $L+1$ lanes from that diagonal band. Hence the $L$ lanes centered at
$2L(n-1)+L-1$ are exactly the summed linear autocorrelations. Writing
$\mathrm{band}(k)$ for lane $2L(n-1)+k$, $0\le k\le2L-2$, the cyclic value is
recovered inside the band: $W_0=\mathrm{band}(L-1)$ and
$W_e=\mathrm{band}(L-1+e)+\mathrm{band}(e-1)$ for $1\le e<L$, since the wrap
pairs of lag $e$ are the linear pairs of signed lag $e-L$.

The operand has $b(4Ln+O(L))=\Theta(nL\log L)$ bits, i.e. $\Theta(nL)$ words.
One FFT multiplication costs

$$
\Theta\!\left(\frac{nL\log L}{\log L}\cdot\log(nL)\right)
=\Theta(nL\log L)
$$

word operations. This is the same order as running the per-read FFT. The
aggregation gains nothing because the operand's bit length grows linearly in
$n$ and the multiplication is superlinear in it.

**Scope of §3.** This obstructs the packed-Kronecker route only. It is not a
lower bound on convolution, and it does not exclude a hypothetical
linear-time convolution algorithm.

## 4. Sampled-pair streaming aggregation

### 4.1 The estimator

Process each read as follows, with a parameter $m\ge1$; the per-read cost is
$ms$, so $m=O(1)$ keeps it $O(L)$.

1. Scan the read once, O(L), forming $S=\{j:Y_j\ne A\}$ and $s=|S|$.
2. Draw $J_1,\dots,J_m$ independently and uniformly from $S$.
3. For each $i$ and each $K\in S$, add $w(Y_{J_i})w(Y_K)$ to bin
   $\operatorname{dist}(J_i,K)$, where $\operatorname{dist}\in\{0,\dots,\lfloor L/2\rfloor\}$
   is the circular distance.
4. Put $X_e=\frac1m\sum_{i=1}^m\sum_{K\in S}w(Y_{J_i})w(Y_K)
   \mathbf 1[\operatorname{dist}(J_i,K)=e]$ for $1\le e<L/2$.

Work is $O(L+ms)$, hence $O(L)$ when $m$ is bounded. This is a full-read
streaming statistic with value-dependent choices; it is outside the
predetermined-allocation class of the direct-scan outline in
[sparse-dense-audit-506.md](sparse-dense-audit-506.md) §4 and outside the
block-histogram model of
[block-histogram-barrier-506.md](block-histogram-barrier-506.md).

### 4.2 Exact first two moments

For $1\le e<L/2$ let

$$
D_e=\sum_{\{j,k\}:\,\operatorname{dist}(j,k)=e}w_jw_k
$$

be the unordered pair sum at distance $e$ (each unordered pair once). For even
$L$ and $e=L/2$ a position has one neighbour instead of two; the formulas
below then carry the factor $1$ in place of $2$.

**Proposition 4.1 (moments).** Conditionally on the read,

$$
\mathbb E[X_e\mid Y]=\frac{2D_e}{s},\qquad
\operatorname{Var}(X_e\mid Y)
=\frac1{ms}\sum_{J\in S}w_J^2\bigl(w_{J+e}+w_{J-e}\bigr)^2
-\Bigl(\frac{2D_e}{s}\Bigr)^2 .
$$

*Proof.* For fixed $J$, $\sum_{K\in S}w_Jw_K\mathbf 1[\operatorname{dist}(J,K)=e]
=w_J(w_{J+e}+w_{J-e})$. Average over $J$ uniform in $S$: the mean is
$\frac1s\sum_Jw_J(w_{J+e}+w_{J-e})=\frac2sD_e$, since every unordered pair at
distance $e$ is counted from both endpoints. The $m$ draws are independent. $\square$

### 4.3 Signal, noise, and the $\sqrt L$ gap

Under the truth, let $\mu_e=\mathbb E[X_e]$ be the unconditional mean
(read randomness included), and let $\sigma^2_e$ be the per-read variance.
By Proposition 4.1 and the pair counts of §2 (with clean letters only $A$
and $C$),

$$
\mathbb E[D_d]-\mathbb E[D_e]
=\mathbb E[w_C^2]-2\,\mathbb E[w_C]\mathbb E[w_A]+\mathbb E[w_A^2]
=\Theta(1),
$$

where the last equality is exact arithmetic at the fixed channel: the
numerical value is checked by the verifier and is approximately $9.85\times10^6$.
Since $s=\Theta(L)$ with probability $1-e^{-\Omega(L)}$ (Proposition 2.2),

$$
\mu_d-\mu_e=\Theta(1/L).
$$

For the variance, $\frac1s\sum_Jw_J^2(w_{J+e}+w_{J-e})^2=\Theta(1)$, so
$\sigma_e^2=\Theta(1/m)$ and $\sigma_e=\Theta(1/\sqrt m)$. Hence

$$
\frac{\mu_d-\mu_e}{\sigma_e}=\Theta\!\left(\frac{\sqrt m}{L}\right)
$$

per read, and identifying $d$ among $M=\Theta(L)$ lags with confidence
$1-2^{-t}$ needs

$$
n=\Theta\!\left(\frac{L^2(t+b)}{m}\right)
$$

reads (union bound and Bernstein; the constants are not optimized). With the
$O(L)$ budget $m=O(1)$, this is $\Theta(L^2(t+b))$, a factor $\Theta(L)$
above the sharp scale $\Theta(L(t+b))$ of
[sparse-dense-audit-506.md](sparse-dense-audit-506.md) §3 and
[full-length lower bound context](../../archive/research/notes/issue-506-20261208/full-length-noisy-sharp-506.md).

Equivalently, the sampled-pair scheme evaluates $m$ positions per read, and
one of the two true defect positions is evaluated with probability at most
$2m/s=\Theta(m/L)$; the resulting per-lag SNR is $\Theta(\sqrt m/L)$. The
exact lag vector spends $\Theta(L\log L)$ work sharing all $L^2$ pairs and
reaches $\Theta(1/\sqrt L)$. The gap is $\Theta(\sqrt L)$ in SNR, i.e.
$\Theta(L)$ in sample count. This is a statement about this estimator class,
not a general lower bound.

### 4.4 Finite-range positivity and the exact obstruction

The design is a genuine $O(nL)$ algorithm at the sharp scale for a finite
range of $L$: the inequality

$$
n=\Theta(L(t+b))\ \ge\ \Theta\!\left(\frac{L^2(t+b)}{m}\right)
$$

holds up to the explicit constant determined by the budget margin. With
$m=20$ and unoptimized constants, the floating-point crossing printed by the
verifier is near $4\times10^7$; it depends on the constants and on whether
worst-case or typical variance bounds are used. It is **not uniform in $L$**:
the required sample count grows like $L^2/m$ while the sharp scale grows like
$L$, so for every fixed $m$ the scheme eventually fails.

This is the concrete obstruction of the sampled-pair method: its per-read
information is $\Theta(\sqrt m/L)$, and the $O(L)$ budget caps $m$ at a
constant. Making $m$ grow like $L$ would restore $\Theta(1/\sqrt L)$ but costs
$\Theta(L^2)$ per read, i.e. exactly the direct evaluation.

## 5. Summed-read aggregation

A tempting $O(nL)$ scheme is to sum the reads coordinatewise and take one
FFT:

$$
U=\sum_{r=1}^nu_r,\qquad U\star U=\sum_r u_r\star u_r+\sum_{r\ne s}u_r\star u_s,
$$

cost $O(nL+L\log L)$ word operations. Write $\mu=\mathbb E[u_j]$ (independent
of $j$ after averaging over the uniform rotation) and
$\sigma_u^2=\operatorname{Var}(u_j)$.

**Proposition 5.1 (constant SNR).** Under $S_d$,

$$
\mathbb E[(u_r\star u_s)_e]=L\mu^2\quad(r\ne s),
$$

independent of $e$, while

$$
\operatorname{Var}\bigl((u_r\star u_s)_e\bigr)=\Theta(L),\qquad
\operatorname{Var}\bigl((u_r\star u_r)_e\bigr)=\Theta(L).
$$

The diagonal mean at $e=d$ exceeds its value at $e\ne d$ by $\Theta(1)$,
so the diagonal part has mean signal $\Theta(n)$ and standard deviation
$\Theta(\sqrt n\sqrt L)$, whereas the cross part has mean $0$ in its
$e$-dependence and standard deviation $\Theta(n\sqrt L)$. Hence

$$
\mathrm{SNR}=\Theta\!\left(\frac{n}{n\sqrt L}\right)=\Theta\!\left(\frac1{\sqrt L}\right),
$$

independent of $n$.

*Proof.* For $r\ne s$ the two reads have independent rotations, so
$\mathbb E[u_r(j)u_s(j+e)]=\mu^2$ for every $j$, giving the flat mean. Each
summand has variance $O(1)$ and only $O(1)$ summands are correlated (the
correlations of a read are concentrated at lag $d$), so the variance is
$O(L)$; the matching lower order follows from $L$ summands with positive
variance. The diagonal mean at lag $d$ is $v^2$ from the audited identity
(in $F$ units). Summing $n^2$ cross terms whose variances add gives the
stated orders. $\square$

Thus a single global FFT, despite being $O(nL)$, has SNR $O(1/\sqrt L)$ and
fails for $L$ beyond a constant. Splitting into $g$ groups and averaging
gives SNR $O(\sqrt g/\sqrt L)$ at cost $gL\log L+nL\le nL$, so
$g\le n/\log L$ and the SNR is $O(\sqrt{(t+b)/\log L})=O(1)$: no uniform
gain.

## 6. What has been explored, and the precise frontier

| Scheme | Per-read / total cost | Per-read SNR at $d$ | Uniform at sharp scale? |
| --- | --- | --- | --- |
| Exact lag vector (accepted sparse §2) | $\Theta(L\log L)$ | $\Theta(1/\sqrt L)$ | yes statistically, over budget |
| Packed Kronecker (§3) | $\Theta(L\log L)$ | $\Theta(1/\sqrt L)$ | no, same cost as FFT |
| All-reads packing (§3.3) | $\Theta(nL\log L)$ | $\Theta(1/\sqrt L)$ | no |
| Sampled pairs (§4) | $O(L)$ | $\Theta(\sqrt m/L)$ | no |
| Summed reads / groups (§5) | $O(nL)$ | $\Theta(1/\sqrt L)$, $n$-free | no |
| Lag-interval group tests | $O(L)$ | $\Theta(1/\sqrt{kL})$ for $k$ lags | no |
| Block/residue folding | $O(L)$ | excluded in [block-histogram-barrier-506.md](block-histogram-barrier-506.md) | no |
| $k$-mer seeding | $O(nL)$ | needs $k>d$; error-free $k$-mers then exponentially rare | no |

The lag-interval row: $\sum_{e\in E}F_e$ for an interval $E$ of $k$ lags is computable in $O(L)$ by prefix sums over the read; by the sparse identities its mean is $v^2/L$ when $d\in E$ and $0$ otherwise, and its standard deviation is $\Theta(v\sqrt{k/L})$, giving per-read SNR $\Theta(1/\sqrt{kL})$. Binary search then needs $n=\Theta(kL^2(t+b))$ reads at $k=\Theta(L)$, again $L$ times the sharp scale.

The two-defect family is the adversarial case for seeding and pairwise
alignment: the truth is rotation-close to itself (rotation distance $2$), so
anchors are not unique, and a unique anchor must span a defect, where being
error-free in two reads costs $L^{-\Theta(1)}$. This matches the
"almost periodic" obstruction recorded in
[moment-reconciliation-506.md](moment-reconciliation-506.md) §3.3.

It is worth recording where the statistical power actually sits. The
histogram of distances between observed $C$ positions within a read already
has per-read SNR $\Theta(1/\sqrt L)$ at the true spacing: the true defect pair
contributes one count to bin $d$, while the $s_C^2/L$ background pairs put
$\Theta(s_C/\sqrt L)$ fluctuation in that bin, and $s_C=\Theta(L)$. So the
sharp-scale task is exactly to compute (a sufficient part of) the sparse
autocorrelation of $s_C=\Theta(L)$ points, and the whole difficulty is that
this sparse autocorrelation is a length-$L$ convolution.

The short-sketch bound does **not** exclude an $O(L)$-bit per-read message:
at $n=\Theta(L(t+b))$ it requires average $\sum g_L(b_j)\ge cL$, and
$g_L(\Theta(L))=\Theta(L)$ is allowed (see §1 of
[short-sketch-information-506.md](short-sketch-information-506.md)). What is
missing is not information but a *linear-time extractor*: an $O(L)$-word-RAM
computation whose per-lag SNR is $\Omega(1/\sqrt L)$. The exact lag vector is
such a statistic at $\Theta(L\log L)$; the sampled-pair and summed-read
statistics are linear-time but have SNR $O(1/L)$ and $O(1/\sqrt L)$
($n$-free) respectively.

## 7. Verifier

[verify_506_packed_aggregation.py](verify_506_packed_aggregation.py) checks
exactly, with `fractions.Fraction`:

- the channel values $R\in\{57,1,1/57\}$, $w\in\{3248,56,0\}$ and
  $v=45472/855$;
- the identity $W_e-W_f=57^2(F_e-F_f)$ for all reads at $L=3,4,5$ and all
  lag pairs (and the full form of Proposition 2.1);
- the support law: $\Pr(Y_j\ne A)=1/20$ at a clean $A$ and $59/60$ at a clean
  $C/G/T$, and the exact distribution of $s$ at $L=3,4$ as a sum of
  independent indicators;
- the carry witness of Proposition 3.1 at $L=8$ and the multi-read packing
  identity of §3.3 at $n=2$, $L=3$ with exact integers;
- the moment formulas of Proposition 4.1 for every read at $L=3,4,5$ and every
  lag, for $m=1$ and $m=2$ (exact mean and variance over $J$);
- the flat cross-read mean of Proposition 5.1 and its positive
  $\Theta(L)$-order variance by exact enumeration of read pairs at $L=3$.

It does not check any asymptotic statement, any concentration constant, or the
Bernstein step of §4.3; those are analytic steps of this note, not verified.

## 8. Provenance and epistemic status

Sources on `main`: [sparse-dense-audit-506.md](sparse-dense-audit-506.md),
[sparse-offset-obstruction-506.md](sparse-offset-obstruction-506.md),
[short-sketch-information-506.md](short-sketch-information-506.md),
[block-histogram-barrier-506.md](block-histogram-barrier-506.md),
[dense-split-certificate-506.md](dense-split-certificate-506.md) and
[clean-operational-minimax-506.md](clean-operational-minimax-506.md).

Epistemic classes: Propositions 2.1, 2.2, 3.1, 4.1 and 5.1 are analytical
statements with finite exact checks, not Lean-verified. The complexity
statements in §3 are standard FFT arithmetic in the bounded-word model, not
proved lower bounds. Sections 4.3--4.4 and 5 are partial analytical
statements with unoptimized constants. Nothing here is a lower bound on the
general word-RAM problem, a solution of milestone 2, or a claim about the
dense regime.
