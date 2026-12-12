# Information in bounded blocks of full reads (#506)

Status: analytical lower bound for a restricted access model in
[milestone 2](joint-input-linear-goal-506.md). A block can apply arbitrary
computation to its rows. The interface limits the message passed between blocks.

## Model and result

Use the two-marker circles of the
[per-read sketch result](short-sketch-information-506.md). Let $L\ge9$ and
$M=\lfloor(L-1)/2\rfloor$. The markers are at 0 and $d$ for $1\le d\le M$.
Each row is an independently chosen uniform cyclic shift, followed by
independent applications of the same channel. The ordinary and marker
symbols have distinct, strictly positive channel rows $p,q$ on a finite
observation alphabet. Constants
depend only on $p,q$. In #506 these are the rows of the 5% channel, and the
circles belong to the full-read class $B=L$.

Block $j$ consumes $k_j$ consecutive rows and sends one message with at
most $2^{b_j}$ possible values. The public seed and preceding messages
determine $k_j$ and the nonnegative integer $b_j$ before the block starts.
The encoder can use the seed, preceding messages, current block and fresh
independent private randomness. The seed and message history are its only
state between blocks, and any decision to stop precedes the next block.
The decoder sees the seed and transcript and may use fresh randomness.
For any fixed constant $C_0>0$, let $1\le k_j\le C_0 L$ on active
blocks. Constants in the bounds may also depend on $C_0$.

For $1\le b\le L$, let
$H(L,k,b)=\min\{L,b[1+\min\{b,\ln(eL/b)\}/k]\}$.
Set $H(L,k,0)=0$ and $H(L,k,b)=L$ for $b>L$.
Write $C_j=k_j H(L,k_j,b_j)+k_j(k_j-1)$ when $b_j>0$, with $C_j=0$
when the budget is zero or the protocol has stopped.
For maximum error at most $2^{-t}$ with $t\ge3$:

1. If block sizes, budgets, encoder maps and the stopping schedule are
   fixed by the public seed before the data,
   $\mathbb E_{\rm seed}\sum_j C_j\ge cL^2(t+\ln L)$.
2. If they are adaptive and the protocol has a deterministic finite cap on
   rows, $\mathbb E_{\rm ref}\sum_j C_j\ge cL^2t$. The reference experiment
   independently redraws a uniform spacing for each raw row.

At $n=O(L(t+\ln L))$ rows and $k_{\max}=o(L)$, the nonadaptive result
requires a row-weighted mean budget of $\Omega(L)$,
$\mathbb E_{\rm seed}\sum_j k_jb_j/n=\Omega(L)$. For equal block sizes
this is $\Omega(L)$ bits per block on average. The adaptive result gives
the same reference-mean bound when $t\ge\ln L$, with $n$ now the row cap.

## Block likelihood and its first-order part

Under $P_0=p^{\otimes L}$ write $Z_i=q(X_i)/p(X_i)-1$, with mean zero and
variance $v>0$, and $F_d=\sum_i Z_iZ_{i+d}$ with cyclic indices.
The density of the one-row law $P_d$ relative to $P_0$ is

    r_d = 1 + (2/L) sum_i Z_i + F_d/L.

Each $r_d$ averages products of two channel likelihood ratios. Thus $r_d$
and its uniform mean $r$ are bounded above and away from zero by channel
constants. Let $R=rP_0$ and $\bar F=M^{-1}\sum_d F_d$. Under $R$,
$\Delta_d=(F_d-\bar F)/(Lr)$ is centered and
$a_d=\mathbb E_R\Delta_d^2\le C/L$. Indeed, each lag enumerates $L$
distinct unordered pairs, disjoint across lags in this range, and the pair
products are orthogonal under $P_0$.

For $k$ independent $R$ rows the true density is
$D_d=\prod_{i=1}^k(1+\Delta_{d,i})$. Products indexed by distinct row
subsets are orthogonal by independence and centering. Hence

    D_d - 1 = sum_i Delta_(d,i) + W_d,
    E_R W_d^2 = (1+a_d)^k - 1 - k*a_d <= C k(k-1)/L^2.

The last bound uses the binomial expansion and $ka_d\le CC_0$.
Conditional expectation given the message is an $L^2$ contraction.

Let $U$ be the unitary discrete Fourier transform and set
$Y_a=|(UZ)_a|^2-v$. For $d\ne0$, cyclic autocorrelation gives
$F_d=\sum_a Y_a\exp(2\pi iad/L)$. For block rows define

    V_a = (1/sqrt(k)) sum_i Y_a(row i)/r(row i).

The vector $V$ is centered under the reference. Conditional expectation
commutes with the Fourier transform. Apply Parseval, restrict to the $M$
lags and center over them by orthogonal projection. Since $M\ge L/3$,

    (1/M) sum_d E_R (E_R[sum_i Delta_(d,i) | X])^2
      <= C (k/L^2) E_R sum_a (E_R[V_a | X])^2.

## Conditional Fourier energy

The [one-row moment bound](short-sketch-information-506.md#3-a-sharper-bound-via-the-fourier-basis)
for $T=\lambda\cdot Y$ gives
$\mathbb E_0 e^{sT}\le e^{Cs^2\|\lambda\|_2^2}$ when
$|s|\|\lambda\|_\infty\le c$. To transfer this to the reference, let
$a=\inf r>0$. The linear term in $\mathbb E_R e^{sT/r}$ vanishes.
In the remaining power series the absolute term of order $m\ge2$ is at
most $\mathbb E_0|sT|^m a^{1-m}/m!$. Consequently

    E_R exp(sT/r)
      <= 1 + a E_0[exp(|sT|/a)-1-|sT|/a]
      <= 1 + a E_0[exp(sT/a)+exp(-sT/a)-2]
      <= exp(C' s^2 ||lambda||_2^2)

for a smaller range of $s$. The last inequality uses $a\le1$ and
$1+2(e^x-1)\le e^{2x}$. Multiply these bounds at $s/\sqrt k$ over
independent rows. The same moment bound holds for $\lambda\cdot V$
when $|s|\|\lambda\|_\infty\le c'\sqrt k$.

Let $u(x)=\mathbb E_R[V\mid X=x]$ and
$A(x)=\ln(1/\Pr_R(X=x))$. Conditional Jensen gives
$s\lambda\cdot u\le A+Cs^2\|\lambda\|_2^2$. For unit
$\lambda=u/\|u\|_2$, choose a positive $s$ of order
$\min(\sqrt A,\sqrt k)$. This gives $\|u\|_2^2\le C(A+A^2/k)$,
with the zero case following by continuity. The alphabet bound gives
$\mathbb E_R A\le b\ln2$ and
$\Pr_R(A>b\ln2+z)\le e^{-z}$ for $z\ge0$.
For $b\ge1$ the expected energy is at most $C(b+b^2/k)$.

For another bound, clip each $\lambda_a$ to the value of $u_a$ in
$[-\sqrt k,\sqrt k]$ and take a small fixed $s>0$. Absorption gives
$\sum_a\min(u_a^2,\sqrt k|u_a|)\le CA$.
For $D\ge1$ the part with $|u_a|\le D$ contributes at most
$CA\max(1,D/\sqrt k)$. For the rest use
$u_a^2\le 4(|u_a|-D/2)_+^2$ and conditional Jensen. The one-coordinate
moment bound and Chernoff give the tail
$2\exp[-c\min(z^2,\sqrt k z)]$ at $z$. After integrating the squared
excess past $D/2$, the tail contribution is at most
$CL\exp[-c'\min(D^2,\sqrt k D)]$.
Choose $D$ a large constant times
$\max(\sqrt{\ln(eL/b)},\ln(eL/b)/\sqrt k)$ for $1\le b\le L$.
This gives $Cb[1+\ln(eL/b)/k]$.
Unconditional Jensen caps the energy by $CL$. A constant message has
zero energy. Taking the minimum gives $\mathbb E_R\|u(X)\|_2^2\le CH(L,k,b)$.

## Information and error

Let $Q_d$ and $Q_{\rm ref}$ be the fixed-spacing and reference message laws.
The density of $Q_d$ relative to $Q_{\rm ref}$ is
$G_d=\mathbb E_R[D_d\mid X]$. The expansion and energy estimate give

    (1/M) sum_d chi^2(Q_d || Q_ref)
      <= (C/L^2) [k H(L,k,b) + k(k-1)].

A constant message has zero divergence. Conditional on the public seed,
nonadaptive block messages are independent. Average forward KL to the
reference bounds the uniform-spacing mutual information, so Fano gives
the $\ln L$ term.

For the confidence term, use squared Hellinger distance defined as one
minus affinity. The one-row bound and product affinity give squared
distance at most $Ck/L$ between $P_d^{\otimes k}$ and $R^{\otimes k}$.
The one-row pairwise affinity is bounded below by a positive channel
constant, since both densities relative to $P_0$ are. Its deficit is
$O(1/L)$ by the triangle inequality. Hence one-row negative log affinity
is $O(1/L)$, and data processing bounds the pairwise message affinity
below by $\exp(-Ck/L)\ge\exp(-CC_0)$. For affinities above this constant,
negative log affinity is at most a constant times squared Hellinger
distance. The triangle inequality bounds it by a constant times the
sum of the two forward chi-squared divergences to $Q_{\rm ref}$.
Negative log affinity adds over independent blocks. With the public
seed included in the transcript, affinity is the seed average of the
conditional affinities, so Jensen bounds its negative log by the
expectation of that sum. A decision with both errors at most $2^{-t}$
has affinity at most $2\cdot 2^{-t/2}$ by Cauchy–Schwarz on the two
decision events. Data processing transfers this upper bound to the
transcript, including for randomized decoding. Average over
distinct spacings. Together these give
a lower bound proportional to $t+\ln L$.

### Adaptive blocks

For predictable choices we bound reverse KL. For $k=1$, $D_d$ and
$G_d$ are uniformly bounded away from zero, so reverse KL is at most
$C\mathbb E_R(G_d-1)^2$. For $k\ge2$ write $J_d=\ln D_d$.
The [degree-two moment bound](short-sketch-information-506.md#2-a-degree-two-conditional-moment-bound)
gives $\|\Delta_d\|_{p,R}\le C_p/\sqrt L$ for $2\le p\le8$.
The one-row density is bounded away from zero, so $\ln(1+\Delta_d)$
satisfies the same bound. Its mean is $O(1/L)$ by a second-order
Taylor bound and $\mathbb E_R\Delta_d=0$. In the eighth moment of
the centered sum, terms with a singleton row index vanish. At most
four distinct indices contribute to a term, each term bounded by
$C/L^4$ using the single-row moments. Thus
$\|J_d\|_8\le C(\sqrt{k/L}+k/L)$. Similarly the binomial theorem gives
$\mathbb E_R D_d^8\le(1+C/L)^k$.
Since $|e^J-1|\le |J|(1+e^J)$, Hölder gives
$\|D_d-1\|_4\le C\sqrt{k/L}$. Conditional Jensen and Markov give
$\Pr_R(G_d<1/2)\le C(k/L)^2$.

Reverse KL equals $\mathbb E_R[-\ln G_d+G_d-1]$. On $G_d\ge1/2$ the
integrand is at most $C(G_d-1)^2$. On $G_d<1/2$ conditional Jensen
bounds $-\ln G_d$ by $\mathbb E_R[-J_d\mid X]$. Hölder bounds that
contribution by $\|J_d\|_4\Pr_R(G_d<1/2)^{3/4}\le C(k/L)^2$.
As $k^2\le2k(k-1)$ for $k\ge2$, average reverse KL has the same upper
bound as forward chi-squared divergence up to a channel constant.

At each adaptive step the size and alphabet are fixed given the history
and seed, and the next unconsumed rows have the appropriate iid law.
Pad with dummy messages up to the deterministic row cap. The reference-first
chain rule upper-bounds average transcript reverse KL by
$(C/L^2)\mathbb E_{\rm ref}\sum_j C_j$. Map out-of-family decisions to
one fixed spacing. Under the reference, the average over $d$ of the
probability of deciding against $d$ is $1-1/M$. Under truth $d$ the same
event has probability at most $2^{-t}$. Binary data processing
lower-bounds average reverse KL by $(1-1/M)t\ln 2-\ln 2$.

For the mean-budget conclusions, the total quadratic remainder is at
most $k_{\max}n$. The function $h(b)=b\ln(eL/b)$, extended by zero at
zero and by $L$ above $L$, is concave and $H(L,k,b)\le 2h(b)$.
Apply Jensen with weights $k_j/n$ and then over the seed or reference.
Give unused rows zero-budget weight when $n$ is a cap.

## A bound that also applies to linear-size blocks

The quadratic remainder can dominate the preceding estimate when
$k$ is proportional to $L$. In that range a directional moment bound
on the entire block likelihood gives a different useful consequence.
Fix any even $m\ge4$. Define $A_j=2^{2b_j/m}$ for $b_j>0$ and $A_j=0$
for zero-budget or stopped blocks. Under the same upper bound
$k_j\le C_0L$ and error guarantee as above:

- Nonadaptive protocols satisfy
  $\mathbb E_{\rm seed}\sum_j k_j A_j\ge c_m L^2(t+\ln L)$.
- Adaptive protocols satisfy
  $\mathbb E_{\rm ref}\sum_j k_j A_j\ge c_m L^{3/2}t$.

At $n=O(L(t+\ln L))$ these moment bounds imply a maximum budget of
$\Omega((\ln L)^2)$ even with adaptive choices. The row-weighted
mean budget is $\Omega((\ln L)^2)$ for nonadaptive protocols and
$\Omega((\ln L)^2t/(t+\ln L))$ under the adaptive reference.
These statements permit different block sizes.

### Directional moments of the product likelihood

For any deterministic vector $\lambda$ on the $M$ lags, the degree-two
bound gives $\|\lambda\cdot\Delta\|_{m,R}
\le C_m\|\lambda\|_2/\sqrt L$. Indeed
$\sum_d\lambda_d(F_d-\bar F)$ uses distinct pair coefficients
$\lambda_d-\bar\lambda$, with total squared coefficient norm at most
$L\|\lambda\|_2^2$. The bounded factors from $r$ preserve the estimate.
For $D_{d,j}=\prod_{i=1}^j(1+\Delta_{d,i})$, Taylor expansion on the
bounded range of the positive one-row density gives

    E_R (1+Delta_d)^m <= 1+C_m/L,
    E_R (1+Delta_d)^(-2) <= 1+C/L.

Here the linear term vanishes and the second moment is $O(1/L)$.
Independence then gives $\|D_{d,j}\|_m\le C_m'$ and
$\mathbb E_R D_{d,j}^{-2}\le C'$ uniformly for $j\le C_0L$.

For $\|\lambda\|_2=1$, $S_j=\sum_d\lambda_d(D_{d,j}-1)$ is a martingale
over the rows. Conditional on the preceding rows the increment is
the next $\Delta$ dotted with $(\lambda_d D_{d,j-1})_d$. The directional
bound and Minkowski in $L^{m/2}$ give
$\|S_j-S_{j-1}\|_m\le B_m/\sqrt L$, since
$\|(\sum_d\lambda_d^2D_{d,j-1}^2)^{1/2}\|_m\le C_m'$.

For clarity, if all increments have $m$-norm at most $B$, then
$\|S_j\|_m\le K_mB\sqrt j$. To prove it for even $m$, expand the
$m$-th power and drop the first-order term by conditional centering.
Hölder bounds the remaining terms by
$\sum_{r=2}^m{m\choose r}\|S_{j-1}\|_m^{m-r}B^r$.
For $j\ge2$, this is at most
$2^m K_m^{m-2}B^m(j-1)^{(m-2)/2}$ under the inductive bound with
$K_m\ge1$. The difference between the proposed bounds at $j$ and
$j-1$ is at least $K_m^m B^m(j-1)^{(m-2)/2}$.
Choose $K_m^2\ge2^m$ and use the single increment at $j=1$.
Thus $\|S_k\|_m\le C_m\sqrt{k/L}$.

### Projected moments and transcript bounds

Fix a message $x$ of reference probability $s_x>0$ and let
$u(x)=(G_d(x)-1)_d$. Conditional Hölder applied in the direction
$u/\|u\|_2$ gives $\|u(x)\|_2\le C_m\sqrt{k/L}\,s_x^{-1/m}$.
For $q=2$ or $4$, the alphabet bound gives
$\sum_x s_x^{1-q/m}\le 2^{qb/m}$. Thus

    avg_d E_R |G_d-1|^q <= (C_m/M)(k/L)^(q/2) 2^(qb/m).

We used $\sum_d |u_d|^q\le\|u\|_2^q$.
At $q=2$ this is the requisite forward chi-squared bound. For reverse
KL use the reverse chi-squared bound
$E_R[(G_d-1)^2/G_d]$. Conditional Jensen gives
$E_R G_d^{-2}\le E_R D_d^{-2}\le C'$.
Cauchy–Schwarz in the reference output and uniform lag gives
$C_m k/(L\sqrt M)\,2^{2b/m}$ using the fourth moment above.
A constant message again has zero divergence. The nonadaptive
affinity and Fano arguments and the adaptive reference-first
argument now apply with these two bounds, yielding the stated orders.

### Quantitative bit budgets

The degree-two estimate gives $\|\lambda\cdot\Delta\|_{m,R}
\le Cm\|\lambda\|_2/\sqrt L$ with $C$ independent of the moment order.
For one coordinate, expand $\mathbb E_R e^{m\Delta_d}$, whose linear
term vanishes. For term order $r\ge2$, use
$\|\Delta_d\|_{r,R}\le Cr/\sqrt L$ and $r!\ge(r/e)^r$. If
$m\le c\sqrt L$, the series after the constant term is bounded by a
geometric sum $Cm^2/L$. Since $1+\Delta_d\le e^{\Delta_d}$, this yields
$\mathbb E_R(1+\Delta_d)^m\le 1+Cm^2/L$ and
$\|D_{d,j}\|_m\le\exp(Cmj/L)$.
The increment bound therefore has $B_m\le Cm\exp(CmC_0)$.
With the explicit $K_m=2^{m/2}$ above, both projected divergence
estimates hold with their prefactors $C_m\le \exp(C_*m)$ for
some fixed $C_*$.

Choose an even $m$ of order $\eta\ln L$ for small fixed $\eta>0$.
For blocks with $b_j\le a(\ln L)^2$, choose $a>0$ small enough that
both $\exp(C_*m)$ and $2^{2b_j/m}$ are bounded by $L^{1/8}$.
With at most $n=O(L(t+\ln L))$ rows, the contribution of these
blocks to forward information and pairwise negative log affinity
is $o(t+\ln L)$. Their contribution to the adaptive reverse divergence
is $o(t)$, uniformly for $t\ge3$.

On blocks above this budget threshold, data processing gives the
coarser upper bound $Ck/L$ for forward or reverse KL and for
pairwise negative log affinity. The KL statements follow by adding
the one-row bounds $C/L$, using the positive bounded densities
and $\mathbb E_R\Delta_d^2=O(1/L)$. The affinity statement follows
from the raw product bound above. Therefore the seed-mean number
of rows in high-budget blocks is at least $cL(t+\ln L)$ in the
nonadaptive protocol. In the adaptive reference it is at least $cLt$.
Multiplying by the budget threshold and dividing by $n$ proves
the row-weighted claims. In particular a bound below the threshold
on every block would contradict either requirement.

The same quantitative argument allows a deterministic block cap
$K=o(L\ln L)$, including superlinear blocks. Set $\gamma=1+K/L$.
The martingale norm, inverse moment and affinity conversion used here
give prefactors at most $\exp(C_*m\gamma)$ in the information bounds.
This follows from the displayed product moment bounds, the factor
$K_m=2^{m/2}$, and the factor $\exp(Ck/L)$ for converting affinity
deficit to negative log affinity. Choose the even $m$ of order
$\eta\ln L/\gamma$, which tends to infinity and stays within the
moment range. The preceding low-budget argument then applies with
threshold $a(\ln L)^2/\gamma$. The raw bounds on high-budget blocks
have the same $Ck/L$ coefficient. Thus the maximum and nonadaptive
row-mean bounds are $\Omega((\ln L)^2/\gamma)$, and the adaptive
row-mean bound is $\Omega((\ln L)^2t/[\gamma(t+\ln L)])$.

## Achieving the bit bound on this family

For equal-size nonadaptive blocks, $\Theta(L)$ bits per block suffice
at the stated row scale when $k=o(L)$. For lag $j$, compute
$U_j=(\sum_{i=1}^k F_j(\mathrm{row}\ i))/(v\sqrt{kL})$.
The pair orthogonality gives $\mathbb E_{P_d}F_j=v^2\mathbf{1}_{j=d}$.
The mean gap of $U_j$ between spacing $j$ and any other truth is
$v\sqrt{k/L}$. Under $R^{\otimes k}$ the fourth norm of $U_j$ is
uniformly bounded. The one-row fourth norm of $F_j$ is $O(\sqrt L)$
by the degree-two bound and its reference mean is $v^2/M$. Expand
the fourth moment after centering across independent rows to bound
the normalized sum. The block likelihood expansion also gives
$\|D_j-D_d\|_2\le C\sqrt{k/L}$.

Clip $U_j$ to $[-A_0,A_0]$ for a large fixed $A_0$. The difference
between the clipped and original means across the two truths is
bounded by
$\|D_j-D_d\|_2\|U_j-\operatorname{clip}(U_j)\|_2$.
The second factor is at most $\|U_j\|_4^2/A_0$, so at least half the
mean gap remains. Send one randomized bit per lag with mean
$1/2+\operatorname{clip}(U_j)/(2A_0)$. For each lag, the bits from
different blocks are independent with a mean gap of order
$\sqrt{k/L}$. Threshold between the mean for spacing $j$ and the
largest mean under any alternative. Hoeffding and a union bound
over lags give error at most $2^{-t}$ with
$O((L/k)(t+\ln L))$ blocks.

### Adaptive bit budgets at fixed confidence

The same bit construction lets a block test any group of at most $b$
lags. Apply the [halving schedule](short-sketch-information-506.md#6-one-bit-upper-bounds-on-the-two-defect-family)
until at most $b$ candidates remain. In round $r$, partition the remaining
$m_r=\lceil M/2^r\rceil$ candidates into groups of size at most $b$.
Test each group on $\lceil C(L/k)(t+r+1)\rceil$ fresh blocks, using one
bit per lag in that group. Each individual test has error at most
$p_r=2^{-t}/(8\cdot2^r)$. Conditional on survival of the true lag into
the round, it is rejected with probability at most $p_r$. Markov's
inequality bounds the chance that at least $\lceil m_r/2\rceil$ false
lags are accepted by $2p_r$. This needs no independence among lag
tests within a group. Keep $\lceil m_r/2\rceil$ candidates, preferring
accepted lags. In the final group test with per-lag error
$2^{-t}/(4b)$. The total loss probability is at most $2^{-t}$.

While $m_r>b$, there are at most $2m_r/b$ groups. The geometric sum
over rounds, including the final group, uses
$O((L/k)[(L/b)t+\ln(b+1)])$ blocks for $1\le b\le M$.
The ceilings fit this bound because $k\le C_0L$ and $t\ge3$.
Thus at fixed $t$ one can use $O(L\ln L)$ rows and
$b=O(L/\ln L)$ bits per block.

For the converse at fixed $t$ and row cap $n=O(L\ln L)$, take equal
block sizes $k=o(L/\ln L)$. Put
$\bar b=\mathbb E_{\rm ref}\sum_j k b_j/n$, including unused rows with
zero budget. The remainder $kn$ is $o(L^2)$, and the adaptive
lower bound gives $\mathbb E_{\rm ref}\sum_j k H(L,k,b_j)/n
\ge cL/\ln L$. Since $H(L,k,b)\le b+h(b)/k$, concavity gives
$\bar b+h(\bar b)/k\ge cL/\ln L$. For sufficiently small fixed $a>0$,
substituting $b_0=a(L/\ln L)\min\{1,k/\ln\ln L\}$ in the left side
gives a value below $cL/\ln L$: indeed
$\ln(eL/b_0)=O(\ln\ln L)$ uniformly for $k\ge1$, and the resulting
bound has coefficient $O(a)$ for large $L$. The left side is increasing,
so $\bar b\ge b_0$. This matches the adaptive bit order
$L/\ln L$ when $k$ is at least a fixed multiple of $\ln\ln L$ and still
$o(L/\ln L)$.

## Reproducible checks

Run [the finite verifier](verify_506_block_sketch.py) with Python 3.
It enumerates binary-channel likelihoods from the cyclic shifts and checks
the lag means, product expansion, orthogonality, and forward and reverse
projection inequalities for a nonlinear stochastic message with exact
rational arithmetic. It covers five length and block-size combinations
through $L=9$ and $k=3$.

## Scope

This proof covers arbitrary nonlinear within-block compression and
predictable block boundaries. Its lower bound concerns communicated
bits. Unrestricted aggregation, superlinear word-RAM lower bounds
and general full-read recovery remain separate questions.
