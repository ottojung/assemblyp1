# Linear-time full-read decoding at $B=L$: the $k$-mer spectrum decoder, its exact obstruction, and the correlation bottleneck (#506)

Status: **research note, independently audited** in
`linear-time-full-read-decoder-audit-506.md` (the `O(nL)` k-mer decoder,
its constant and `L <= 9` coverage pass; the fixed-k block obstruction passes
as an obstruction to fixed-width-spectrum estimators only; the pair front end
passes after four repairs, including separate handling of lag `d = 0`; no
`O(nL)` decoder for all primitive truths is proved), session 49, 2026-12-11, branch
`research/506-s49-bldecode3-20261211`, prepared by SubQ Savant 1.4 Free
(managed agent identity, Subquadratic). No Lean, no merge, no manuscript or
slide change. This note does **not** solve the packet's full $O(nL)$ target
for every primitive truth. It proves an $O(nL)$ decoder on an explicitly
defined subclass (all truths when $L\le9$), a sharp obstruction to every
fixed-width $k$-mer-spectrum route, and it isolates the exact places where
the remaining linear-time claims fail. Milestone 2 remains open.

Controlling plan: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(owner directive 2026-12-08, exactly $\varepsilon=1/20$ symmetric
substitution). Scope lock followed: primitive circular singleton own-length
$L$-spectrum fibre truths of unknown length $h\ge L\ge2$, branching allowed,
$n$ iid uniform-start oriented reads of common length $L$, estimator gets
neither $h$ nor $B$. This note is about the $B=L$ branch ($h=L$), the branch
a length selector would dispatch to; no selector is supplied or claimed.

Accepted notes read and used: [full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md)
(commits `793e29c`/`58d2f8f`) together with its independent audit
[full-read-nstar-sharp-audit-506.md](full-read-nstar-sharp-audit-506.md)
(`6b35007`), [pair-spectrum-phase-ambiguity-506.md](pair-spectrum-phase-ambiguity-506.md),
[pair-class-decoder-506.md](pair-class-decoder-506.md) and their audit
[session49-decoder-pinning-audit-506.md](session49-decoder-pinning-audit-506.md)
(§6 corrected statements used). Also read:
[sparse-offset-obstruction-506.md](sparse-offset-obstruction-506.md),
[single-placement-moments-506.md](single-placement-moments-506.md),
[moment-reconciliation-506.md](moment-reconciliation-506.md),
[bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md).

Companion bounded verifier:
[`verify_506_s49_bldecode3.py`](verify_506_s49_bldecode3.py) (standard
library only; exact `Fraction`/integer arithmetic except where a line is
labelled numeric). Recorded output is in §7.

## 0. Result

Throughout, $\varepsilon=1/20$, $K(a,a)=19/20$ and $K(a,b)=1/60$ for
$a\ne b$, $M=K^{-1}$ has $M(a,a)=59/56$, $M(a,b)=-1/56$, $\alpha=59/56$,
$t=\log_2(1/\delta)$, and $S$ is a primitive circular DNA word of length
$h=L$ (so the singleton own-length fibre is automatic, Lemma 1.1 of the
yardstick note). Indices are in $\mathbf Z_L$. For $1\le k\le L$ the cyclic
$k$-mer multiplicity is $D_c(S)=\#\{x\in\mathbf Z_L:S_xS_{x+1}\cdots S_{x+k-1}=c\}$,
$c\in\Sigma^k$.

- **Theorem A (proved here): an $O(nL)$ decoder on the $k$-mer-rigid
  subclass.** Put $k=\min(9,L)$ and $n=\lceil14000\,L\,(t+\ln L)\rceil$.
  There is a deterministic estimator, given only $L,\delta$ and the reads
  (never $B$ or $G$),
  that runs in worst-case $O(nL)$ word-RAM time and $O(L)$ words of space
  and, with probability $\ge1-\delta$, recovers every exact cyclic
  $k$-mer count $D_c(S)$. If the multiset $\{D_c\}$ has a unique
  realization up to rotation (which holds automatically when $L\le9$),
  the same estimator outputs a representative of $[S]$. Consequently all
  primitive truths of length $L\le9$ are decoded in $O(nL)$ time.
- **Theorem B (proved here): no fixed-width $k$-mer spectrum determines a
  primitive truth.** For every $k\ge1$ and $L=3k+3$ there are two primitive
  circular DNA words, not rotations of each other, with identical cyclic
  $k$-mer spectra. For $k=9$, $L=30$. Hence no estimator depending on the
  reads only through a fixed-width $k$-mer spectrum can be uniform over
  the $B=L$ class, and the natural $O(nL)$ route through $k$-mer counting
  cannot be completed for all truths.
- **Proposition C (proved here): the fixed-placement pair front end.** The
  statistics $M(a,Y_0)M(b,Y_d)$ estimate $Q_d(a,b)/L$ without bias. All
  $16L$ labelled pair counts are rounded exactly from
  $n=O(L^2(t+\log L))$ reads in $O(nL)$ time. At the sharp
  $n=14000L(t+\ln L)$ the same statistic has standard error
  $\Theta(\sqrt{L/(t+\ln L)})$ on $Q_d$, so this route is off by a factor
  $L$ in sample count, not by a log factor in time.
- **Where linear time fails (exact accounting, §5).** The sharp-rate pair
  front end needs all $L$ lag correlations of each read; the known method is
  one length-$L$ FFT per read, $O(nL\log L)$ total. Under the standard
  word-RAM convolution conjecture this cannot be improved to $O(nL)$ by
  that route. Inversion from exact order-$\le9$ moments costs
  $L^{r-1}$ per extracted Fourier product ($O(L^3)$ for a spanning set of
  triple products, $O(L^9)$ for the order-$9$ cocycle products),
  sequential letter-by-letter reconstruction costs $O(nL)$ per decided
  letter ($O(nL^2)$ total), and pair-class listing has no polynomial bound.
  These are the three precise gaps; none is a lower bound for the
  unrestricted problem.

The best proved uniform time for all truths in this note is therefore
$O(nL)$ only for $L\le9$ and for the rigid subclass; otherwise the best
assembled bound known from the audited decoder notes remains
$O(nL\log L+T_A+N_{\rm tests}nL)$ under their stated hypotheses.

## 1. Setting and conventions

### 1.1 Read law

$S\in\Sigma^L$ is primitive and circular. A read is $Y_x=S_{x+R}$ for a
uniform $R\in\mathbf Z_L$, then each coordinate independently passes through
$K$. Equivalently $q_S(y)=\frac1L\sum_r\prod_iK(S_{i+r},y_i)$. Because the
read length equals the truth length, every read is a full noisy rotation of
$S$; this is the only structural fact used below and it is special to the
$B=L$ branch.

### 1.2 $k$-mer spectrum and de Bruijn graph

For $k\le L$ the cyclic $k$-mer multiset of $S$ is $\{D_c(S)\}_{c\in\Sigma^k}$,
$\sum_cD_c=L$. Its de Bruijn multigraph $G_k(S)$ has vertex set
$\Sigma^{k-1}$ and $D_c$ parallel edges $c_{[0,k-1)}\to c_{[1,k)}$ labelled
$c$. A length-$L$ cyclic word $W$ has the same $k$-mer spectrum iff its
edges form an Eulerian circuit of $G_k(S)$.

**Definition 1.1 ($k$-mer rigidity).** $S$ is $k$-mer rigid if every
Eulerian circuit of $G_k(S)$ gives a word in the rotation class $[S]$.
A sufficient condition is that every vertex of $G_k(S)$ has out-degree
$1$: then $G_k(S)$ is a disjoint union of directed cycles, and the edges of
$S$ form a connected closed walk, so it is one cycle and the circuit is
forced. For $k=L$, $G_L(S)$ is a simple cycle for every primitive $S$
(each rotation is a distinct edge), so every truth is $L$-mer rigid.

### 1.3 Word-RAM

Words have $\Omega(\log n)$ bits, as in the clean operational model
recorded in [clean-operational-minimax-506.md](clean-operational-minimax-506.md);
all integers below fit in $O(1)$ words. Time is worst case over inputs,
including preprocessing; the estimator is deterministic given its reads.

## 2. The $O(nL)$ $k$-mer-spectrum front end

### 2.1 Raw cyclic $k$-mer counts

Fix $k=\min(9,L)$ and encode $\Sigma$ in base $4$. Because the branch has
$h=L$, a read is a rotation of the whole circular truth, so it is correct
to treat each read as circular; this is the only place where the branch
assumption enters the algorithm. For one read, slide a length-$k$ window:
the first window costs $O(k)$, and
each next window is $O(1)$ by
${\rm code}_{x+1}=4\,({\rm code}_x-d_x4^{k-1})+d_{x+k}$ with precomputed
$4^{k-1}$. Incrementing the counter of the current window gives, in $O(L)$
time per read,

$$
N_y=\sum_{\text{reads}}\sum_{x\in\mathbf Z_L}\mathbf 1[Y_xY_{x+1}\cdots Y_{x+k-1}=y],
\qquad y\in\Sigma^k.
$$

Total time $O(nL)$; space $4^k$ counters.

### 2.2 Separable inverse channel

The $k$-fold channel maps a clean $k$-mer count vector $D$ to
$(PD)_y=\sum_cD_c\prod_iK(c_i,y_i)$. Since $K$ is a tensor product, so is
$P^{-1}$: apply $M$ along each coordinate. With the integer matrix
$\widetilde M=56\,M$ (entries $59$ on the diagonal, $-1$ off it),

$$
\widehat D_c:=\frac1n\sum_{y\in\Sigma^k}N_y\prod_{i=1}^k\widetilde M(c_i,y_i)\Big/56^k
\quad\text{satisfies}\quad
\mathbf E\widehat D_c=D_c.
$$

The scaled numerator is computed by $k$ tensor passes, $O(k\,4^k\cdot4)$
integer operations. Every intermediate is bounded by
$nL\,59^k4^k$, i.e. $O(\log n)$ bits because $k\le9$ and $L\le n$: $O(1)$
words. Each $\widehat D_c$ is rounded to the nearest integer.

### 2.3 Exactness at the yardstick sample count

$\widehat D_c=L\cdot\overline T$ where
$T=\frac1L\sum_x\prod_iM(c_i,Y_{x+t_i})$ at $t=(0,1,\dots,k-1)$. The
yardstick note's variance lemma gives $\operatorname{Var}(T)\le V_9/L$ with
$V_9=81\alpha^{18}$ and $|T|\le\alpha^9=:B_1$, and its bound (C) states,
for $n\ge14000L(t+\ln L)$ and with probability $\ge1-\delta$, that **all**
order-$\le9$ one-hot counts at distinct offsets are exact (Bernstein at
deviation $1/(2L)$, union bound over $Q\le9\cdot4^9L^8$ queries, with
$8C_B\le14000$, $C_B=8V_9+\frac83B_1$). Our $k$-mer queries are the subset
with $r=k$ and $t=(0,\dots,k-1)$, whose number is $4^k\le4^9$; a subset of a
good event is good. This imports the audited statement (C); its arithmetic
is rechecked in the verifier ($8C_B=13296.36\ldots\le14000$ exactly).

### 2.4 Theorem A1

**Theorem A1.** Let $L\ge2$, $0<\delta\le1/8$, $t=\log_2(1/\delta)$,
$k=\min(9,L)$, $n=\lceil14000L(t+\ln L)\rceil$. The estimator of §§2.1–2.2
is deterministic, runs in worst-case $O(nL)$ word-RAM time and $O(L)$ words,
and with probability $\ge1-\delta$ over the reads returns
$\widehat D_c=D_c(S)$ for every $c\in\Sigma^k$.

*Proof.* §2.1 is $O(nL)$; §2.2 is $O(k4^k)$; rounding is $O(4^k)$; §2.3
gives the error event. ∎

## 3. Reconstruction from exact $k$-mer counts

### 3.1 $k=L$ (in particular $L\le9$)

Here $D_c$ is the multiplicity of $c$ in the rotation multiset of $S$. For
primitive $S$ it is exactly $1$ on the $L$ rotations and $0$ elsewhere. Any
$c$ with $D_c>0$ is a representative of $[S]$; the support scan is
$O(4^L)\le O(4^9)$. This is a complete decoder for all primitive truths with
$L\le9$.

### 3.2 $k=9<L$: Eulerian realization

Given exact $D_c$, build $G_9(S)$ with $L$ edges and run Hierholzer's
algorithm: $O(L+4^8)$ time and $O(L)$ words. The output is a cyclic word $W$
whose cyclic $9$-mer multiset is exactly $\{D_c\}$. If $S$ is $9$-mer rigid,
$W\in[S]$. No uniqueness test is performed at runtime; rigidity is a promise
on the truth, sufficient conditions in Definition 1.1.

### 3.3 Theorem A2

**Theorem A2.** Under the event of Theorem A1, the estimator of §3.1
($L\le9$) or §3.2 ($L>9$) outputs a representative of $[S]$ whenever $S$
is $k$-mer rigid with $k=\min(9,L)$. Its additional time is $O(L+4^9)$.
In particular, for every $L\le9$ and every primitive truth, one
$O(nL)$-time estimator succeeds at $n=\lceil14000L(t+\ln L)\rceil$ with
probability $\ge1-\delta$.

*Proof.* Theorem A1 gives the exact spectrum; §3.1/§3.2 produce a realization;
rigidity identifies its class. ∎

The class covered for $L\ge10$ is a proper subclass: §4 shows that no
fixed-width spectrum, in particular $k=9$, is rigid for all primitive
truths. The decoder of Theorem A2 is not a decoder for every truth.

## 4. The exact obstruction to fixed-width spectra

### 4.1 The block family

Fix $k\ge1$ and put $L=3k+3$. Work over four distinct DNA letters
$A,B,C,D$ and define

$$
S=A^kBA^kCA^kD,\qquad S'=A^kBA^kDA^kC
$$

(with $A^k$ denoting $k$ consecutive $A$'s; the displayed words have length
$3k+3$). Both are primitive: $B,C,D$ occur exactly once, so a repetition
factor divides $1$. They are not rotations: the cyclic order of the three
distinct letters is $B,C,D$ in $S$ and $B,D,C$ in $S'$, and a rotation
preserves cyclic order.

### 4.2 Equal $k$-mer spectra

The distance between consecutive block letters is $k+1$. A window of length
$k$ spans $k-1$ steps, so it contains at most one of $B,C,D$. Every
$k$-mer is therefore of one of the forms $A^k$ or $A^jXA^{k-1-j}$ with
$X\in\{B,C,D\}$ and $0\le j\le k-1$ (the surrounding runs have at least
$k-1$ $A$'s on each side), and the multiplicity of $A^jXA^{k-1-j}$ is one
per occurrence of $X$. Hence the multiplicity multiset is
$\{A^k\ \text{repeated}\ L-3k\}\cup\{A^jXA^{k-1-j}:X\in\{B,C,D\},\,0\le j<k\}$,
which depends only on the set $\{B,C,D\}$, not on the order. Thus
$D_c(S)=D_c(S')$ for every $c\in\Sigma^k$.

### 4.3 Theorem B

**Theorem B.** For every $k\ge1$ there is $L=3k+3$ and a pair of primitive
length-$L$ DNA truths, in distinct rotation classes, with identical cyclic
$k$-mer spectra. In particular, for $k=9$ at $L=30$, the $9$-mer spectrum does
not determine a primitive truth up to rotation. Consequently no estimator
that depends on the reads only through their cyclic $k$-mer spectrum is
correct on the whole $B=L$ class.

*Proof.* §4.1–4.2. The last sentence: on any read law, the two truths have
the same distribution of $k$-mer spectra, so a spectrum-only estimator
returns the same rotation class on both, and at most one is correct. ∎

**Remark 4.1.** The two block truths have different pair data (the cyclic
distances between $B,C,D$ differ), so Theorem B is an obstruction to the
spectrum route, not to pair-based or full-read methods. It also shows that
no fixed $k$ can be substituted for the order-$\le9$ *all-offset* data used
in the uniqueness theorem of the yardstick note. Rigidity is not merely
the absence of long runs: $A^{L-1}C$ is $9$-mer rigid for $L=10,\dots,15$
(finite check), while the three-excursion block word at $L=30$ is not.

## 5. Pair data and the exact failure points of linear time

### 5.1 Fixed-placement pair statistics: $O(nL)$ time, $L^2$ samples

For $d\in\mathbf Z_L$, $a,b\in\Sigma$, and one read $Y$, put
$X_{d,a,b}(Y)=M(a,Y_0)M(b,Y_d)$. Given latent start $R$,
$Y_0=S_R$, $Y_d=S_{R+d}$, so by shift invariance

$$
\mathbf E X_{d,a,b}=\frac1L\sum_x\mathbf 1[S_x=a]\mathbf 1[S_{x+d}=b]=\frac{Q_d(a,b)}L.
$$

With $q_{cu}=\sum_yK(u,y)M(c,y)^2$ (exact values $q_{cc}=3307/3136$,
$q_{cu}=59/3136$ for $u\ne c$), and clean letters $u,v$ at the two queried
positions,

$$
\operatorname{Var}X_{d,a,b}=q_{au}q_{bv}-\mathbf 1[u=a]\mathbf 1[v=b].
$$

Every case is strictly positive; for example at the all-$A$ truth and
$(a,b)=(A,A)$ it is $1101753/9834496>0.11$.

Averaging $n$ reads and multiplying by $L$ estimates $Q_d(a,b)$ within
$1/2$ with probability $\ge1-\delta$ simultaneously for all $16L$ pairs if
each query is run at Hoeffding deviation $1/(2L)$ and failure
$2^{-(t+5)}$: since $|X|\le\alpha^2$,

$$
n\ \ge\ 8\alpha^4L^2\bigl(t+\log_2(32L)\bigr)
$$

suffices. The work is $16L$ statistics $\times$ $n$ reads $\times$ $O(1)$
$=O(nL)$ word operations. So exact pair data is obtainable in $O(nL)$ time,
but at $O(L^2(t+\log L))$ reads rather than the sharp $O(L(t+\ln L))$.

At the sharp count $n=14000L(t+\ln L)$, the standard error on $Q_d$ is
$L\sqrt{\operatorname{Var}/n}$, of order $\sqrt{L/(t+\ln L)}$: for the
all-$A$ truth and the $(A,A)$ statistic at $L=10^6$ its square is
$2.001\ldots>1/4$ (exact rational check in the verifier). Thus the
fixed-placement route cannot meet the $1/2$ rounding tolerance at the sharp
sample count for large $L$. This is a statement about the statistic, not a
minimax lower bound against other algorithms.

### 5.2 The sharp-rate pair front end is all-lag correlation

The sharp-rate statistic is instead
$T_{d,c}(Y)=\frac1L\sum_x\prod_iM(c_i,Y_{x+t_i})$ with the sum over all $x$;
its variance is $O(1/L)$ rather than $O(1)$, which is what makes
$n=O(L(t+\ln L))$ enough. For pair data ($r=2$) one needs, for each $d$, the
cyclic correlation $\sum_x\mathbf 1[Y_x=a]\mathbf 1[Y_{x+d}=b]$; all $d$
together are the $16$ length-$L$ cyclic cross-correlations of the four letter
indicator sequences.

- Direct evaluation: $O(L^2)$ per read, $O(nL^2)$ total.
- FFT: $O(L\log L)$ per read, $O(nL\log L)$ total (the audited pair step of
  [pair-class-decoder-506.md](pair-class-decoder-506.md)).
- $O(L)$ per read is not known. It would follow from an $O(L)$-time length-$L$
  convolution, which is the standard open word-RAM convolution problem. We
  state this as a **conditional obstruction**: under the standard conjecture
  that length-$L$ convolution has no $O(L)$ word-RAM algorithm, the
  all-lag pair step cannot run in $O(nL)$ time. This is a conjecture, not a
  proved lower bound; the note does not claim one.

### 5.3 Inversion from exact order-$\le9$ moments

Suppose all order-$\le9$ one-hot counts are exact. The yardstick uniqueness
proof is non-constructive. The natural inversion costs are:

- Each individual zero-sum Fourier product is
  $I(a_1,\dots,a_r)=\sum_{t_2,\dots,t_r}D_r(0,t_2,\dots,t_r)\omega^{\sum_{\ell\ge2}a_\ell t_\ell}$,
  a sum of $L^{r-1}$ moment entries. For triples ($r=3$): $L^2$ per product;
  a spanning set of $O(L)$ products (enough to connect the phase graph) costs
  $O(L^3)$, and all $L^2$ products cost $O(L^4)$.
- The yardstick uniqueness proof uses products of length up to $9$ (unit
  representations and cocycles). Extracting one order-$9$ product costs
  $L^8$ naively; there are $\Omega(L)$ cocycle products (at least one per
  divisor step, $\sigma(L)$ in total), so even the product extraction alone
  costs $\Omega(L^9)$ by this route.
- Sequential letter-by-letter reconstruction makes $L$ decisions, each
  requiring at least one fresh moment query over all reads: $O(nL)$ per
  decision, $O(nL^2)=O(L^3(t+\ln L))$ total.
- Pair-class listing (the audited backtracking lister) costs $O(VL)$ for $V$
  visited nodes, and no polynomial bound on $V$ is known; the integral-phase
  subfamily has the proved bound $2^{\tau(L)}L^{\tau(L)/2}$ but non-integral
  phases occur already at $L=7$ (audit's §6, item 1).

No $O(nL)$ inversion is proved. The only $O(L)$ inversion proved here is the
Eulerian realization of §3.2 on the rigid subclass.

### 5.4 Summary of the failure points

| Route | Cost | Status |
|---|---|---|
| $k$-mer spectrum + Euler, rigid subclass | $O(nL)$ | **proved** (Theorem A) |
| all primitive truths, $L\le9$ | $O(nL)$ | **proved** (Theorem A) |
| fixed-placement pair counts | $O(nL)$ time, $O(L^2(t+\log L))$ reads | **proved** (§5.1) |
| x-summed pair counts (sharp $n$) | $O(nL\log L)$ | proved; $O(nL)$ conditional on no fast convolution |
| order-9 moment inversion | $O(L^3)$ triples spanning; $O(L^9)$ order-9 cocycle | open |
| pair-class listing | $O(VL)$, $V$ unbounded | open |

What an $O(nL)$ solution still needs: (a) an $O(L)$-time all-lag correlation
or a sharp-rate statistic that avoids it; (b) $O(L)$-time extraction of the
$O(L)$ Fourier products the uniqueness proof uses; (c) a provably
polynomial-size candidate list with $O(1)$ separating tests. Each is a
separate open obligation.

## 6. What is proved and what is not

| Claim | Epistemic status |
|---|---|
| The exact $k$-mer spectrum is estimable in $O(nL)$ time at $n=14000L(t+\ln L)$ | **proved** here from the audited (C) |
| All primitive truths with $L\le9$ decode in $O(nL)$ time | **proved** here |
| Rigid $9$-mer truths decode in $O(nL)$ time | **proved** here |
| No fixed-width $k$-mer spectrum determines every primitive truth | **proved** here (Theorem B) |
| Fixed-placement pair counts in $O(nL)$ time at $O(L^2(t+\log L))$ reads | **proved** here |
| The sharp pair front end needs $O(nL\log L)$ | known upper bound; $O(nL)$ impossibility is the standard convolution conjecture, **open** |
| $O(nL)$ decoder for every primitive truth | **open**; not claimed |

## 7. Finite verifier

`python3 docs/research/verify_506_s49_bldecode3.py` (standard library only).
It checks: the exact Bernstein constant $8C_B\le14000$; the query-count
inclusion $4^k\le9\cdot4^9L^8$; the separable integer inverse channel on
every basis pattern for $k=2,3,4$; the $L\le7$ full decoder over all
primitive DNA words; three $k=9$ rigid examples at $L=10,11,12$ by complete
Eulerian enumeration; the block obstruction for $k=1,\dots,9$ (including
$k=9$, $L=30$, where pair data do separate the pair); the fixed-placement
second moment and the squared standard error at $L=10^6$; and an end-to-end
noisy simulation with a fixed seed at $L=2,3,4$. Recorded output 2026-12-11:

```
[ok] Bernstein constants: 8*C_B=13296.36 <= 14000 (exact Fraction)
[ok] query count: 4^k <= 9*4^9*L^8 for L=2..39, k<=9
[ok] separable inverse channel: MT^tensor recovers 56^k*D exactly (k=2,3,4, all basis patterns)
[ok] L<=7 (k=L): the exact k-mer multiset is the rotation multiset and recovers [S] for all primitive DNA words
[ok] k=9 rigid examples L=10,11,12, and A^(L-1)C is rigid for L=10..15 (a long run alone is not an obstruction)
[ok] block family: for k=1..9, two primitive non-rotation truths share the cyclic k-mer spectrum (at k=9, L=30, their pair data differ)
[ok] fixed-placement pair statistic: one-coordinate second moment min=0.0188>0; at L=10^6,t=3 the sharp n gives Hoeffding exponent 0.0239<1
[ok] at L=10^6 the fixed-placement Q estimate has squared standard error 2.001 > 1/4 exactly (Var(A,A)=0.1120)
[ok] end-to-end noisy simulation L=2,3,4 at n=14000L(t+lnL): rounded counts recover [S] (fixed seed)
OK: all bldecode3 checks passed
```

The computations are evidence for the finite instances only; the all-parameter
statements are the proofs above.

## 8. Limitations

- No $O(nL)$ decoder for every primitive truth is proved. The rigid
  subclass is a promise on the truth, not tested by the estimator.
- The $L\le9$ theorem, while uniform in $\delta$ and complete for those
  lengths, is a constant-size regime only.
- Theorem B obstructs spectrum-only methods, not pair-based or full-read
  methods; pair data themselves are still estimated at $O(nL\log L)$ in the
  sharp regime.
- The convolution statement in §5.2 is a conditional obstruction under a
  standard conjecture, not a theorem. No general lower bound is claimed.
- No length selector, no $B>L$ statement, no milestone completion, no Lean,
  no minimax theorem beyond the imported yardstick.

## 9. Ledger

- **Question.** For the $B=L$ branch of #506 at exactly $5\%$ noise, is
  there an estimator using $n=O(L(t+\log L))$ reads and worst-case $O(nL)$
  word-RAM time that returns every primitive length-$L$ truth up to rotation,
  uniformly in $L\ge2$ and $0<\delta\le1/8$?
- **Result.** Not settled. Proved: an $O(nL)$ decoder for $k$-mer-rigid
  truths, which is all truths for $L\le9$, at
  $n=\lceil14000L(t+\ln L)\rceil$ (Theorem A); a fixed-width-spectrum
  obstruction for every $k$ (Theorem B); exact pair data in $O(nL)$ time at
  $O(L^2(t+\log L))$ reads (Proposition C); and the precise remaining gaps
  (all-lag correlation, Fourier-product extraction, candidate listing).
- **Epistemic class.** Analytical research note with exact finite
  verification. Theorems A1, A2, B and §5.1 are proved by hand; the yardstick
  count (C) and the audited decoder facts are imported with their labels; the
  convolution obstruction is a labelled conjecture.
- **Assumptions.** Exactly $\varepsilon=1/20$ symmetric substitution;
  primitive circular truth; $h=L$ ($B=L$ branch); common read length $L$;
  $n$ iid uniform-start oriented single-strand reads; word-RAM with
  $\Omega(\log n)$-bit words.
- **Evidence.** Proofs in §§2–5; `verify_506_s49_bldecode3.py` output in §7
  (exact channel transform, exhaustive small-word decoding, complete Eulerian
  enumeration for rigid examples, block obstruction through $k=9$, exact
  variance arithmetic, seeded noisy simulation).
- **Failed approaches.** The fixed-$k$ spectrum route fails at every fixed
  $k$ (Theorem B). The fixed-placement pair route fails to reach the sharp
  sample count by a factor $L$ (§5.1). Extracting individual Fourier products
  from the order-9 moment deck costs $L^{r-1}$ each, and sequential
  reconstruction multiplies query cost by $L$ (§5.3).
- **Recommended next packet.** Either (i) find an $O(L)$-time all-lag
  correlation algorithm, or prove a word-RAM lower bound for it under an
  explicit model; or (ii) develop a poly-size candidate list from pair data
  with $O(1)$ separating order-$\le4$ tests, which would give
  $O(nL\log L)$ unconditionally and $O(nL)$ if the pair front end is also
  resolved; or (iii) extend rigidity by combining the $9$-mer spectrum with
  $O(1)$ gapped moments and characterize the combined class exactly.
- **Branch and commit.** `research/506-s49-bldecode3-20261211`; the commit
  containing this note and `verify_506_s49_bldecode3.py` is shown by
  `git log -1` on the branch.
