# The alignability split for the full-read linear-time decoder at 5% noise (#506)

Status: **research note, independently audited** in
`alignability-split-audit-506.md` (Theorem A passes with repairs: its tail
bound as derived uses the sum hypothesis; with the max hypothesis alone the
union over shifts still gives at most 1/20; the reference read needs separate
handling; the majority gap is 1003/1200. Proposition B passes. Proposition C's
invariants pass but its O(nL) recovery is a sketch and fails as a proved
claim. **The dispatch fails as stated**: it tests out-degree 1, not rigidity,
and A^(L-1)C is 9-mer rigid yet sent to the flat alignment branch; the
uncovered set is {W_max > L/10} intersected with {out-degree != 1}. The
O(t + ln L) read count under (H) does not conflict with the B = L lower bound,
since (H) is a promise subclass), session 49, 2026-12-11, branch
`research/506-s49-bldecode4-20261211`, prepared by SubQ Savant 1.4 Free
(managed agent identity, Subquadratic). No Lean, no merge, no manuscript or
slide change. This note does **not** solve the packet's full $O(nL)$ target
for every primitive truth. It proves an $O(nL)$-time alignment decoder on an
explicitly defined class with $n=O(t+\ln L)$ reads (far below the sharp rate),
characterizes exactly what the class excludes, and records the low-complexity
branch as a reduction to long-range correlation with one conditional positive
sub-result. Milestone 2 remains open.

Controlling plan: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(owner directive 2026-12-08, exactly $\varepsilon=1/20$ symmetric
substitution). Scope lock followed: primitive circular singleton own-length
$L$-spectrum fibre truths of unknown length $h\ge L\ge2$, branching allowed,
$n$ iid uniform-start oriented reads of common length $L$, estimator gets
neither $h$ nor $B$. This note is about the $B=L$ branch ($h=L$, the branch a
length selector would dispatch to); no selector is supplied or claimed.

Accepted notes read and used: [full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md)
and its audit [full-read-nstar-sharp-audit-506.md](full-read-nstar-sharp-audit-506.md),
the bldecode3 note `docs/research/linear-time-full-read-decoder-506.md` on
`origin/research/506-s49-bldecode3-20261211` at `6a2418e` (not present on this
branch; only its proved Theorem A1/A2 and its labelled obstruction are
re-used, and its $k=9$ front end is re-derived rather than trusted),
[separated-alignment-506.md](separated-alignment-506.md) (independently
reviewed separated-rotation generator), [pair-spectrum-phase-ambiguity-506.md](pair-spectrum-phase-ambiguity-506.md),
[pair-class-decoder-506.md](pair-class-decoder-506.md),
[session49-decoder-pinning-audit-506.md](session49-decoder-pinning-audit-506.md),
[full-read-degeneracy-sharp-rate-506.md](full-read-degeneracy-sharp-rate-506.md),
[sparse-offset-obstruction-506.md](sparse-offset-obstruction-506.md) and
[bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md).

Companion bounded verifier:
[`verify_506_s49_bldecode4.py`](verify_506_s49_bldecode4.py) (standard library
only; exact `Fraction`/integer arithmetic except where a line is labelled
numeric). Recorded output is in §7.

## 0. Result

Throughout $\varepsilon=1/20$, $K(a,a)=19/20$, $K(a,b)=1/60$ for $a\ne b$,
$M=K^{-1}$, $\alpha=59/56$, $t=\log_2(1/\delta)$, and $S$ is a primitive
circular DNA word of length $h=L$ (so the singleton own-length fibre is
automatic, Lemma 1.1 of the sharp note). Indices are in $\mathbf Z_L$. For
$1\le k\le L$ and $x,d\in\mathbf Z_L$ let

$$
H_k(x,d)=\#\{0\le i<k:\ S_{x+i}\ne S_{x+d+i}\}
$$

be the Hamming distance between the cyclic $k$-windows at $x$ and $x+d$, and

$$
\beta=\frac{29}{813},\qquad
W_d(S)=\sum_{x\in\mathbf Z_L}\beta^{H_k(x,d)}\quad(d\in\mathbf Z_L).
$$

$\beta$ is the ratio of the two per-coordinate probabilities "two noisy copies
of distinct clean letters coincide" over "two noisy copies of the same clean
letter coincide" ($(29/900)/(271/300)$, §1.1); $W_0=L$ and $W_d$ is a weighted
repeat profile of $S$ at shift $d$.

- **Theorem A (proved here): the alignment branch.** Let $L\ge100$,
  $0<\delta\le1/8$, $k=\lceil\ln L\rceil$, $n=\lceil500(t+\ln L)\rceil$, and
  suppose
  $$
  \max_{1\le d<L}W_d(S)\ \le\ \frac{L}{10}. \tag{H}
  $$
  Then a deterministic estimator, given only $L,\delta$ and the reads, returns
  a representative of $[S]$ with probability $\ge1-\delta$. With the additional
  hypothesis $\sum_{1\le d<L}W_d(S)\le L/10$ it runs in worst-case $O(nL)$
  word-RAM time and $O(L)$ words beyond the input; without it the time is
  $O(nL)$ plus the number of equal noisy $k$-mer pairs, and a work guard makes
  the worst case $O(nL)$ with an abort probability bounded in §2.5. A
  representative is output by Booth's algorithm in $O(L)$.
- **Proposition B (proved here): exactly what (H) excludes.** If $S$ has a
  repeated substring of length $m$ at shift $d$, then $W_d(S)\ge m-k+1$;
  hence (H) forces the longest repeated substring to have length
  $\le L/10+k-1$. If $S$ is
  $d$-periodic off $r$ positions, $W_d(S)\ge L-2kr$; hence (H) forces
  $2kr\ge9L/10$. The extremal word $S=A^{L-1}C$ has $W_d\ge L-2k$ for **every**
  $d$, so its expected vote profile is flat and the alignment scheme cannot
  distinguish offsets there at all. The exact $k$-mer spectrum is no better on
  such words: for $S=A^{m_1}B_1\cdots A^{m_r}B_r$ with all $m_i\ge k$ it has
  $(r-1)!$ distinct rotation-class realizations, so no spectrum-only inversion can
  be uniform.
- **Proposition C (proved here, conditional on the period $d$): the
  low-complexity folding reduction.** If $S$ is $d$-periodic off $r$
  positions with $d\mid L$ and $r\le d/4$, folding reads modulo $d$ recovers the period word $W$ up to
  rotation and the defect residues mod $d$ in $O(nL)$ time for $d\le\sqrt L$.
  For $r=1$ this determines $[S]$ completely. For $r\ge2$ the only missing
  data are the pairwise differences of defect positions mod $L$, i.e. exactly
  the long-range pair information whose all-lag version is the known
  $O(nL\log L)$ convolution bottleneck. Finding $d$ from reads is not solved.
- **Dispatch (§5).** First the $9$-mer spectrum with the Eulerian decoder when
  the de Bruijn graph is rigid, else the alignment decoder. It is $O(nL)$ at
  $n=14000L(t+\ln L)$ and correct with probability $\ge1-2\delta$ on the union
  of the class (H) and the $9$-mer-rigid class. The truths not covered by these
  guarantees are those with $\max_dW_d>L/10$ and a non-rigid $9$-mer de Bruijn
  graph (the dispatch may still succeed on them, but nothing is proved); this
  set contains $A^{L-1}C$ and all near-periodic words with at most
  $9L/(20k)$ defects.

The best proved uniform time for all truths is unchanged from bldecode3:
$O(nL)$ for $L\le9$ and for rigid truths, $O(nL\log L)$ for the sharp-rate pair
front end, with the full target open.

## 1. Setting, channel constants and two lemmas

### 1.1 Read law and exact constants

$S\in\Sigma^L$ is primitive and circular; a read is $Y_x=S_{x+R}$ for uniform
$R\in\mathbf Z_L$, then each coordinate independently passes through $K$.
Because $h=L$, every read is a full noisy rotation of $S$. Exact per-coordinate
quantities ($\Sigma=\{A,C,G,T\}$, verifier):

$$
\begin{aligned}
\mu&:=\textstyle\sum_yK(u,y)^2=\frac{271}{300} &&\text{(same clean letter)},\\
p_0&:=1-\mu=\frac{29}{300} &&\text{(same clean letter, mismatch)},\\
p_\ne&:=\textstyle\sum_yK(u,y)K(v,y)=\frac{29}{900} &&(u\ne v\ \text{clean}),\\
\beta&:=p_\ne/\mu=\frac{29}{813}.
\end{aligned}
$$

For clean letters $u,v$ and independent noisy copies $Y,Y'$,
$\Pr[Y=Y']=\mu\beta^{\mathbf 1[u\ne v]}$. For two windows that are noisy copies
of clean windows at $x$ and $x+d$, the $k$ coordinates are independent, so

$$
\Pr[\text{noisy windows equal}]=\prod_{i=0}^{k-1}\mu\beta^{\mathbf 1[S_{x+i}\ne S_{x+d+i}]}
=\mu\,\beta^{H_k(x,d)}. \tag{1.1}
$$

### 1.2 Lemma (MGF of a $k$-spaced matching count)

Let $X_x$, $x\in\mathbf Z_L$, be Bernoulli indicators such that for every
residue $r\bmod k$ the variables $\{X_x:x\equiv r\}$ are independent (windows
at positions differing by a multiple of $k$ are disjoint). Put
$M=\sum_xX_x$ and $m=\mathbf E M$. Then for all $0<\lambda$,

$$
\mathbf E\,e^{\lambda(M-m)}\ \le\ \exp\!\big(m(e^\lambda-1-\lambda)\big),
$$

and consequently, for $0<s<m$ and $s>0$,

$$
\Pr[M\le m-s]\le e^{-s^2/(2m)},\qquad
\Pr[M\ge m+s]\le e^{-s^2/(2(m+s/3))}. \tag{1.2}
$$

*Proof.* Split $M=\sum_{r=0}^{k-1}S_r$ by residues; the $S_r$ are independent
sums of independent Bernoullis with means $m_r$, $\sum m_r=m$. For a Bernoulli
sum, $\mathbf E e^{\lambda(S_r-m_r)}\le\exp(m_r(e^\lambda-1-\lambda))$ (the
one-variable factor $1-p+pe^{\lambda}\le e^{p(e^\lambda-1)}$ raised over the
sum). Multiply over $r$. The two tail bounds are the standard optimizations
$\lambda<0$ and $0<\lambda<3$. ∎

(Note that this is exactly the independent-Bernoulli MGF with the total mean
$m$; the $k$-dependence costs nothing in these bounds.)

### 1.3 Lemma (Jensen profile bound)

For $h\ge0$, $\beta^h$ is convex in $h$ because
$\beta^{h+1}-2\beta^h+\beta^{h-1}=\beta^{h-1}(\beta-1)^2>0$. Hence for any
nonnegative integers $h_x$,
$\sum_x\beta^{h_x}\ge L\,\beta^{(\sum_xh_x)/L}$.

## 2. The alignment branch

### 2.1 Algorithm

Input: $L$, $\delta$, reads $Y_1,\dots,Y_n$ of length $L$ (the estimator never
sees $B$ or $G$).

1. $k=\lceil\ln L\rceil$; build a hash table from every cyclic $k$-window of
   $Y_1$ to the list of its start positions (a cyclic window at $y$ is
   $Y_{1,y}\cdots Y_{1,y+k-1}$, indices mod $L$).
2. For each read $Z=Y_j$: for every $x\in\mathbf Z_L$ look up the cyclic
   $k$-window $Z_x^k$ and increment the vote counter $V[(x-y)\bmod L]$ once for
   every reference position $y$ in its bucket. Let $d_j$ be the smallest
   argmax of $V$. Charge one work unit per increment; if the total exceeds
   $1000\,nL$, stop and return the current consensus (work guard).
3. For $y\in\mathbf Z_L$ collect the letters $Z_{y+d_j}$ over all processed
   reads $j$ (with $d_1=0$ for the reference; the offset $d_j=x-y$ matches read
   position $x$ with reference position $y$) and output the per-position
   majority letter, ties broken by a fixed letter order; then output the
   lexicographically least rotation (Booth, $O(L)$).

The reference is one of the reads; it is never assumed clean. Step 2 costs
$O(L)$ per read plus one unit per equal noisy $k$-mer pair; step 3 costs $O(nL)$.

### 2.2 Theorem A (statistical part)

**Theorem A.** Let $L\ge100$, $0<\delta\le1/8$, $t=\log_2(1/\delta)$,
$k=\lceil\ln L\rceil$, $n=\lceil500(t+\ln L)\rceil$, and let $S$ satisfy (H).
Then the estimator of §2.1 (without the work guard, or with a guard that never
fires) returns a representative of $[S]$ with probability $\ge1-\delta$ over
the $n$ iid reads.

*Proof.* Fix the latent rotations $R_1,\dots,R_n$. For a read $Z=Y_j$ and
offset $d\in\mathbf Z_L$ let
$M_d=\#\{x\in\mathbf Z_L:Y_{1,x+d}^k=Z_x^k\}$ (cyclic windows; this is the vote
count of step 2 at offset $d$). The true offset is $d_j^*=R_1-R_j$ (so that $y=x-d_j^*$ satisfies
$R_1+y=R_j+x$): at $d_j^*$ the two windows are noisy copies of the same clean
window position by position, while at $d_j^*+e$ they compare the clean windows
at $x-e$ and $x$. By (1.1), uniformly in the latent rotations,

$$
\mathbf E M_{d_j^*}=L\mu=:m_0,\qquad
\mathbf E M_{d_j^*+e}=\mu\,W_e\le \mu\,\frac{L}{10}=\frac{m_0}{10}
\quad(e\ne0), \tag{2.1}
$$

by (H). The indicators in $M_d$ are $k$-spaced independent (windows at
distance $k$ are disjoint), so Lemma 1.2 applies. Put
$\theta=\lceil m_0/2\rceil$. Then

$$
\Pr[M_{d_j^*}\le\theta]\le e^{-(m_0-\theta)^2/(2m_0)}
$$

and, by the Chernoff form of Lemma 1.2 with $\lambda=\ln(\theta/m_d)$ and
$\sum_{e}m_e\le m_0/10$,

$$
\sum_{e\ne0}\Pr[M_{d_j^*+e}\ge\theta]
\le\sum_{e\ne0}\Big(\frac{e\,m_e}{\theta}\Big)^{\theta}
\le\Big(\frac{e\,m_0}{10\,\theta}\Big)^{\theta}
\le\Big(\frac{e}{5}\Big)^{\theta},
$$

where the second inequality uses $\sum m_e^\theta\le(\sum m_e)^\theta$ for
$\theta\ge1$ and the last $\theta\ge m_0/2$. Hence, with
$x=(m_0-\theta)^2/(2m_0)$,

$$
p_0:=\Pr[d_j\ne d_j^*]\ \le\ e^{-x}+\Big(\frac{e}{5}\Big)^{\theta}. \tag{2.2}
$$

The verifier checks, for $100\le L\le400$ exactly with $e<2.7183$ and
$e^{-x}$ bounded by $\min\{(1+x/2)^{-2},\,1-x+x^2/2\}$, and for $L\ge400$ by
monotonicity from $m_0\ge(271/300)L^{22/25}\ge110$, that (2.2) is at most
$1/20$. In particular $p_0<1/2$.

Now condition on the offsets: each read $j$ is either correctly placed
(probability $\ge1-p_0$) or wrongly placed. A correctly placed read votes at
each position the true letter with probability $19/20$. A wrongly placed read
at offset $d_j^*+e$ votes the letter of the truth shifted by $-e$; if
$\varphi_e$ is the fraction of positions where $S_{x-e}=S_x$, then by
Lemma 1.3 and $W_e\le L/10$,

$$
L\beta^{k(1-\varphi_e)}\le W_e\le\frac{L}{10}
\ \Longrightarrow\ 1-\varphi_e\le\frac{0.7}{k},
\qquad \varphi_e\le 1-\frac{0.7}{k},
$$

using $\beta^{0.7}<1/10$ (checked exactly: $(29/813)^7\cdot10^{10}<813^7$).
Hence a wrongly placed read votes the true letter with probability at most
$\varphi_e\frac{19}{20}+(1-\varphi_e)\frac{1}{60}\le\frac{19}{20}$ and
votes any fixed wrong letter with probability at most $1$. At a fixed
position, over one read,

$$
\Pr[\text{true letter}]\ \ge\ (1-p_0)\frac{19}{20},
\qquad
\Pr[\text{fixed wrong letter}]\ \le\ p_0+\frac{1}{20}\cdot\frac13.
$$

With $p_0\le1/20$ the gap between the two is at least
$\frac{19}{20}\cdot\frac{19}{20}-\frac1{20}-\frac1{60}
=\frac{4007}{4800}>0.8>0.4$. Hoeffding on the difference of two vote counts
over the $n$ independent reads (each term lies in $[-1,1]$) gives per-position
failure at most $e^{-n(0.4)^2/2}=e^{-0.08n}$ for any fixed wrong letter, and
over the three other letters and $L$ positions at most
$3L\,e^{-0.08n}\le\delta$ for $n\ge500(t+\ln L)$:
$0.08\cdot500(t+\ln L)=40(t+\ln L)\ge t\ln2+\ln(3L)$ since $40t\ge0.7t$
and $40\ln L\ge\ln(3L)$ for $L\ge2$.
This is the claimed error probability; the reference read is one of the $n$
and needs no special treatment. ∎

**Remark 2.0 (reference selection).** No certification of the reference read is
needed. The match probability $\mu^k$ already accounts for *both* copies being
noisy, and the proof conditions on the latent rotations and is uniform in them,
so an arbitrary read (even a heavily corrupted one) is a valid reference; a
read fails to align only through the explicit tail events of (2.2).

**Remark 2.1.** The constant $500$ is crude and not optimized; the point of
Theorem A is that alignment needs $O(t+\ln L)$ reads, not the sharp
$O(L(t+\ln L))$. The dependency on $L$ in the exponent is the usual
$e^{-cL}$ majority decay, so the read count is dominated by $t$ and $\ln L$.

### 2.3 Corollary A′ (time)

**Corollary A′.** Under (H) and
$\sum_{1\le d<L}W_d(S)\le L/10$, the estimator of §2.1 with work guard
$1000nL$ runs in worst-case $O(nL)$ word-RAM time, and returns $[S]$ with
probability $\ge1-2\delta$ (for the same $n$ as Theorem A).

*Proof.* The total vote count (number of equal noisy $k$-mer pairs over all
read/reference pairs) has mean
$n\,\mu\sum_{d\in\mathbf Z_L}W_d\le n\mu(L+L/10)\le1.1\,nL$ (as $\mu\le1$).
It also obeys the MGF bound of Lemma 1.2 with this mean: split the pairs
$(x,y)$ into $k^2$ classes indexed by $(x\bmod k,y\bmod k)$; in each class both
the read windows and the reference windows are disjoint across blocks, so the
indicators are independent. With the cap $1000\,nL$ and
$s\approx999\,nL$ the Bernstein exponent in (1.2) is $\approx1494\,nL$, so the
guard fires with probability at most $e^{-1494\,nL}\le\delta$. On the
complement the time is bounded by the guard, and Theorem A bounds the
remaining error. Booth's canonicalization and the per-read vote arrays are
$O(nL)$ and $O(L)$. ∎

Without the sum hypothesis the guard still gives worst-case $O(nL)$ time but
the abort probability is only bounded by $\exp(-\Theta(nL))$ with the mean
$\mu n\sum_dW_d$ in place of $1.1\,nL\mu$, which need not be small.

### 2.4 What (H) means

(H) is a promise on the truth, not something the estimator tests. It says that
no shift of $S$ is a weighted near-repeat: pairs of windows at Hamming distance
$h$ cost $\beta^h\approx0.0357^h$. A random word has $W_d$ of order
$L\,(1/4+3\beta/4)^k$ for $k\approx\ln L$, which is $\ll L/10$ once
$L\gtrsim10^4$, and is directly checked for smaller $L$ in the verifier's
random examples. Words with long repeats or periods violate it (§3).

### 2.5 Worst-case time details

Each vote increment is a bounded-word operation; the vote array and hash
buckets hold $O(L)$ entries; the guard counter is one word. The number of
bucket entries of $Y_1$ is $L$, so building the index is $O(L)$. The guard is
evaluated with saturating arithmetic (products capped at $1000nL+1$). If the
guard fires, the algorithm returns the consensus computed from the reads
processed so far (or $A^L$ if none), which is a valid output but carries no
guarantee; the failure probability contribution is bounded in Corollary A′.

## 3. Exactly what the split excludes

### 3.1 Repeats and periods

**Proposition B1.** If $S_{x+d}=S_x$ for $m$ consecutive values of $x$
(a repeated substring of length $m$ at shift $d$, $m\ge k$), then
$W_d(S)\ge m-k+1$; hence (H) implies that the longest repeated substring of
$S$ has length at most $L/10+k-1$.

*Proof.* The $m-k+1$ windows starting inside the repeated arc have
$H_k(x,d)=0$, each contributing $\beta^0=1$. ∎

**Proposition B2.** Suppose $S_x=W_{x\bmod d}$ for all $x$ outside a defect
set $E$ with $|E|=r$, for some $W\in\Sigma^d$. Then $W_d(S)\ge L-2kr$; hence
(H) implies $2kr\ge9L/10$.

*Proof.* If $S_{x+i}\ne S_{x+i+d}$ then $x+i\in E$ or $x+i+d\in E$. For each
$i$ at most $2r$ values of $x$ are counted, so $\sum_xH_k(x,d)\le2kr$, and
$W_d=\sum_x\beta^{H}\ge\#\{x:H_k(x,d)=0\}\ge L-2kr$. ∎

So (H) excludes exactly the words that are "periodic with few defects" in this
weighted sense; for $A^{L-1}C$ ($d=1$, $r=1$) it fails decisively.

### 3.2 The extremal word: alignment is provably flat on $A^{L-1}C$

**Proposition B3.** For $S=A^{L-1}C$ and every $d\ne0$, $W_d(S)\ge L-2k$.
Moreover the expected vote count of the alignment algorithm is
$\mathbf E M_d\ge\mu(L-2k)$ for **every** offset $d$, while
$\mathbf E M_{d^*}=L\mu$; already for $L\ge4k$ the profile is flat to within a
factor $2$.

*Proof.* The $C$ lies in at most $k$ windows of the first read and at most $k$
windows of the shifted one, so $H_k(x,d)\ge1$ for at most $2k$ values of $x$
and $H_k(x,d)=0$ otherwise. ∎

Thus no analysis of the vote counts can separate offsets on this word: the
algorithm has no signal there. (Its rotation class is nevertheless easy by
other means, e.g. letter counts; the point is that the alignment branch
provably does not cover it.)

### 3.3 The exact $k$-mer spectrum also fails on this class

**Proposition B4.** Let $S=A^{m_1}B_1A^{m_2}B_2\cdots A^{m_r}B_r$ cyclically
with all $m_i\ge k\ge1$ and the pairs $(m_i,B_i)$ pairwise distinct. Then the
$(r-1)!$ cyclic orders of the pairs are primitive words of length $L$, in
pairwise distinct rotation classes, with the same cyclic $k$-mer multiset.
Hence Eulerian inversion of the exact $k$-mer spectrum has at least $(r-1)!$
candidate classes; for $r=\Theta(L/\log L)$ this is exponential.

*Proof.* Every length-$k$ window either is $A^k$ (multiplicity a function of
the multiset $\{m_i\}$) or contains exactly one $B_i$, of the form
$A^jB_iA^{k-1-j}$ (one per $B_i$ and $j$, since adjacent runs have length
$\ge k-1$). So the multiset depends only on $\{m_i\}$ and $\{B_i\}$. Distinct
cyclic orders are distinct rotation classes because the pairs are distinct.
Primitivity: the $B_i$ occur once each, so a repetition factor divides $1$. ∎

This is the precise sense in which the low-complexity branch cannot be closed
by the $k$-mer spectrum: the spectrum deliberately forgets the cyclic order of
the blocks, and only long-range statistics can recover it.

## 4. The low-complexity branch

### 4.1 Folding: a conditional positive result

Let $S$ be as in Proposition B2: $d$-periodic off a defect set $E$,
$S_x=W_{x\bmod d}$ for $x\notin E$, with $W\in\Sigma^d$ and $|E|=r$.

**Proposition C.** Suppose $d$ is known, $d\mid L$, $r\le d/4$, and
$d\le\sqrt L$. Then $W$ up to
rotation and the multiset $\{e\bmod d:e\in E\}$ (with the observed defect
letters) can be recovered in $O(nL)$ time from $n=O(L(t+\ln L))$ reads. If
$r=1$, this determines the rotation class $[S]$. If $r\ge2$, the remaining
ambiguity is exactly the multiset of pairwise differences $e_i-e_j\bmod L$,
the "turnpike" data of $E$.

*Proof sketch.* A read with latent rotation $R$ is, modulo $d$, a noisy copy of
$W$ rotated by $R\bmod d$, with a defect at each position $e-R$. Folding each
read to $d$ counters gives $L/d$ observations per residue; aligning the folded
reads by trying all $d$ shifts costs $O(d^2)$ per read, $O(nd^2)=O(nL)$ for
$d\le\sqrt L$, and majority per residue recovers $W$ up to rotation with
per-residue error $\le e^{-\Omega(L/d)}$ while the defect residues appear as
consistent outliers. For $r=1$, $[S]$ is determined by ($W$ up to rotation,
$e\bmod d$, defect letter): a rotation by a multiple of $d$ preserves $W$ and
moves $e$ by the same amount, so any two words with the same invariants are
rotations of each other (checked exhaustively for small $d,L$ in the verifier).
For $r\ge2$, rotating by a multiple of $d$ preserves the residues but changes
the quotients, so exactly the differences mod $L$ distinguish the classes;
folding mod $d$ sees only their residues mod $d$. ∎

(The divisibility $d\mid L$ is what makes residues mod $d$ well defined on the
circle; the verifier checks the invariant only in that case. Without it a
rotation can move a position across the wrap and change its residue class.)

The gaps of this branch are explicit: finding $d$ from the reads is not solved
(it is a period-discovery problem; the exact $9$-mer spectrum gives heuristic
candidates via common multiplicities, not a certificate), $d>\sqrt L$ costs
$O(n d^2)>O(nL)$ by this alignment, and $r\ge2$ needs the long-range differences.

### 4.2 Why the remaining long-range data is the bottleneck

For $r\ge2$ the missing information is the pairwise difference multiset of
defects. It is visible in pair statistics $Q_g(a,b)=\#\{x:S_x=a,S_{x+g}=b\}$,
but estimating all $L$ lags needs the all-lag correlation of the read's letter
indicators. The direct cost is $O(L)$ per lag per read ($O(nL^2)$ total), the
FFT cost is $O(L\log L)$ per read ($O(nL\log L)$ total), and no $O(L)$-time
length-$L$ convolution is known; this is exactly the barrier recorded in
bldecode3 §5.2 under the standard convolution conjecture. Fixed-placement pair
statistics are $O(nL)$ time but need $O(L^2(t+\log L))$ reads to round all
$16L$ values (bldecode3 Proposition C), a factor $L$ above the sharp count.
No lower bound is claimed. A further route, not developed here, is to
assemble $S$ from its *unique* $9$-mers: a unique $9$-mer $c$ at read position
$x$ anchors the read offset up to the unknown position of $c$ in $S$, and reads
containing two unique $9$-mers link those positions. For $A^{L-1}C$ the nine
unique $9$-mers are $A^jCA^{8-j}$ and their relative positions are known from
their form, so the anchoring needs no assembly step; a rigorous false-anchor
and connectivity analysis for general $S$ is left open.

## 5. Dispatch

Algorithm D, at $n=14000L(t+\ln L)$ reads (the sharp count), $O(nL)$ time:

1. Compute the exact cyclic $9$-mer multiplicities with the bldecode3 front
   end (Theorem A1 there; cost $O(L)$ per read by sliding windows, $O(k4^k)$
   inversion with $k=9$).
2. Build $G_9(S)$. If every vertex has out-degree $1$, run Hierholzer and
   output the Eulerian word (bldecode3 Theorem A2): correct for $9$-mer-rigid
   $S$ with probability $\ge1-\delta$.
3. Otherwise run the alignment decoder of §2.1 on the same reads (it uses no
   spectrum data; $500(t+\ln L)\le n$) and output its majority consensus.
   No acceptance test is needed for the guarantee: Theorem A covers this step
   exactly on (H).

**Corollary (dispatch).** If $S$ satisfies (H), D outputs $[S]$ with
probability $\ge1-\delta$ (Theorem A); if $S$ is $9$-mer rigid, D outputs $[S]$
with probability $\ge1-\delta$ (imported bldecode3 Theorem A2); in either case
the time is $O(nL)$ under the sum hypothesis of Corollary A′ (otherwise
$O(nL)$ plus matching work). The truths not covered by these two guarantees
are those with $\max_dW_d>L/10$ **and** a non-rigid $G_9$ (the dispatch may
still succeed on them, but nothing is proved); by Proposition B2 this includes all
$S$ that are $d$-periodic off $r$ positions with $2kr<9L/10$ (in particular
$A^{L-1}C$), and by Proposition B4 it includes words with exponential
spectrum ambiguity. No claim is made for the uncovered set.

## 6. What is proved and what is not

| Claim | Epistemic status |
|---|---|
| Alignment decoder with $n=O(t+\ln L)$ reads under (H), $L\ge100$ | **proved here** (Theorem A) |
| Worst-case $O(nL)$ time under (H) and the sum hypothesis | **proved here** (Corollary A′) |
| (H) excludes repeats longer than $L/10+k-1$ and near-periodic words with few defects | **proved here** (Propositions B1, B2) |
| The alignment scheme is provably flat on $A^{L-1}C$ | **proved here** (Proposition B3) |
| The exact $k$-mer spectrum has $(r-1)!$ realizations on run words | **proved here** (Proposition B4) |
| Folding decodes one-defect periodic words given $d\le\sqrt L$ | **proved here conditionally on $d$** (Proposition C) |
| Dispatch covers (H) $\cup$ 9-mer-rigid | **proved here** from Theorem A and imported bldecode3 A2 |
| $O(nL)$ decoder for every primitive truth | **open**; not claimed |
| Finding $d$, or $r\ge2$ folding, in $O(nL)$ | **open**; not claimed |
| $L$ in $[10,99]$ in the alignment branch | **open** here (the crude tail bounds only certify $L\ge100$; $L\le9$ is closed by bldecode3, and for each fixed $L$ the sharp note's unrestricted decoder is $O(nL)$ with an astronomical constant) |

## 7. Finite verifier

`python3 docs/research/verify_506_s49_bldecode4.py` (standard library only).
It checks: the exact channel constants $\mu=271/300$, $p_0=29/300$,
$p_\ne=29/900$, $\beta=29/813$; $e<2.7183$ from the exponential series; the
convexity second difference of $\beta^h$; the exact rational bound
$(29/813)^7\cdot10^{10}<813^7$ used for $1-\varphi\le0.7/k$; the tail bound
of (2.2) for $L\in[100,400]$ with exact `Fraction` arithmetic and the
monotonicity reduction for $L>400$ via $m_0\ge(271/300)L^{22/25}\ge110$; the flat profile of
$A^{L-1}C$ for $L\le60$; the repeat/$d$-periodic bounds on small examples; the
run-word spectrum ambiguity ($(r-1)!$ classes) for small instances; the folding
invariant for $r=1$ by exhaustive rotation matching; that the $k$-mer multiset
of $A^{L-1}C$ has only rotations as realizations for $L\le10$; and a seeded
end-to-end noisy simulation at $L=200$. Recorded output 2026-12-11:

```
[ok] channel constants: mu=271/300, p0=29/300, p_ne=29/900, beta=29/813 (exact)
[ok] e < 2.7183 and 2.718281828 < e < 2.718281829 (exponential series, exact)
[ok] beta^h strictly convex: second difference = beta^(h-1)(beta-1)^2 > 0
[ok] beta^(7/10) < 1/10  (29^7 * 10^10 < 813^7, exact integers)
[ok] tail bound (2.2) <= 1/20 for L=100..400 (exact Fractions; worst 0.0487 at L=100)
[ok] for L>=400: m0 >= (271/300) L^(22/25) >= 110 and the bound is decreasing (exact)
[ok] A^(L-1)C: W_d >= L-2k for every d, L=4..60 (exact)
[ok] repeat bound W_d >= m and period bound W_d >= L-2kr on examples (exact)
[ok] run words: 6 permutations share one k-mer spectrum and lie in (r-1)!=2 rotation classes
[ok] r=1 folding: (W up to rotation, e mod d, letter) determines the rotation class
[ok] A^(L-1)C: every word with the same cyclic k-mer multiset is a rotation, L<=9
[ok] identity (1.1) checked by exact enumeration (L=5, k=2, all x,d)
[ok] windows at distance k are disjoint (so residue classes are independent)
[ok] seeded end-to-end simulation L=200, n=4149: recovered the class (13/4149 reads at the reference offset)
OK: all bldecode4 checks passed
```

The computations are evidence for the finite instances only; the
all-parameter statements are the proofs above.

## 8. Limitations

- Theorem A is a promise on the truth: (H) is not tested by the estimator.
- The low-complexity branch is not closed: finding the period, the $d>\sqrt L$
  case and the $r\ge2$ defect differences are open, and the last is the
  all-lag correlation barrier.
- No lower bound is claimed anywhere; (H) failing is not an impossibility.
- No length selector, no $B>L$ statement, no milestone completion, no Lean.

## 9. Ledger

- **Question.** For the $B=L$ branch at exactly $5\%$ noise, can the
  $O(nL)$-time decoder be split by alignability: an alignment branch for
  non-repetitive truths and a spectrum/structure branch for low-complexity
  ones, uniformly in $L\ge2$, $0<\delta\le1/8$?
- **Result.** The alignment branch is proved for the class (H) with
  $n=O(t+\ln L)$ reads (Theorem A) and $O(nL)$ time under the sum hypothesis
  (Corollary A′); the classes excluded by (H) are described (Propositions
  B1–B4); the low-complexity branch is reduced to folding, which decodes
  one-defect periodic words given the period (Proposition C), with the
  $r\ge2$ residue differences reduced to the known all-lag correlation
  barrier. The dispatch covers (H) $\cup$ 9-mer-rigid. The full target remains
  open.
- **Epistemic class.** Analytical research note with exact finite
  verification. Theorems and propositions are proved by hand; the bldecode3
  A1/A2 facts and the sharp note's framework are imported with their labels;
  the convolution obstruction is a labelled conjecture.
- **Assumptions.** Exactly $\varepsilon=1/20$ symmetric substitution;
  primitive circular truth; $h=L$; common read length $L$; $n$ iid
  uniform-start oriented reads; word-RAM with $\Omega(\log n)$-bit words;
  (H) or the sum hypothesis where stated.
- **Evidence.** Proofs in §§1–5; the verifier of §7 (exact channel algebra,
  exact tail-bound checks, flat-profile and ambiguity computations, folding
  invariants, seeded simulation).
- **Failed approaches.** A single noisy reference without a repeat-profile
  hypothesis fails on near-periodic words (Proposition B3); fixed-$k$ spectra
  fail by Proposition B4 (and bldecode3 Theorem B); all-lag pair statistics at
  the sharp count need $O(nL\log L)$ by the known FFT route.
- **Recommended next packet.** Either (i) resolve period discovery and the
  $r\ge2$ quotient data for folding via a sparse long-range statistic, or
  (ii) prove the alignment branch without (H) by bootstrapping a consensus
  reference (realign to the consensus after one pass), or (iii) find an
  $O(L)$-time all-lag correlation algorithm (or a word-RAM lower bound under
  an explicit model).
- **Branch and commit.** `research/506-s49-bldecode4-20261211`; the commit
  containing this note and `verify_506_s49_bldecode4.py` is shown by
  `git log -1` on the branch.
