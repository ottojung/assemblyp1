# Full-read dispatch at $B=L$: rigidity certificates, a certified non-alignability test, and the exact covered class (#506)

Status: **research note, independently audited** in
`full-read-dispatch-audit-506.md`: Theorem A (R1 implies rigidity) passes with
proof repairs; R1 strictly contains out-degree 1 and holds for `A^(L-1)C`
(`L >= 10`) and `A^(L-2)C^2` (checked range, extended to `L = 2000`); the
non-alignability test and its exponent pass; coverage of `R1 or (H)` passes
modulo the work-guard caveat and the `L < 100` qualification. **Failures:** the
block and run realization counts use `k_s = 9` instead of `k_a` (at `k_a` none
satisfy (H), so they route to the uncovered branch), and the near-periodic
summary overstates an audited draft. The alignment branch is correct on (H)
but not promise-sound and has no verifier, so this dispatch does not discharge
`X10'` of the promise composition. Earlier status: **research note, not
independently audited**, session 49, 2026-12-11,
branch `research/506-s49-bldisp-20261211`, prepared by SubQ Savant 1.4 Free
(managed agent identity, Subquadratic). No Lean, no merge, no manuscript or
slide change. This note repairs the dispatch failure recorded in
`alignability-split-audit-506.md` (the bldecode4 dispatch tested out-degree
$1$ instead of rigidity, with counterexample $A^{L-1}C$) and states exactly
which $B=L$ truths the current fast decoders cover. It does **not** solve
milestone 2 and does not claim an $O(nL)$ decoder for every truth.

Controlling plan: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(owner directive 2026-12-08, exactly $\varepsilon=1/20$ symmetric
substitution). Scope lock followed: primitive circular singleton own-length
$L$-spectrum fibre truths of unknown length $h\ge L\ge2$, branching allowed,
$n$ iid uniform-start oriented reads of common length $L$, estimator gets
neither $h$ nor $B$. This note is about the $B=L$ branch ($h=L$, so the
singleton fibre is automatic by Lemma 1.1 of
[full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md)); no length
selector is supplied or claimed.

Accepted notes read and used:
[linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md)
and its audit [linear-time-full-read-decoder-audit-506.md](linear-time-full-read-decoder-audit-506.md)
(the $O(nL)$ $9$-mer front end and the fixed-width-spectrum obstruction);
[alignability-split-full-read-506.md](alignability-split-full-read-506.md)
and its audit [alignability-split-audit-506.md](alignability-split-audit-506.md)
(alignment under (H); the failed dispatch; the flat profile of $A^{L-1}C$);
[full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md) and its audit
[full-read-nstar-sharp-audit-506.md](full-read-nstar-sharp-audit-506.md)
($10^{-8}L(t+\ln L)\le N^*(L,L)\le15000L(t+\ln L)$);
[middle-band-certified-audit-506.md](middle-band-certified-audit-506.md)
(Definition P). The near-periodic draft
`near-periodic-full-read-506.md` on
`origin/research/506-s49-bldecode5-20261211` at `65c9840` is read and
summarized in §7 but is **unverified** and is not used in any proved claim.

Companion bounded verifier:
[`verify_506_full_read_dispatch.py`](verify_506_full_read_dispatch.py)
(standard library only; exact `Fraction`/integer arithmetic except where a
line is labelled numeric). Recorded output is in §8.

## 0. Result

Throughout $\varepsilon=1/20$, $K(a,a)=19/20$, $K(a,b)=1/60$ for $a\ne b$,
$M=K^{-1}$, $\alpha=59/56$, $\mu=271/300$, $p_0=29/300$, $p_\ne=29/900$,
$\beta=p_\ne/\mu=29/813$, $\lambda^2=1-p_\ne-p_0=196/225$,
$t=\log_2(1/\delta)$, and $S$ is a primitive circular DNA word of length
$h=L\ge2$. Put

$$
k_s=\min(9,L)\quad(\text{spectrum width}),\qquad
k_a=\max(1,\lceil\ln L\rceil)\quad(\text{alignment width}).
$$

$D_c(S)$ is the cyclic $k_s$-mer multiplicity and $G(S)$ the de Bruijn
multigraph on $(k_s-1)$-mers. $S$ is **$k_s$-mer rigid** if every word with
the same cyclic $k_s$-mer multiset is a rotation of $S$. For
$d\in\mathbf Z_L$,

$$
H_{k_a}(x,d)=\#\{0\le i<k_a:S_{x+i}\ne S_{x+d+i}\},\qquad
W_d(S)=\sum_{x\in\mathbf Z_L}\beta^{H_{k_a}(x,d)},
\qquad D_d(S)=\#\{x:S_x\ne S_{x+d}\}.
$$

Hypothesis **(H)** is $\max_{1\le d<L}W_d(S)\le L/10$ (the alignment promise
of the audited bldecode4 note). The two structural certificates are

- **R0:** every vertex of $G(S)$ has out-degree $1$ (the bldecode4 condition);
- **R1:** every vertex of $G(S)$ has at most one **non-loop** out-edge.

- **Theorem A (R1 is a rigidity certificate; proved here, §3).** If $S$
  satisfies R1 then $S$ is $k_s$-mer rigid. R1 is decidable from the exact
  $k_s$-mer spectrum in $O(L)$ time. R1 strictly contains R0, and
  $A^{L-1}C$ satisfies R1 (and not R0) for every $L\ge10$; $A^{L-2}C^2$
  also satisfies R1 for $L=12,\dots,40$ (verifier). R1 is not necessary for
  rigidity ($AAAAACAC$ at $k_s=3$ is rigid but not R1).
- **Theorem B (dispatch and coverage; proved here, §6, from imported
  audited branches).** Let $u=t+2$ and
  $n=\lceil14000\,L\,(u+\ln L)\rceil$. There is a deterministic dispatch
  $D$ (it sees only $L,\delta$ and the reads) running in worst-case $O(nL)$
  word-RAM time such that:
  - if $S$ satisfies R1, $D$ routes $S$ to the Eulerian branch and
    returns $[S]$ with probability at least $1-2^{-u}$;
  - if $S$ satisfies (H) and $L\ge100$, $D$ routes $S$ to the alignment
    branch and returns $[S]$ with probability at least $1-4\cdot2^{-u}$,
    provided the alignment work guard does not abort (which costs another
    $2^{-u}$ under the sum hypothesis $\sum_{d\ne0}W_d\le L/10$; without it
    the worst-case time is still $O(nL)$ but the abort probability is not
    bounded by a constant).
  The class covered by the union of the guarantees is exactly
  $$
  \mathcal C_{\rm cov}(L)=\{S:S\text{ satisfies R1}\}\ \cup\ \{S:L\ge100,\ S\text{ satisfies (H)}\}
  $$
  (all primitive truths for $L\le9$, since then $k_s=L$ and $G(S)$ is a simple
  cycle, so R0 and R1 hold). The uncovered remainder of this proved union is
  $\mathcal C_{\rm un}(L)=\{S:S\text{ does not satisfy R1 and }\neg\text{(H)}\}$.
  It is nonempty (the block truth $A^9BA^9CA^9D$ at $L=30$ is not R1 and fails
  (H); $18$ of its $20$ spectral realizations satisfy (H)). The union is
  proper: $A^{L-1}C$ is R1 but fails (H). The bounded enumeration of
  Proposition D may certify additional rigid truths at runtime, but it does
  not enlarge this proved class.
- **Theorem C (the dispatch's statistical test; proved here, §5).** Fix a
  nonzero shift $g$ and put $h_g(Y)=\#\{x:Y_x\ne Y_{x+g}\}$ for a read $Y$.
  Then $\mathbf E h_g=p_0L+\lambda^2D_g(S)$. Averaging $n$ reads and testing
  the mean against $p_0L+\lambda^2L/(8k_a)$ decides
  "$D_g\le L/(8k_a)$" against "$D_g\ge L/(4k_a)$" with both error
  probabilities at most
  $\exp(-n\lambda^4/(32k_a^2))\le2^{-u}$, and in the small-$D_g$ case
  $W_g(S)\ge L\beta^{k_aD_g/L}\ge L\beta^{1/4}>L/10$, i.e. $\neg$(H) is
  certified.
- **Proposition D (bounded realization enumeration; proved here, §4 with a
  work guard).** From the exact spectrum one can enumerate rotation classes
  of realizations with a cap $K$, pruning by Hierholzer extendability. When
  it completes with one class it certifies rigidity; when it completes with
  $1<c\le K$ classes and all of them fail (H) it certifies $\neg$(H). It is
  run under a work guard of $O(nL)$, so it never breaks the time bound, but
  it is not needed for the coverage of Theorem B.

What is **not** proved here: an $O(nL)$ decoder for every primitive truth; an
unconditional $O(nL)$ alignment branch; a P-sound alignment branch; an exact
$O(nL)$ decision of rigidity for all spectra. The near-periodic folding branch
is unverified and is not counted in $\mathcal C_{\rm cov}$.

## 1. Setting, constants and the promise interface

### 1.1 Read law and channel constants

$S\in\Sigma^L$ is primitive and circular. A read is $Y_x=S_{x+R}$ for a
uniform $R\in\mathbf Z_L$, then each coordinate independently passes through
$K$. Because $h=L$, every read is a full noisy rotation of $S$. Exact
per-coordinate constants (all checked in the verifier):

$$
\mu=\sum_yK(u,y)^2=\frac{271}{300},\quad
p_0=1-\mu=\frac{29}{300},\quad
p_\ne=\sum_yK(u,y)K(v,y)=\frac{29}{900}\ (u\ne v),
$$

$$
\beta=\frac{p_\ne}{\mu}=\frac{29}{813},\qquad
\lambda^2=1-p_\ne-p_0=\frac{196}{225}=\Big(\frac{14}{15}\Big)^2 .
$$

For independent noisy copies $Y,Y'$ of clean letters $u,v$,
$\Pr[Y=Y']=\mu\beta^{\mathbf 1[u\ne v]}$; over a $k$-window this gives
$\Pr[\text{windows equal}]=\mu^k\beta^{H_k(x,d)}$ (bldecode4 identity (1.1),
audited).

For a read $Y$ and shift $g$,
$\mathbf E[\mathbf 1[Y_x\ne Y'_{x+g}]]=p_0+\lambda^2\mathbf 1[S_x\ne S_{x+g}]$,
so for $h_g(Y)=\#\{x:Y_x\ne Y_{x+g}\}$,

$$
\mathbf E h_g=p_0L+\lambda^2D_g(S). \tag{1.1}
$$

### 1.2 Rigidity and the two decoders

**Definition 1.1 (rigidity).** $S$ is $k$-mer rigid if every word $W$ with
$D_c(W)=D_c(S)$ for all $c\in\Sigma^k$ is a rotation of $S$. Since $h=L$, the
$L$-mer spectrum is always rigid, and for $L\le9$ the $9$-mer spectrum is the
$L$-mer spectrum.

**Branch E (Euler).** Input: the exact $k_s$-mer spectrum. Build $G(S)$ and
enumerate its Eulerian circuits. If there is exactly one rotation class, output
it. Correct on rigid truths (bldecode3 Theorem A2, audited; here the class is
extended by Theorem A).

**Branch A (alignment).** The bldecode4 estimator: index the cyclic
$k_a$-windows of one reference read, vote offsets over the other reads, take
the majority consensus and canonicalize by Booth. Correct on (H) with
$n\ge500(t+\ln L)$ reads and $L\ge100$ (Theorem A there, audited with the
repairs of its audit: the reference read is handled separately, the max form
of (H) needs the union over shifts, the majority gap is $1003/1200$).

### 1.3 Definition P, as used here

Definition P of `middle-band-certified-audit-506.md` asks a branch
$q=(H_q,N_q,\mathrm{out}_q)$ with $O(nL)$ worst-case work to satisfy
(P-complete) correctness w.p. $\ge1-2^{-u}$ on $S\in H_q$ at
$n\ge N_q\le c_qN^*$, and (P-sound) no verified wrong output w.p. $>2^{-u}$
on any $S\in C_{506}$.

- Branch E is promise-certified: $H_E=\{\text{R1}\}$,
  $N_E=14000L(u+\ln L)\le c_EN^*$ (using $N^*\ge10^{-8}L(t+\ln L)$ and
  $u=t+2$), and it outputs only when the estimated spectrum has a unique
  realization. (P-complete) holds on $H_E=\{\text{R1}\}$ by Theorem B;
  (P-sound) holds because a wrong output needs a wrong spectrum estimate,
  probability $\le2^{-u}$.
- Branch A is (P-complete) on $H_A=\{\text{(H)}\}\cap\{L\ge100\}$ with
  $N_A=500(u+\ln L)\le c_AN^*$, but **not** (P-sound) as used: the alignment
  consensus carries no verifier and outside (H) nothing bounds its error.
  The dispatch therefore claims correctness only on (H) for this branch.
  This is the precise remaining interface gap; it is not repaired here.

## 2. The spectrum front end (imported)

The front end of bldecode3 §2: slide a length-$k_s$ window over each read
($O(L)$ per read), then invert the separable channel with the integer matrix
$\widetilde M=56M$ ($k_s$ tensor passes over $4^{k_s}$ entries). The statistic
$T_{t,c}(Y)=\frac1L\sum_x\prod_iM(c_i,Y_{x+t_i})$ is unbiased for
$D_{t,c}(S)/L$, bounded by $B_1=\alpha^9$, with variance $\le V_9/L$,
$V_9=81\alpha^{18}$. Bernstein at deviation $1/(2L)$ with
$C_B=8V_9+\frac83B_1$ gives per-query failure $2e^{-n/(C_BL)}$, and the
number of order-$\le9$ queries is $Q\le9\cdot4^9L^8$. Exact arithmetic:

$$
8C_B=8\Big(8\cdot81\alpha^{18}+\frac83\alpha^9\Big)
=5184\alpha^{18}+\frac{64}{3}\alpha^9=13296.3569\ldots\le14000 . \tag{2.1}
$$

**Theorem 2.1 (imported, bldecode3 Theorem A1, audited).** Let
$n\ge14000L(u+\ln L)$. With probability $\ge1-2^{-u}$ the estimator returns
every exact cyclic $k_s$-mer count $D_c(S)$. Its time is $O(nL)$ and its
space $O(L)$ words.

The only use made of $k_s=9$ here is that $4^{k_s}$ is a constant; the same
front end applies to $k_s=L\le9$.

## 3. The rigidity certificate R1

### 3.1 Loops in the de Bruijn graph

**Lemma 3.1.** A $k$-mer $c$ is a loop edge of $G(S)$ (prefix $(k-1)$-mer =
suffix $(k-1)$-mer) iff $c$ is a constant word $a^k$. Consequently all loop edges at a vertex have the same label, and loops exist only at constant vertices.

*Proof.* If $c_0\cdots c_{k-2}=c_1\cdots c_{k-1}$ then $c_i=c_{i+1}$ for all
$i$, so $c=a^k$. ∎

### 3.2 Theorem A

**Theorem A.** Let $S$ be a circular word, $2\le k\le L$, and suppose every
vertex of $G(S)$ has at most one non-loop out-edge (R1). Then $S$ is $k$-mer
rigid.

*Proof.* The graph $G(S)$ is strongly connected: the cyclic word $S$ itself
is a closed walk visiting every edge once. Every vertex has out-degree at
least $1$, and by R1 exactly one non-loop out-edge (a vertex cannot have only
loop out-edges: its out-edges would all stay at it, contradicting strong
connectivity of a graph with more than one vertex). Hence the non-loop edges
form a permutation of the vertices. A permutation's cycles are not connected
to each other by loops, so strong connectivity forces a single cycle
$v_1\to v_2\to\cdots\to v_m\to v_1$ through all $m$ vertices.

Let $E$ be any Eulerian circuit. It uses each non-loop edge once, so it
traverses this cycle exactly once and visits each vertex exactly once. At the
visit of $v$ it must traverse all loop edges at $v$ before the non-loop exit
(after the exit the cycle never returns to $v$). By Lemma 3.1 the loop labels
at $v$ are all equal to $v$ extended by its first letter. Therefore the
cyclic label sequence of $E$ is forced: at $v_1$, then $v_2,\dots,v_m$, emit
the loop label repeated $\ell_{v}$ times and then the non-loop label. Every
Eulerian circuit gives the same cyclic word, so every word with the same
$k$-mer multiset is a rotation of $S$. ∎

### 3.3 Corollaries and limits

- **$A^{L-1}C$ is R1, not R0.** For $k_s=9$ and $L\ge10$, the vertex $A^8$
  has the $L-9$ loops $A^9$ and the single non-loop edge $A^8C$, so its
  out-degree is $L-8\ge2$, while every C-containing vertex has out-degree
  $1$. Hence R0 fails and R1 holds. The same holds for $A^{L-2}C^2$ (the
  verifier checks $A^{L-1}C$ for $L=10,\dots,40$ and both words for
  $L=12,\dots,40$). By Theorem A both are rigid, and the dispatch of §6 sends
  both to branch E.
  This is exactly the bldecode4 counterexample repaired: the audit's
  $A^{L-1}C$ is rigid, has out-degree $L-8$, and was sent to alignment.
- **R1 is not necessary.** $AAAAACAC$ at $k=3$ is rigid (exhaustive
  enumeration: one class) but not R1. So Theorem A is a sufficient
  certificate, not a characterization.
- **R1 is decidable in $O(L)$.** Scan the support of $D$ ($\le L$ entries),
  compute the prefix $(k-1)$-mer, and count non-loop edges per vertex; a
  loop is detected by $c_0\cdots c_{k-2}=c_1\cdots c_{k-1}$.
- **Proof-level class.** R1 is a promise on the truth, decided from the
  exact spectrum, not from the reads directly.

## 4. Bounded realization enumeration

For a spectrum $D$ let $\mathcal R(D)$ be the set of rotation classes of
words with that spectrum. The exact spectrum gives $D$; the following
procedure lists $\mathcal R(D)$ up to a cap $K$.

**Algorithm.** Fix the lexicographically smallest $k_s$-mer $c_0$ with
$D_{c_0}>0$ as starting label. Depth-first search over trails, storing
remaining multiplicities per label and branching only on distinct labels
with positive multiplicity (parallel equal edges are collapsed). After each
edge, prune unless every remaining edge is reachable from the current vertex
in the remaining graph (Hierholzer extendability). Stop when more than $K$
rotation classes (canonicalized by minimal rotation) are found.

**Proposition D.** The procedure lists exactly the classes of $\mathcal R(D)$
whenever $|\mathcal R(D)|\le K$, and otherwise stops after finding $K+1$.
Every pruned prefix is not a prefix of any realization, and every surviving
prefix extends to one. With the cap, the search does $O(KL^3)$ word operations
in the worst case (at most $O(KL)$ surviving prefixes, $O(L)$ reachability
check each); the dispatch runs it under a work guard of $O(nL)$, so it never
affects the time bound. When it completes:

- with one class, the spectrum is rigid and the class is output;
- with $1<c\le K$ classes, if every class fails (H) then the truth is
  certified outside (H) (all realizations have been listed);
- otherwise no certificate is issued.

*Proof sketch.* Extendability is the standard Hierholzer condition: a trail
extends to an Eulerian circuit iff the unused edges lie in the component of
its endpoint. Multiplicity-aware branching enumerates label sequences, not
edge instances, so parallel equal edges are not multiply counted. A
surviving prefix is a prefix of a realization, and each realization has $L$
prefixes, so the number of surviving prefixes is at most $L$ per class. ∎

The verifier checks the procedure against brute force on 1434 small spectra.
It is a *certificate* mechanism, not a complete rigidity decision: a
non-rigid spectrum with more than $K$ classes is not decided.

## 5. The certified non-alignability test

**Theorem C.** Fix a nonzero shift $g$, let $k=k_a$, and let
$\bar h_g=\frac1n\sum_{j=1}^nh_g(Y_j)$ over $n$ iid reads. Then
$\mathbf E\bar h_g=p_0L+\lambda^2D_g(S)$ and, for
$\theta=p_0L+\lambda^2L/(8k)$,

$$
\Pr[\bar h_g\le\theta]\le e^{-n\lambda^4/(32k^2)}
\quad\text{if }D_g\ge\frac{L}{4k},
$$

$$
\Pr[\bar h_g>\theta]\le e^{-n\lambda^4/(32k^2)}
\quad\text{if }D_g\le\frac{L}{8k}.
$$

If $D_g\le L/(4k)$ then
$W_g(S)\ge L\beta^{kD_g/L}\ge L\beta^{1/4}>L/10$, so (H) fails.

*Proof.* (1.1) gives the mean. Each $h_g(Y_j)\in[0,L]$ and the reads are
independent, so Hoeffding gives, for $\varepsilon=\lambda^2L/(8k)$,
$\Pr[|\bar h_g-\mathbf E\bar h_g|\ge\varepsilon]\le
2e^{-2n\varepsilon^2/L^2}=2e^{-n\lambda^4/(32k^2)}$. If $D_g\ge L/(4k)$ the
mean is at least $\theta+\varepsilon$, giving the first bound; if
$D_g\le L/(8k)$ it is at most $\theta$, giving the second. For the last
claim, $\sum_xH_k(x,g)=kD_g$ and $\beta^h$ is convex
($\beta^{h+1}-2\beta^h+\beta^{h-1}=\beta^{h-1}(\beta-1)^2>0$), so
$W_g=\sum_x\beta^{H_k(x,g)}\ge L\beta^{kD_g/L}$ (bldecode4 Lemma 1.3); at
$D_g\le L/(4k)$ the exponent is at most $1/4$, and
$\beta^{1/4}>1/10$ because $29^4\cdot10^4>813^4$ (equivalently
$29/813>10^{-4}$). ∎

**Constants.** With $n\ge14000L u$ (as $\ln L\ge0$) and
$k\le\ln L+1$,
$$
\frac{n\lambda^4}{32k^2}\ \ge\ \frac{14000\,u\,\lambda^4}{32}\cdot\frac{L}{(\ln L+1)^2}
\ \ge\ \frac{14000\,u\,(196/225)^2}{32}\cdot\frac{e}{4}\ >\ 222u ,
$$
using $\min_{L\ge2}L/(\ln L+1)^2=e/4>0.67$ (the function decreases on
$(1,e)$ and increases on $(e,\infty)$) and $e<2.7183$. Since
$e^{-222u}\le2^{-u}$ (as $e^{222}>2$), the test's two-sided error is at most
$2^{-u}$. The verifier checks the exact rational inequality
$14000(196/225)^2(67/100)/32\ge222$.

## 6. Dispatch and coverage

### 6.1 Algorithm D

Input $L\ge2$, $0<\delta\le1/8$, reads $Y_1,\dots,Y_n$; put $t=\log_2(1/\delta)$,
$u=t+2$, $n=\lceil14000L(u+\ln L)\rceil$. Work guard $W_{\max}=O(nL)$.

1. Compute the exact $k_s$-mer spectrum $\widehat D$ (Theorem 2.1) and
   $G(\widehat D)$.
2. If R1 holds, run the Eulerian branch: output the unique rotation class.
3. Else run the capped enumeration of §4 within the work guard. If it
   completes with one class, output it (rigid). If it completes with
   $1<c\le K$ classes and all fail (H), report "uncovered" (certified
   $\neg$(H)). Otherwise continue.
4. Run the test of §5 at $g=1$. If it declares $D_1\le L/(4k_a)$, report
   "uncovered" (certified $\neg$(H)).
5. Else run the alignment branch (bldecode4 §2.1) on the same reads.

The spectrum step, the test and the alignment step are each $O(nL)$; the
enumeration is capped at $O(nL)$; Booth's canonicalization is $O(L)$. Hence
the worst case is $O(nL)$ word-RAM work for every $n\ge1$.

### 6.2 Coverage

**Theorem B.** On the event that the spectrum is exact (probability
$\ge1-2^{-u}$), and on the alignment/test good events:

1. If $S$ satisfies R1, step 2 outputs $[S]$ by Theorem A; no further error.
2. If $S$ satisfies (H) and $L\ge100$, the tests of steps 3 and 4 cannot
   certify $\neg$(H) (the truth itself is a realization satisfying (H), and
   Theorem C's small case is mathematically incompatible with (H)). Step 5
   returns $[S]$ with probability $\ge1-2^{-u}$ by the audited alignment
   theorem, plus $2^{-u}$ for the test's false alarm and $2^{-u}$ for the
   guard. Total failure $\le4\cdot2^{-u}=\delta$ (with the guard bound under
   the sum hypothesis; $\le3\cdot2^{-u}$ without the guard).

In addition, if the enumeration of step 3 completes with one class, that
class is $[S]$ by Proposition D; this can only add truths to the certified
set and is not counted in $\mathcal C_{\rm cov}$.

Therefore the union of the guaranteed branches is
$\mathcal C_{\rm cov}(L)=\{\text{R1}\}\cup\{L\ge100,\text{(H)}\}$ and the
uncovered remainder of this union is
$\mathcal C_{\rm un}(L)=\{\text{not R1}\}\cap\{\neg\text{(H)}\}$.

*Proof.* (1) Theorem A gives the unique class, which is $[S]$. (2) The
alignment theorem applies under (H); the spectrum and test errors are
union-bounded. The identification of the covered class is the definition of
the branches, and Proposition D is sound by §4. ∎

### 6.3 The refuting words

- $A^{L-1}C$: R1 holds, so it is routed to E, where it is decoded. (The
  bldecode4 dispatch routed it to A because of out-degree $L-8$; the audit's
  seeded simulation failed there, as expected.)
- $A^{L-2}C^2$: R1 holds (verifier), routed to E.
- Run words $A^{m_1}B_1\cdots A^{m_r}B_r$ with all $m_i\ge k$ and distinct
  pairs: not R1 at $k_s=9$ when the A-runs are long enough, and
  $\neg$(H) by Propositions B1/B2 of bldecode4. The verifier's example
  $A^9CA^9GA^9T$ has 20 realization classes, 18 of which satisfy (H); so the
  spectrum alone cannot certify $\neg$(H) and the dispatch sends it to A
  with no guarantee for the truth itself. It is in $\mathcal C_{\rm un}$.
- Block truth $A^9BA^9CA^9D$: not R1, $\neg$(H), 20 classes with 18 in (H);
  routed to A, in $\mathcal C_{\rm un}$.
- $A^{10}CA^{10}C$ at $L=22$: not R1, 3 classes all failing (H), so the
  enumeration certifies $\neg$(H) and the dispatch reports "uncovered".

The straddle in the block/run examples is the precise reason the dispatch
cannot do better from the spectrum alone: the same observed spectrum is
consistent with an alignable and a non-alignable truth, and the reads would
have to distinguish them.

## 7. Conditional near-periodic extension (unverified branch)

The draft `near-periodic-full-read-506.md` (branch
`research/506-s49-bldecode5-20261211`, `65c9840`, **not audited**) proves,
for $L\ge2000$, $p\mid L$, $p\le\sqrt{L/\ln L}$ and $S$ $p$-periodic off
$r\le L/(4p)$ defects, a folding decoder at $n=\Theta(L(t+\ln L))$ reads and
$O(nL)$ time returning the period word up to rotation and the defect residues
and letters. For $r=1$ this determines $[S]$; for $r\ge2$ the quotient
(pairwise defect differences) is reduced there to all-lag correlation and is
open. Its period-selection inequalities and residual identity are exact-word
statements; its folding proof uses named Bernstein/Chernoff bounds and the
selection step is conditional on validation margins.

If that theorem is independently verified, adding it as a branch extends the
covered union by
$$
\mathcal N_1=\{S:L\ge2000,\ p\mid L,\ p\le\sqrt{L/\ln L},\ S\text{ }p\text{-periodic off }r=1\text{ defect}\}.
$$
$A^{L-1}C$ lies in $\mathcal N_1$ ($p=1$, $r=1$), but it is already in R1, so
this adds nothing for the audit's counterexample. For $r\ge2$ the extension is
not a decoder and would not change $\mathcal C_{\rm cov}$. This note does not
count $\mathcal N_1$ as covered.

## 8. Finite verifier

`python3 docs/research/verify_506_full_read_dispatch.py` (standard library
only). It checks: the exact channel constants and $\lambda^2=196/225$; the
Bernstein constant (2.1) and the query-count inequality; Theorem A by
exhaustive Eulerian enumeration on 1140 binary primitive R1 words for
$k=2,3,4$; that $A^{L-1}C$ is R1 but not R0 with max out-degree $L-k+1$ for
$L=10,\dots,40$, that $A^{L-1}C$ and $A^{L-2}C^2$ are R1 and fail (H), and
that $AAAAACAC$ is rigid but not R1; that the block family and run words are
not R1, fail (H), and have at least two rotation classes; the enumeration
against brute force on 1434 small spectra; the D-test arithmetic
($\beta^{1/4}>1/10$, the Jensen bound, the exponent $\ge222u$); the routing
table for $A^{19}C$, $A^{18}CC$, the block truth, the run word
$A^9CA^9GA^9T$, and $A^{10}CA^{10}C$; and a seeded end-to-end run at $L=10$
with $n=742361$ reads recovering the exact $9$-mer spectrum of $A^9C$ and
routing it to E. Recorded output 2026-12-11:

```
[ok] channel constants: mu=271/300, p0=29/300, p_ne=29/900, beta=29/813, lambda^2=196/225 (exact)
[ok] Bernstein constant: 8*C_B=13296.3569 <= 14000 (exact Fraction); query count 4^k <= 9*4^9*L^8
[ok] R1 => one rotation class: 1140 binary primitive R1 words, k=2..4, exhaustive Eulerian enumeration
[ok] A^(L-1)C is R1 but not R0 (max out-degree L-8) for L=10..40; AAAAACAC is rigid but not R1 (R1 not necessary)
[ok] A^(L-1)C and A^(L-2)C^2 are R1 and fail (H) for L=12..40 (exact)
[ok] block family A^9 B A^9 C A^9 D and run words: not R1, not (H), >=2 rotation classes
[ok] capped word enumeration agrees with brute force on 1434 small spectra
[ok] D-test: beta^(1/4)>1/10; W_g >= L beta^(k D_g/L); n lambda^4/(32k^2) >= 222u >= u ln 2 (exact)
[ok] dispatch A^19 C: E (R1)
[ok] dispatch A^18 CC: E (R1)
[ok] dispatch block A^9 B A^9 C A^9 D: A (promise H only)
[ok] dispatch run A^9 C A^9 G A^9 T: A (promise H only)
[ok] dispatch A^10 C A^10 C: U (certified not H)
[ok] seeded end-to-end L=10, n=742361: exact 9-mer spectrum recovered and A^9 C is R1
OK: all full-read dispatch checks passed
```

The computations are evidence for the finite instances only; the
all-parameter statements are the proofs above.

## 9. What is proved and what is not

| Claim | Epistemic status |
|---|---|
| R1 $\Rightarrow$ rigidity (Theorem A) | **proved here** |
| R1 decidable in $O(L)$; R0 $\subsetneq$ R1; $A^{L-1}C,A^{L-2}C^2\in$ R1 | **proved here** (finite part verified) |
| Spectrum exact at $n=14000L(u+\ln L)$, $O(nL)$ | imported **audited** (bldecode3 A1) |
| Alignment correct on (H), $n\ge500(t+\ln L)$, $L\ge100$ | imported **audited** (bldecode4 A, with audit repairs) |
| D-test two-sided error $\le e^{-n\lambda^4/(32k^2)}\le2^{-u}$ | **proved here** |
| Dispatch covers R1 $\cup$ (H) at $O(nL)$ | **proved here** from the imported branches |
| Uncovered remainder $=$ not-R1 $\cap\neg$(H) | **proved here** (as a class statement) |
| Branch A is P-sound | **open**; only promise-correct |
| Exact rigidity decision for every spectrum in $O(nL)$ | **open**; R1 and the capped enumeration are partial |
| Near-periodic folding branch | **unverified draft**; not counted |
| $O(nL)$ decoder for every primitive truth | **open**; not claimed |

## 10. Limitations

- The dispatch's guarantee is a promise guarantee for the alignment branch:
  (H) is not tested, and branch A is not P-sound. The Euler branch is.
- The covered class excludes all non-R1, non-(H) truths, including the
  block family and run words with several long blocks; the note identifies
  them but no current fast decoder handles them. Rigid non-R1 truths are
  outside the proved class too, though the bounded enumeration may still
  certify them at runtime.
- The enumeration is capped; a non-rigid spectrum with many classes is not
  decided.
- The D-test tests one shift $g=1$; testing more shifts costs a constant
  factor each and only enlarges the certified $\neg$(H) set.
- The near-periodic draft is unverified and not used.
- No length selector, no $B>L$ statement, no lower bound, no milestone
  completion, no Lean.

## 11. Ledger

- **Question.** For $B=L$ at exactly $5\%$ noise, design a dispatch from the
  reads alone that is correct on every truth it routes, or states precisely
  what is uncovered, with explicit tail constants and a finite check of the
  bldecode4 counterexample.
- **Result.** A dispatch at $n=14000L(u+\ln L)$ reads, $O(nL)$ time, whose
  proved coverage is exactly the R1 class (via the new certificate) plus
  the alignment class (H) for $L\ge100$; the bounded enumeration can certify
  further rigid truths at runtime. R1 fixes
  the audited failure: $A^{L-1}C$ is rigid, is R1, and is routed to the
  Eulerian branch. A two-sided Hoeffding test certifies non-alignability with
  explicit constants. The uncovered remainder is the not-R1,
  non-alignable class, and it is nonempty.
- **Epistemic class.** Analytical research note with exact finite
  verification. Theorem A, Theorem C and the coverage argument are proved
  by hand; the spectrum and alignment branches are imported from audited
  notes; the enumeration is proved with a work guard; the near-periodic
  branch is an unverified draft.
- **Assumptions.** Exactly $\varepsilon=1/20$ symmetric substitution;
  primitive circular truth; $h=B=L$; common read length $L$; $n$ iid
  uniform-start oriented single-strand reads; word-RAM with
  $\Omega(\log n)$-bit words; (H) or the sum hypothesis where stated.
- **Evidence.** Proofs in §§1–6; the verifier output in §8 (exhaustive
  Eulerian enumeration for R1, exact profile computations, brute-force
  cross-check of the enumeration, exact constants, routing table, seeded
  end-to-end spectrum recovery).
- **Failed approaches.** The bldecode4 dispatch tested out-degree $1$
  instead of rigidity and sent $A^{L-1}C$ to the provably flat alignment
  branch. An exact $O(L)$ rigidity decision was not found: rigidity is
  equivalent to uniqueness of an Eulerian circuit as a word, which is a
  BEST-formula determinant count in general; R1 and the capped enumeration
  are the tractable partial certificates. The near-periodic folding draft is
  not verified and does not cover $r\ge2$ quotient data.
- **Recommended next packet.** (i) Repair branch A's P-soundness: find a
  verifier for the alignment consensus, or prove a likelihood-separation
  bound at $B=L$ (the sharp note's §5 records why the naive shell bound
  fails). (ii) Decide the non-rigid, non-(H) block family: the spectrum has
  a small class list straddling (H), so a read-based class test is needed.
  (iii) Extend the enumeration or find an $O(L^2)$ determinant-free
  rigidity test. (iv) Audit the near-periodic draft before adding it.
- **Branch and commit.** `research/506-s49-bldisp-20261211`; this note and
  `verify_506_full_read_dispatch.py` at the commit shown by `git log -1` on
  the branch.
