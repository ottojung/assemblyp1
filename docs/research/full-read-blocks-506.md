# The uncovered $B=L$ block family: exact remainder, an $O(nL)$ decoder for balanced four-block words, a self-check, and a lag-query obstruction (#506)

Status: **research note, independently audited** in
`full-read-blocks-audit-506.md`: every claim passes, some with bookkeeping
repairs (pin the near-periodic selection to the folding range and inherit
Theorem C's range; state the `|S| = L` soundness wording separately; fix the
averaging sentence in the obstruction). The excursion obstruction is about
exact statistics and this method only; "hence not from noisy reads" is a
scope remark, not proved. Full (P-sound) for `|S| > L` stays open, and `X10'`
is not discharged. Earlier status: **research note, not independently
audited**, session 49, 2026-12-11,
branch `research/506-s49-blblock-20261211`, prepared by Muse Ember 1.1 Free
(managed agent identity). No Lean, no merge, no manuscript or slide change.
This note works only on the $B=L$ branch ($h=L$) at exactly
$\varepsilon=1/20$. It does not solve milestone 2, does not discharge $X10'$
of the promise composition, and claims no general lower bound.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2; primitive circular singleton own-length $L$-spectrum fibre
truths of unknown length $h\ge L\ge2$; branching allowed; $n$ iid
uniform-start oriented reads of common length $L$; the estimator gets
neither $h$ nor $B$; target $N_A\le C\,N^*(B,L,\delta)$ uniformly in
$B\ge L$, $0<\delta\le1/8$; worst-case word-RAM $O(nL)$ for $n\ge1$).

Sources read and used, at their audited statements:
[full-read-dispatch-506.md](full-read-dispatch-506.md) with
[full-read-dispatch-audit-506.md](full-read-dispatch-audit-506.md)
(the R1 certificate, condition (H), the dispatch coverage, and the audit's
correction that the block/run realization counts were evaluated at
$k_s=9$ instead of $k_a$, so at $k_a$ those words fail (H) and route to the
uncovered branch);
[linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md)
with its audit (the $O(nL)$ $9$-mer spectrum front end);
[alignability-split-full-read-506.md](alignability-split-full-read-506.md)
with its audit (alignment under (H); Propositions B1–B4);
[near-periodic-repair-506.md](near-periodic-repair-506.md) with
[near-periodic-repair-audit-506.md](near-periodic-repair-audit-506.md)
(the folding stage given the period; read-based selection and the
Definition-P clauses not established);
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md)
(Definition P with Definition V, obligation $X10'$);
[full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md) with its audit
($10^{-8}L(t+\ln L)\le N^*(L,L)\le15000L(t+\ln L)$, used through the audited
$X5$ items 1–4 of the composition note).

Companion bounded verifier:
[`verify_506_full_read_blocks.py`](verify_506_full_read_blocks.py)
(standard library only; exact `Fraction`/integer arithmetic except lines
labelled numeric). Recorded output is in §7.

Labels: **proved** (argument here), **imported** (proved in an audited
note), **verified finite** (exact bounded computation, evidence only),
**numeric**, **open**.

## 0. Result

Throughout $\varepsilon=1/20$, $K(a,a)=19/20$, $K(a,b)=1/60$ for $a\ne b$,
$M=K^{-1}$ ($59/56$ diagonal, $-1/56$ off), $\alpha=59/56$, $t=\log_2(1/\delta)
\ge3$, and $S$ is a primitive circular DNA word of length $h=L\ge2$.
Put $k_s=\min(9,L)$, $k_a=\max(1,\lceil\ln L\rceil)$,
$\beta=29/813$, $\mu=271/300$, $p_0=29/300$, $\lambda^2=196/225$, and for
$d\in\mathbf Z_L$

$$
H_k(x,d)=\#\{0\le i<k:S_{x+i}\ne S_{x+d+i}\},\quad
W_d(S)=\sum_x\beta^{H_{k_a}(x,d)},\quad
D_d(S)=\#\{x:S_x\ne S_{x+d}\},
$$
$$
Q_d(a,b)=\#\{x:S_x=a,\ S_{x+d}=b\}.
$$

$S$ is **R1** if every vertex of the de Bruijn multigraph $G_{k_s}(S)$ has
at most one non-loop out-edge (counted with multiplicity), and satisfies
**(H)** if $\max_{1\le d<L}W_d(S)\le L/10$. The audited dispatch covers
exactly $\{\mathrm{R1}\}\cup\{L\ge100,(\mathrm{H})\}$ modulo its work-guard
event (§2.1).

- **Theorem 1 (exact remainder; §2).** Modulo the dispatch work guard, the
  proved-uncovered class is
  $$
  \mathcal U(L)=\{S:\neg\mathrm{R1}\}\cap\big(\{L<100\}\cup\{\neg(\mathrm H)\}\big),
  $$
  empty for $L\le9$, equal to $\{\neg\mathrm{R1}\}$ for $10\le L<100$, and
  $\{\neg\mathrm{R1}\wedge\neg(\mathrm H)\}$ for $L\ge100$. It is nonempty
  for all large $L$: the balanced four-block family of §4 has exactly
  $\binom{L-4\lceil L/8\rceil+3}{3}=\Theta(L^3)$ rotation classes in
  $\mathcal U(L)$, and the balanced three-marker excursion family has
  $2\binom{L-3\lceil L/8\rceil-1}{2}=\Theta(L^2)$ classes in $\mathcal U(L)$.
  The near-periodic branch, as audited, is a proved folding stage *given*
  the period with end-to-end read selection unproved; conditionally on
  that front end it would additionally cover the class $\mathrm{NP}_1$ of
  §2.2, and $\mathcal U^*(L)=\mathcal U(L)\setminus\mathrm{NP}_1(L)$ is the
  remainder after that conditional extension. Both families above lie in
  $\mathcal U^*(L)$ (proved in §2.3, §4.1).
- **Theorem 2 (decoder for balanced four-block words; proved here, §4).**
  Let $L\ge1600$ and let $S$ be a rotation of
  $A^sC^{m_2}A^tG^{m_4}$ with $s,t,m_2,m_4\ge\lceil L/8\rceil$ (the class
  $\mathcal H_{\mathrm{ACAG}}^{\mathrm{bal}}$). At
  $n=\lceil24000\,L(t+\ln L)\rceil$ reads there is a deterministic
  estimator using only $L,\delta$ and the reads, in worst-case $O(nL)$
  word-RAM time, that returns $[S]$ with probability $\ge1-\delta$.
  The $9$-mer spectrum reveals $m_2,m_4$ and $s+t$ but not the split $s$;
  $O(1)$ (at most $17$) specific-lag pair counts
  $Q_{m_4+x}(G,C)$ at grid lags $x=j\lfloor L/16\rfloor$ reveal $s$ by an
  interval-overlap formula (Lemma 4.3) and a right-edge injectivity
  argument (Lemma 4.4). The sharp count suffices with the explicit
  constant $24000$ (§4.4).
- **Theorem 3 (self-check; proved here, §5).** The branch of Theorem 2
  outputs a certificate only after spectrum-pattern, candidate-spectrum,
  and pair-vector checks all pass, and abstains otherwise. It is
  (P-complete) on $\mathcal H_{\mathrm{ACAG}}^{\mathrm{bal}}$ in the sense
  of Definition P for every integer $u\ge3$ at
  $N_q=24000L(u+\ln L)\le c_qN^*$ with $c_q=2.4\times10^{12}$, and it is
  (P-sound) on the slice $\{|S|=L\}$: for every primitive length-$L$ truth
  and every $n\ge N_q$, a wrong verified output has probability
  $\le2^{-(u+1)}\le2^{-u}$. **Full (P-sound) over $C_{506}$ (including
  $|S|>L$) is open and is not claimed**; consequently the branch does not
  discharge $X10'$.
- **Theorem 4 (obstruction for the single-marker excursion family;
  proved here, §3).** No decoder using only the $9$-mer spectrum and
  pair counts $Q_d$ at $q=o(L)$ lags (adaptively chosen) decodes every
  balanced excursion word $A^{a_1}CA^{a_2}GA^{a_3}T$ ($a_i\ge\lceil L/8\rceil$,
  either marker orientation) from exact statistics, hence not from noisy
  reads either. At a lag that is not a marker-to-marker distance, all
  pair counts are forced by the letter counts alone (Table 1), so each
  query eliminates only $O(L)$ of the $\Theta(L^2)$ candidates. This is
  an obstruction to the lag-query/spectrum route only; it is not a
  general $O(nL)$ lower bound (all-lag estimation in $O(nL\log L)$ by
  convolution is unaffected, and $O(nL)$ convolutions remain a labelled
  conjecture in the sources).

What is not proved: an $O(nL)$ decoder for every word in
$\mathcal U^*(L)$; the excursion family in $O(nL)$; full (P-sound) for
the new branch; any statement for $B>L$ or $h>L$ decoding.

## 1. Setting and interfaces

### 1.1 Read law

$S\in\Sigma^L$ is primitive and circular; a read is $Y_x=S_{x+R}$ for
uniform $R\in\mathbf Z_L$, then each coordinate independently through $K$.
Every read is a full noisy rotation of $S$; this is used in every
expectation below and is special to $B=L$. For independent noisy copies
of clean letters $u,v$: $\Pr[Y=Y']=\mu$ if $u=v$ and $p_\ne=29/900$
otherwise, and $\mathbf E\,M(a,Y)=\mathbf 1[u=a]$.

### 1.2 Imported proved inputs

- **Spectrum front end (imported, audited).** At
  $n\ge14000L(u+\ln L)$ the sliding-window $k_s$-mer estimator of
  [linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md)
  Theorem A1 returns every exact cyclic $k_s$-mer count with probability
  $\ge1-2^{-u}$, in $O(nL)$ time. For $L\le9$ this covers every primitive
  truth (the dispatch audit §4.3).
- **Alignment branch (imported, audited).** Under (H) and $L\ge100$ the
  bldecode4 alignment estimator returns $[S]$ with probability
  $\ge1-\delta$ at $n\ge500(t+\ln L)$; worst-case $O(nL)$ time with
  bounded abort probability needs the sum hypothesis
  $\sum_{d\ne0}W_d\le L/10$ (dispatch audit §4.2). Propositions B1/B2
  there (repeated substring $\Rightarrow W_d\ge m-k_a+1$; $d$-periodic off
  $r$ defects $\Rightarrow W_d\ge L-2k_ar$) are used below.
- **Yardstick (imported, audited).** $X5$ items 1–4 of
  [composition3-promise-506.md](composition3-promise-506.md):
  $N^*$ is nondecreasing in $B$, and
  $10^{-8}L(t+\ln L)\le N^*(L,L,\delta)\le15000L(t+\ln L)$.

### 1.3 Definition P and Definition V (restated)

A branch $q=(H_q,N_q,\mathrm{out}_q)$ with worst-case $O(nL)$ work is
promise-certified with constants $C_0\ge1$, $c_q$ if **(P-complete)**
holds on $H_q$ at $n\ge N_q(B,L,u)\le c_qN^*(B,L,2^{-u})$ for every
$B\ge|S|$ and integer $u\ge3$ (verified output, probability
$\ge1-2^{-u}$), and **(P-sound)** holds for every $S\in C_{506}$ with
$|S|\le B$ at $n\ge C_0N^*(B,L,2^{-u})$ (wrong verified output with
probability $\le2^{-u}$). A branch returns `ABSTAIN` or a pair $(g,C)$
accepted by the fixed verifier `VERIFY_u` (Definition V); acceptance
alone implies nothing about correctness — soundness is the branch's
(P-sound) clause. Obligation $X10'$ asks for such a branch with
$H_{10}=\{S\in C_{506}:|S|=L\}$.

## 2. The exact remainder

### 2.1 Complement of the proved dispatch coverage

The dispatch of [full-read-dispatch-506.md](full-read-dispatch-506.md),
as audited, proves: on the exact-spectrum event, R1 truths are decoded
by the Euler branch (Theorem A there: R1 $\Rightarrow$ $k_s$-mer
rigidity); (H) truths with $L\ge100$ are decoded unless the capped
enumeration or the alignment work guard intervenes, the guard abort
being bounded by $2^{-u}$ only under the sum hypothesis above. With
that qualification (audit §4.4, repair to claim 13), the exact
complement of the proved union is $\mathcal U(L)$ of Theorem 1:
$\mathcal U(L)=\emptyset$ for $L\le9$ (every primitive truth is R1
there); for $10\le L<100$ the alignment theorem does not apply, so
$\mathcal U(L)=\{\neg\mathrm{R1}\}$ (the audit exhibits, at $L=51$, a
primitive non-R1 word satisfying (H), which is uncovered but not in
$\{\neg\mathrm{R1}\wedge\neg(\mathrm H)\}$); for $L\ge100$,
$\mathcal U(L)=\{\neg\mathrm{R1}\wedge\neg(\mathrm H)\}$ modulo guard
aborts. The bounded enumeration of the dispatch (its Proposition D) can
certify further rigid truths at runtime; those successes are not in
the proved union and do not change $\mathcal U(L)$ as defined here.
The audit's central correction is used throughout: the block truth
$A^9BA^9CA^9D$ and the run word $A^9CA^9GA^9T$ ($L=30$) have $0$ of $20$
spectral realizations satisfying (H) at the defined $k_a=4$ (the
$18/20$ count is at $k_s=9$), so with enumeration cap $\ge20$ they are
certified $\neg$(H) and route to the uncovered branch (audit §4.5,
verdicts 14–16; reproduced in §7).

### 2.2 The near-periodic layer (conditional)

The audited near-periodic repair proves, for $L\ge2000$, $p\mid L$,
$2p\le L$, $p\le\sqrt{L/\ln L}$, defects $r\le L/(4p)$: an exact-word
selection rule returning $h^*\in p\mathbf Z_L$ with $r_{h^*}\le\min(r,L/(4h^*))$
(Lemma 2.4 there, PASS as an exact-word statement), and an $O(nL)$
folding stage *given* $h^*$ (resp. given $h=p$ for the "$W$ up to
rotation" conclusion) returning the folded word and exact defect
multiplicities, and $[S]$ when the selected total defect count is $1$
(its Theorem C, PASS conditional on obtaining $h^*$). The audit's
verdicts 2g and 5b–5d record that read-based selection at the sharp
count in $O(nL)$ is **not proved** (known $O(nL\log L)$), the
completeness range is restricted, and no stage is promise-certified
under Definition P. I therefore define

$$
\mathrm{NP}_1(L)=\{S:L\ge2000,\ S\text{ near-periodic as above, and the
exact-word selected }r_{h^*}=1\},
$$

and use $\mathcal U^*(L)=\mathcal U(L)\setminus\mathrm{NP}_1(L)$ only as
the *conditional* remainder (what would remain if the front end were
proved). Nothing in the proved coverage is enlarged by $\mathrm{NP}_1$
today.

### 2.3 Structure of the remainder

**Negation of R1.** $\neg$R1 holds iff some $(k_s-1)$-mer vertex has at
least two non-loop out-edges counted with multiplicity in $G_{k_s}(S)$:
some $8$-mer ($k_s=9$ case) occurs with two non-loop exits (possibly to
the same successor via parallel edges).

**Negation of (H).** $\neg$(H) holds iff $W_d(S)>L/10$ for some $d\ne0$.
Two proved implications delimit this (both directions are sharp only up
to the $H=1$ terms): if $N_0(d)=\#\{x:H_{k_a}(x,d)=0\}>L/10$ then
$\neg$(H) (those terms contribute $1$); conversely
$W_d\le N_0(d)+\beta(L-N_0(d))$ gives $N_0(d)>(1/10-\beta)L/(1-\beta)
=523L/7840$ whenever $W_d>L/10$. So $\neg$(H) implies more than
$6.6\%$ of the $k_a$-windows repeat exactly at some shift $d$, and a
repeated substring of length $m\ge k_a$ at shift $d$ gives
$W_d\ge m-k_a+1$ (Proposition B1, imported), so any word with a repeat
of length $>L/10+k_a-1$ fails (H). No converse characterization beyond
the definition is claimed.

**Size.** The number of primitive rotation classes of length $L$ is at
most $4^L/L$ (each class has $L$ words). Lower bounds from explicit
subfamilies in $\mathcal U^*(L)$:

- *Balanced four-block words* $A^sC^{m_2}A^tG^{m_4}$,
  $s,t,m_2,m_4\ge\lceil L/8\rceil$: the $C$-block is unique, so the
  parameters are read off the rotation class (length of the $A$-block
  before $C$ is $s$, etc.), giving exactly
  $\binom{L-4\lceil L/8\rceil+3}{3}$ classes. They are primitive
  ($C$ and $G$ each occur in one block), $\neg$R1 ($A^8$ exits to $C$
  and to $G$), $\neg$(H) for $L\ge1600$ (repeat of length
  $\min(s,t)\ge L/8$ at shift $s+m_2$ gives
  $W\ge L/8-\lceil\ln L\rceil+1>L/10$, since $L/40>\ln L$ for
  $L\ge1600$ and $L/40-\ln L$ is increasing for $L>40$), and
  $\neg\mathrm{NP}_1$ for $L\ge2000$ (§4.1).
- *Balanced excursions* $A^{a_1}CA^{a_2}GA^{a_3}T$ and the reversed
  marker order, $a_i\ge\lceil L/8\rceil$: $2\binom{L-3\lceil L/8\rceil-1}{2}$
  classes, in $\mathcal U^*(L)$ by the same repeat argument for
  $\neg$(H), three non-loop exits $A^8C,A^8G,A^8T$ for $\neg$R1, and:
  for $L\ge2000$ and any $h\le\sqrt{L/\ln L}$ with $h\mid L$, every
  residue class mod $h$ has $M_h=L/h\ge\sqrt{L\ln L}>6$ positions of
  which at most $3$ are markers, so the folded majority word is $A^h$
  and $r_h=3\ne1$; hence not in $\mathrm{NP}_1$.

So $\mathcal U^*(L)$ has between $\Theta(L^3)$ (explicit) and $4^L/L$
(trivial) classes for large $L$; no tighter general count is proved.

## 3. What the reads reveal about runs and blocks; the excursion obstruction

The exact $9$-mer spectrum of a word whose runs all have length $\ge9$
records, for each letter $a$, the total $\sum_{\text{$a$-runs }i}(\ell_i-8)$
(via $a^9$ counts) and the multiset of directed boundary windows
$a^j b^{9-j}$ ($1\le j\le8$, one per boundary $a\to b$). It does **not**
record how the total length of a letter's runs is split among its runs,
nor the cyclic order of runs sharing the same boundary multiset. Long
homopolymer stretches are therefore spectrally almost invisible
individually: a run of length $\ell$ contributes $\ell-8$ copies of
$a^9$ and nothing else distinctive. The extra information in the reads
about splits and order lives in pair counts $Q_d(a,b)$ at lags $d$
comparable to block distances. For blocks occupying a positive fraction
of the circle, $Q_d$ at $O(1)$ fractional lags is an interval-overlap
function of the block lengths with $\Theta(L)$ signal (§4). For
single-letter markers it is a spike train (§3.1), and the sharp count
does not by itself make those spikes findable in $O(nL)$ time.

### 3.1 Theorem 4 (lag-query obstruction for excursions)

Consider balanced excursions $S=A^{a_1}X_1A^{a_2}X_2A^{a_3}X_3$ cyclically,
$a_i\ge\lceil L/8\rceil$, $\{X_1,X_2,X_3\}=\{C,G,T\}$ in either cyclic
order. All have the same letter counts ($A:L-3$, each marker $1$) and
the same $9$-mer spectrum (boundary windows and $A^9$ count depend only
on $\{a_i\}$ through $\sum a_i=L-3$). Let
$\Delta(S)$ be the set of ordered distances $(p_j-p_i)\bmod L$, $i\ne j$,
between marker positions. For every lag $d\notin\Delta(S)\cup\{0\}$,
the pair counts are forced (Table 1; direct counting, verifier §7):

| pair | value |
|---|---|
| $Q_d(A,A)$ | $L-6$ |
| $Q_d(A,X),Q_d(X,A)$ ($X$ a marker letter) | $1$ |
| $Q_d(X,Y)$, $X\ne Y$ markers; $Q_d(X,X)$ | $0$ |

Indeed $Q_d(A,X)$ counts the unique $x$ with $x+d=p_X$, which lies in
$A$ iff $d$ is not a marker-to-marker distance; $Q_d(A,A)=(L-3)-
\#\{y\text{ marker}:y-d\in A\}=(L-3)-3$ off $\Delta(S)$; the rest are
immediate.

**Adversary.** A lag-query decoder adaptively chooses lags
$d_1,d_2,\dots$ (each query = all $Q_d(a,b)$ at that lag, computed from
the reads in $O(nL)$) based on the spectrum and previous answers, and
must stop after $q$ queries with an output rotation class. Even with
exact pair counts, if $q=o(L)$ the decoder cannot be correct on all
balanced excursions for large $L$: fix the decoder's coins (if
randomized). Maintain the candidate set of balanced excursions
consistent with the generic answers; initially $\Theta(L^2)$ candidates
(compositions $(a_1,a_2,a_3)$ times $2$ orientations). A query at lag
$d$ eliminates only candidates with $d\in\Delta(S)$; each ordered
distance is a linear form in $(a_i)$ ($a_i+1$, $a_i+a_j+2$, and
complements), so at most $O(L)$ compositions per query. Generic answers
keep the adversary's simulation well-defined (the decoder's next lag is
a function of generic answers received so far). After $q=o(L)$ queries
at most $O(qL)=o(L^2)$ candidates are eliminated, leaving at least half
of all candidates, in distinct rotation classes, with identical
spectrum and identical answers to every query. For a deterministic
decoder the single output is then wrong on all but at most one remaining
candidate. For a randomized decoder, fix the coin string $\omega$: the
consistent set $C_\omega$ still has $|C_\omega|\ge|C_0|/2$ for large $L$,
and the decoder is correct on at most one candidate in $C_\omega$;
averaging over $\omega$,
$\sum_{S\in C_0}\Pr[\text{correct on }S]\le1$, so some candidate has
correctness probability $\le1/|C_0|$, contradicting $\ge1-\delta$ with
$\delta\le1/8$ for large $L$. $\square$

Scope: this rules out spectrum-plus-$o(L)$-lag-pair decoders for this
family. It does not rule out $O(nL)$ algorithms using other statistics,
and it is not a statistical impossibility: the imported yardstick upper
bound $N^*(L,L)\le15000L(t+\ln L)$ (§1.2) already gives an unrestricted
estimator at the sharp count. All-lag pair estimation costs
$O(nL\log L)$ by convolution (imported); improving that to $O(nL)$ is
the standard word-RAM convolution conjecture, labelled as such in the
sources and not proved here. The fixed-placement pair route needs
$O(L^2(t+\log L))$ reads (bldecode3 Proposition C, imported), a factor
$L$ above the sharp count.

## 4. Decoder for balanced four-block words

### 4.1 The home class

For $L\ge1600$ let $\mathcal H_{\mathrm{ACAG}}^{\mathrm{bal}}(L)$ be the
set of rotation classes of $A^sC^{m_2}A^tG^{m_4}$ with
$s,t,m_2,m_4\ge\lceil L/8\rceil=: \ell_8$. Every member is primitive
($C$ occurs in a single block), $\neg$R1 ($A^8$ has non-loop exits
$A^8C$ and $A^8G$), and $\neg$(H) ($W_{s+m_2}\ge\min(s,t)-k_a+1
\ge L/8-\lceil\ln L\rceil+1>L/10$ for $L\ge1600$). For $L\ge2000$ it is
also disjoint from $\mathrm{NP}_1$: a total-defect-one representation
with period $h\le\sqrt{L/\ln L}<L/8$ (since $L\ln L>64$) would give
$D_h\le2$, but every block has length $>h$, so an interval of length
$h$ contains at most one of the $4$ block boundaries and
$D_h=4h\ge4$. For $L<2000$, $\mathrm{NP}_1(L)=\emptyset$ by definition.
Hence $\mathcal H_{\mathrm{ACAG}}^{\mathrm{bal}}\subseteq\mathcal U^*(L)$.

### 4.2 What the spectrum reveals

**Lemma 4.1 (spectrum).** For $S=A^sC^{m_2}A^tG^{m_4}$ with all blocks
$\ge9$, writing $S_A=s+t$, the cyclic $9$-mer counts are:
$D_{A^9}=S_A-16$, $D_{C^9}=m_2-8$, $D_{G^9}=m_4-8$, and each boundary
window $A^jC^{9-j},C^jA^{9-j},A^jG^{9-j},G^jA^{9-j}$ ($1\le j\le8$) has
count $1$; no other $9$-mer occurs. In particular the spectrum
determines $m_2,m_4,S_A$ and the total $L$, but not the split
$(s,t)$.

*Proof.* Direct window counting: each block of length $\ell\ge9$
contributes $\ell-8$ constant windows; windows crossing exactly one
boundary (two boundaries are $\ge9$ apart, a $9$-window spans $8$) give
the boundary counts. $\square$

**Lemma 4.2 (realizations).** Every word with the same $9$-mer spectrum
as $S$ above is a rotation of $A^{s'}C^{m_2}A^{S_A-s'}G^{m_4}$ for some
split $s'\in[8,S_A-8]$.

*Proof.* In $G_9$, the vertex $C^8$ is entered by the single edge
$AC^8$; its $m_2-8$ loops $C^9$ therefore occur in one consecutive visit
in any Eulerian circuit, forcing one $C$-block of length $m_2$;
similarly one $G$-block of length $m_4$. The vertex $A^8$ is entered by
the two non-loop edges $C^8A$, $G^8A$ and exited by $A^8C$, $A^8G$
(plus $S_A-16$ loops $A^9$ split between the two visits), forcing the
cyclic order $A\,C\,A\,G$ and $A$-runs of lengths $8+\ell_1$, $8+\ell_2$
with $\ell_1+\ell_2=S_A-16$. $\square$

### 4.3 Pair lags reveal the split

**Lemma 4.3 (overlap formula).** Fix $0\le x<L-m_4$ and $d=m_4+x$. For
$S$ as above,
$$
Q_d(G,C)=\big|[x,x+m_4)\cap[s,s+m_2)\big|
$$
(linear interval overlap). Consequently, with $a=\min(m_2,m_4)$ and
$e=s+m_2$, for every $x\in[e-a,e]$: $Q_{m_4+x}(G,C)=e-x$.

*Proof.* The $G$-block is $[L-m_4,L)$. Shifting by $d=m_4+x$ sends it
bijectively to $[x,x+m_4)$ (no wrap, since $x+m_4<L$); counting images
in the $C$-block $[s,s+m_2)$ is the overlap. If $x\ge e-a$ then
$x\ge s$ (as $a\le m_2$) and $x+m_4\ge e$ (as $a\le m_4$), so the overlap
is $[x,e)$. $\square$

Let $W=\lfloor L/16\rfloor$ and grid lags $x_j=jW$ with $x_j<L-m_4$
(at most $17$ of them for $L\ge1600$). Write $V(s)$ for the vector of
overlaps at these lags.

**Lemma 4.4 (injectivity).** Let $m_2,m_4\ge\lceil L/8\rceil$,
$S_A=L-m_2-m_4$. If $s<s'$ lie in $[8,S_A-8]$ then $V(s)\ne V(s')$.

*Proof.* Let $e=s+m_2$, $j^*=\lfloor e/W\rfloor$, $x^*=j^*W$,
$r=e-x^*\in[0,W)$. Since $e\le L-m_4-8<L-m_4$, lag $x^*$ is in the grid;
since $e\ge\lceil L/8\rceil+8>W$, $x^*>0$ so $x^*-W$ is also a grid lag.
As $2W\le L/8\le a$, both $x^*$ and $x^*-W$ lie in $[e-a,e]$, so by
Lemma 4.3, $Q^{(s)}(x^*)=r$ and $Q^{(s)}(x^*-W)=r+W$. Suppose
$Q^{(s')}(x^*)=r$ as well; write $\delta=s'-s\ge1$ and
$Q^{(s')}(x^*)=\max(0,\min(x^*+m_4,s'+m_2)-\max(x^*,s'))$.

- If $x^*\ge s'$: the value is $\min(m_4,r+\delta)>0$, equal to $r$ only
  if $\delta=0$ or $m_4=r$; the latter is impossible since
  $r<W\le a/2<m_4$.
- If $x^*<s'$ and $x^*+m_4\ge s'+m_2$: the value is $m_2>r$ (since
  $r<W\le m_2/2<m_2$), impossible.
- If $x^*<s'$ and $x^*+m_4<s'+m_2$: the value is
  $\max(0,m_2+m_4-r-\delta)=r$, forcing $\delta\ge m_2+m_4-2r$. Then at
  $x^*-W$ the $s'$-overlap has upper end below $s'+m_2$ and lower end
  $s'$, giving value $\max(0,m_2+m_4-r-W-\delta)\le\max(0,r-W)=0$,
  whereas $Q^{(s)}(x^*-W)=r+W>0$.

In all cases some grid coordinate distinguishes $s$ from $s'$. $\square$

Note the lemma covers *every* split $s\in[8,S_A-8]$, not only balanced
ones; this is what the soundness slice in §5 uses.

### 4.4 Algorithm and analysis

**Algorithm (branch $\mathrm{ACAG}$).** Input $L\ge1600$ (else abstain),
$\delta$, reads; $t=\log_2(1/\delta)$,
$n$ reads given with $n\ge\lceil24000L(t+\ln L)\rceil$ for the guarantee.

1. Compute the exact $9$-mer spectrum estimate $\widehat D$ by the
   imported front end (§1.2) and round. Parse: set
   $m_2=\widehat D_{C^9}+8$, $m_4=\widehat D_{G^9}+8$,
   $S_A=\widehat D_{A^9}+16$. If the counts are not exactly of the form
   in Lemma 4.1 with $m_2,m_4,S_A\ge\lceil L/8\rceil$ (and $S_A\ge2\lceil L/8\rceil$),
   $S_A+m_2+m_4=L$, and no other support, abstain.
2. For each grid lag $d_j=m_4+x_j$ ($x_j<L-m_4$), estimate
   $\widehat Q_j=\frac1n\sum_{\text{reads}}\sum_{x\in\mathbf Z_L}
   M(G,Y_x)M(C,Y_{x+d_j})$ (integer arithmetic scaled by $56^2$) and
   round to the nearest integer.
3. Search $s\in[\lceil L/8\rceil,S_A-\lceil L/8\rceil]$ for the unique
   value whose overlap vector $V(s)$ (Lemma 4.3) equals the rounded
   vector. If none or more than one, abstain; else output
   $A^sC^{m_2}A^{S_A-s}G^{m_4}$ with the certificate of §5.

**Work.** Step 1 is $O(nL)$ (imported). Step 2: precompute per-position
$M(G,\cdot),M(C,\cdot)$ once per read in $O(L)$, then $O(L)$ per lag per
read; at most $17$ lags, so $O(nL)$. Step 3 is $O(L)$ overlap
evaluations. Total worst-case $O(nL)$ for $n\ge1$, including output.

**Pair estimator.** For $1\le d<L$,
$\mathbf E\,\widehat Q_d=Q_d(G,C)$ (shift invariance and
$\mathbf E M(a,Y)=\mathbf 1[\cdot=a]$; coordinates $x,x+d$ are distinct).
Per read $T=\sum_x\xi_x$, $|\xi_x|\le\alpha^2$. Conditioning on the
latent rotation $R$: $\mathbf E[T\mid R]=Q_d(G,C)$ is constant, and given
$R$ the $\xi_x$ are independent unless their position pairs meet, i.e.
$x'\in\{x-d,x,x+d\}$; hence $\operatorname{Var}(T\mid R)\le3L\alpha^4$
and $\operatorname{Var}(T)\le3L\alpha^4$. Bernstein over $n$ reads at
deviation $n/2$ (range $2L\alpha^2$) gives
$$
\Pr[|\widehat Q_d-Q_d|\ge\tfrac12]
\le2\exp\!\big(-n/(8L(3\alpha^4+\alpha^2/3))\big)
\le2e^{-n/(33L)},
$$
since $24\alpha^4+\frac83\alpha^2=32.53\ldots\le33$ (exact, §7). At
$n\ge24000L(t+\ln L)$ the exponent is $\ge727(t+\ln L)$; the union over
$\le17$ lags is $\le34\cdot2^{-727t}\le2^{-t-2}=\delta/4$ for $t\ge3$.

**Spectrum event.** $24000(t+\ln L)\ge14000(t+2+\ln L)$ for $t\ge3$
(margin $10000(t+\ln L)-28000\ge2000$), so the imported front end is
exact with probability $\ge1-2^{-(t+2)}=1-\delta/4$.

**Theorem 2.** On the intersection of the two good events (probability
$\ge1-\delta/2\ge1-\delta$), Step 1 parses the true $(m_2,m_4,S_A)$,
Step 2 rounds to the true $Q$ vector, and Lemma 4.4 makes the true
(balanced) split the unique match; the output is $[S]$. $\square$

Remark on constants: $24000$ is dictated by the imported spectrum
front end ($14000$, with margin), not by the pair lags (which would
suffice with a constant in the hundreds). No optimality is claimed.

## 5. Self-check and Definition P status

### 5.1 Certificate and checks

The certificate is $C=(L,m_2,m_4,S_A,s^\*,(\widehat q_j))$: the parsed
parameters, the output split, and the rounded pair vector. The verifier
(recomputed from the reads in $O(nL)$) checks: (i) the spectrum parse
of §4.4 Step 1 from the *estimated* spectrum; (ii) the candidate word's
exact $9$-mer spectrum equals the estimated spectrum (automatic from
(i) by Lemma 4.2 — every split has the same spectrum — but checked
explicitly); (iii) the candidate is balanced
($s^\*\in[\lceil L/8\rceil,S_A-\lceil L/8\rceil]$,
$m_2,m_4\ge\lceil L/8\rceil$); (iv) for every grid lag, the candidate's
exact $Q_{d_j}(G,C)$ (Lemma 4.3) equals $\widehat q_j$; (v) uniqueness
of $s^\*$ in the search range. The branch outputs $(g,C)$ only if all
checks pass, else `ABSTAIN`. By construction this fits Definition V
with `VERIFY_u` = these checks at exponent $u$ (all steps $O(nL)$).

Completeness of the self-check on the home class is Theorem 2: on the
good events the true parameters pass (i)–(v) and the unique match is
the true split.

### 5.2 What is proved under Definition P

Let $H_q=\{S\in C_{506}:|S|=L\ge1600,\ S\in\mathcal H_{\mathrm{ACAG}}^{\mathrm{bal}}\}$
and $N_q(B,L,u)=24000L(u+\ln L)$ (independent of $B$).

- **(P-complete) on $H_q$: proved.** For every $u\ge3$ and $B\ge L$,
  $n\ge N_q$ gives failure $\le2^{-(u+1)}\le2^{-u}$ (spectrum at exponent
  $u+2$ needs $n\ge14000L(u+2+\ln L)$, dominated as in §4.4; pair union
  $\le2^{-(u+2)}$). Competitiveness:
  $N_q\le c_qN^*(B,L,2^{-u})$ with $c_q=2.4\times10^{12}$, using
  $N^*\ge10^{-8}L(u+\ln L)$ at $B=L$ (imported $X5$(3)) and monotonicity
  in $B$ ($X5$(1)).
- **(P-sound) on the slice $\{|S|=L\}$: proved.** For every primitive
  length-$L$ truth $S$ (any $L$; the branch abstains for $L<1600$),
  $B\ge L$, $u\ge3$, $n\ge N_q$: a wrong verified output implies failure
  of the spectrum event or of some pair rounding, probability
  $\le2^{-(u+1)}\le2^{-u}$. Indeed, on the good events the checks force
  $D(S)=D(\hat g)$ with $\hat g$ balanced ACAG; by Lemma 4.2 $S$ is an
  ACAG split $s\in[8,S_A-8]$ with the same $(m_2,m_4,S_A)$; by Lemma 4.4
  (valid for all splits) the pair vector determines $s$, so the unique
  passing candidate is $[S]$.
- **Full (P-sound): open.** For $|S|>L$ the reads are length-$L$ windows,
  the cyclic spectrum/pair statistics have window-law expectations that
  are not analyzed here, and no bound is proved. No counterexample
  (a truth $|S|>L$ on which the completed branch outputs a wrong
  verified word with probability $>2^{-u}$) is constructed either.
  With $C_0=c_q$ the slice statement is at $n\ge C_0N^*$ as required;
  the $|S|>L$ part of (P-sound) at that $C_0$ is exactly the gap.

Consequently this branch **does not discharge $X10'$**: its home class
is a proper subclass of $\{h=L\}$, and its (P-sound) clause is proved
only on the $|S|=L$ slice. In the composition of
[composition3-promise-506.md](composition3-promise-506.md) the
full-read branch is also run on truths with $|S|>L$, where Theorem 3.1''
needs (P-sound); that obligation remains open, as does $X10'$ itself.

## 6. What is proved and what is not

| Claim | Epistemic status |
|---|---|
| Remainder $=\{\neg\mathrm{R1}\}\cap(\{L<100\}\cup\{\neg(\mathrm H)\})$ modulo guard | **proved here** from audited dispatch + audit repair |
| $\mathrm{NP}_1$ is conditional (front end unproved) | **imported audit** verdicts 2g, 5b–5d |
| ACAG spectrum + realization lemmas | **proved here** (finite checks §7) |
| Overlap formula + grid injectivity (all splits) | **proved here** (finite checks §7) |
| Decoder on $\mathcal H_{\mathrm{ACAG}}^{\mathrm{bal}}$ at $24000L(t+\ln L)$, $O(nL)$, $\Pr\ge1-\delta$ | **proved here** from imported spectrum front end |
| Self-check complete on home class; (P-complete) on $H_q$ | **proved here** |
| (P-sound) on $\{|S|=L\}$ slice | **proved here** |
| (P-sound) for $\|S\|>L$; $X10'$ discharged | **open**; not claimed |
| Excursion family: spectrum + $o(L)$ lag queries insufficient | **proved here** (query-model obstruction, §3.1) |
| General $O(nL)$ lower bound; $O(nL)$ decoder for all of $\mathcal U^*$ | **open**; not claimed |

## 7. Finite verifier

`python3 docs/research/verify_506_full_read_blocks.py` (standard
library only). It checks: channel constants and the exact Bernstein
denominator $24\alpha^4+\frac83\alpha^2\le33$; the spectrum-dominance
and union-bound integer inequalities; the ACAG $9$-mer spectrum formulas
on five parameter sets; $\neg$R1 via the two $A^8$ exits; the
realization lemma by exhaustive Eulerian enumeration at scaled-down
$k=3$ (all classes are ACAG splits); the overlap formula and right-edge
corollary on random instances; grid injectivity over *all* splits
$s\in[8,S_A-8]$ on $24$ balanced parameter sets ($L=1600$–$2400$,
formula cross-checked against direct word computation); $\neg$(H) for
a balanced ACAG example and for the audit block word at $k_a=4$
(max $W=18.428>3$, exact `Fraction`); $D_h=4h$ for $h<50$ on a balanced
example; the excursion generic-lag table; an explicit excursion
obstruction instance at $L=1600$ (two balanced words sharing spectrum
and all pair counts on $15$ fractional lags); the balanced-class count
formula; and the two numeric inequalities (labelled numeric). Recorded
output 2026-12-11:

```
[ok] channel constants mu=271/300, p_ne=29/900 (exact)
[ok] pair Bernstein denominator 24*alpha^4+8/3*alpha^2=32.5311<=33 (exact 119972665/3687936)
[ok] 24000/33>=727: 24000>=727*33=23991 (exact)
[ok] spectrum dominance: 24000(t+lnL)>=14000(t+2+lnL) for t>=3 (exact margin 2000 at t=3)
[ok] union bound: 34<=2^(726t-2) for t>=3 (exact integers)
[ok] ACAG 9-mer spectrum formulas (A^9=SA-16, C^9=m2-8, G^9=m4-8, 32 boundary windows) on 5 parameter sets (exact)
[ok] ACAG: A^8 has non-loop exits A^8C and A^8G, so R1 fails (exact)
[ok] realization lemma at k=3: exhaustive Eulerian enumeration, 12 classes total, all ACAG splits s=2..SA-2 (exact finite)
[ok] pair formula Q_(m4+x)(G,C)=overlap([x,x+m4),[s,s+m2)) on 981 random instances (exact)
[ok] right-edge formula Q=e-x on [e-a,e] in 2484 instances (exact)
[ok] grid-lag injectivity over ALL splits s in [8,SA-8] on 24 balanced parameter sets, L=1600..2400 (exact finite; formula cross-checked vs direct)
[ok] ACAG (100, 120, 110, 130): max W_d=433.00>L/10=46.0 at k_a=7, so not (H) (exact Fraction)
[ok] audit block word A^9CA^9GA^9T at k_a=4: maxW=18.428>3 (exact Fraction; reproduces dispatch-audit finding)
[ok] ACAG balanced example: D_h=4h>=4 for h=1..49 (< min block), so no total-defect-1 period h<L/8 (exact)
[ok] excursion generic-lag table (Q_AA=L-6, Q_A,X=Q_X,A=1, marker-marker=0 off distance set) in 5358 lag instances (exact)
[ok] excursion obstruction instance L=1600: two balanced words (200, 200, 1197) vs (200, 237, 1160) share 9-mer spectrum and all pair counts on 15 fractional lags, distinct rotation classes (exact)
[ok] balanced ACAG class count = C(L-4*ceil(L/8)+3,3) for L=64,100,160 (exact enumeration)
[ok] numeric: L/40>=ceil(ln L) for L=1600..20000 grid (floating point, evidence only)
[ok] numeric: sqrt(L/lnL)<L/8 for L>=2000 grid (floating point, evidence only)
OK: all full-read blocks checks passed
```

The computations are evidence for the finite instances only; the
all-parameter statements are the proofs above.

## 8. Limitations

- The decoder covers one pattern family (four balanced blocks, letters
  $A,C,A,G$). Balanced words with more blocks, other letter patterns,
  unbalanced blocks, single-letter markers (excursions), and general
  words in $\mathcal U^*(L)$ are not decoded in $O(nL)$ here.
- $L\ge1600$ is an explicit range restriction (grid spacing, floor
  effects, $\neg$(H) margin); small-$L$ block words are left to the
  dispatch/enumeration branches.
- Full (P-sound) for $|S|>L$ is open (§5.2); the branch does not
  discharge $X10'$, and no milestone is claimed complete.
- The excursion obstruction is for the spectrum + adaptive lag-query
  route; it is not a lower bound against arbitrary $O(nL)$ algorithms,
  and the convolution-based $O(nL\log L)$ route is unaffected.
- The spectrum front end and alignment/dispatch facts are imported at
  their audited statements, including the work-guard/sum-hypothesis
  caveat; they are not re-proved here.

## 9. Ledger

- **Question.** For $B=L$ at exactly $\varepsilon=1/20$ with
  $n=CL(t+\ln L)$: (1) characterize exactly the primitive length-$L$
  words covered by neither R1, nor (H), nor the near-periodic branch;
  (2) decode as much of the remainder as possible in worst-case $O(nL)$
  with probability $\ge1-\delta$, with explicit constants, starting with
  run/block-structured words; (3) give a self-check complete on its
  home class and state exactly what is proved about soundness outside
  it under Definition P.
- **Result.** (1) The remainder is $\mathcal U(L)$ of Theorem 1 (with
  the conditional $\mathrm{NP}_1$ layer separated, since its read-based
  front end is unproved in the audit); it contains explicit
  $\Theta(L^3)$ balanced four-block and $\Theta(L^2)$ balanced excursion
  classes. (2) A proved $O(nL)$ decoder at $n=24000L(t+\ln L)$ for the
  balanced four-block class $\mathcal H_{\mathrm{ACAG}}^{\mathrm{bal}}$:
  the spectrum gives all block parameters except one split, and $\le17$
  grid-lag pair counts at $d=m_4+x_j$ determine the split by interval
  overlaps; the sharp count suffices with explicit Bernstein constants.
  For single-letter-marker excursions, a rigorous adversary obstruction
  shows spectrum + $o(L)$ lag queries cannot suffice (scope stated in
  §3.1). (3) A self-check (spectrum parse + candidate spectrum + pair
  vector + uniqueness) that is complete on the home class; (P-complete)
  on $H_q$ and (P-sound) on the $\{|S|=L\}$ slice are proved, full
  (P-sound) for $|S|>L$ is open, and $X10'$ is not discharged.
- **Epistemic class.** Analytical research note with exact finite
  verification. Lemmas 4.1–4.4, Theorems 2–4 and the §5 status arguments
  are proved here; spectrum, dispatch coverage, near-periodic audit
  verdicts and $X5$ bounds are imported audited facts; finite checks
  are evidence only; the $|S|>L$ soundness and general $O(nL)$
  decodability/lower bounds are open.
- **Assumptions.** Exactly $\varepsilon=1/20$ symmetric substitution;
  primitive circular truth; $h=B=L$ for decoding claims; $L\ge1600$ and
  balanced blocks for the home class; $n$ iid uniform-start oriented
  reads; word-RAM with $\Omega(\log n)$-bit words; imported front end
  and $X5$ at their audited statements.
- **Evidence.** Proofs in §§2–5; verifier output in §7 (exact spectrum
  and overlap formulas, exhaustive scaled realization enumeration,
  grid injectivity over all splits on 24 instances, exact-$W$ checks
  including the audit block word at $k_a$, excursion generic-lag table
  and obstruction instance, exact Bernstein constants).
- **Failed approaches.** Fractional-lag pair counts for excursions:
  $Q_d(A,A)=L-6$ at every non-distance lag, so $O(1)$ fractional lags
  carry no split information (the $A$-density saturation); cumulative
  windowed marker-pair counts drown the single true pair in
  $\Theta(L\cdot W)$ noise pairs at the sharp count. Spectrum-only
  inversion fails by the split ambiguity (Lemma 4.2). Alignment fails
  by $\neg$(H). A general $O(nL)$ impossibility was not proved and is
  not claimed: the all-lag route is $O(nL\log L)$ known, $O(nL)$ open
  (convolution conjecture, labelled).
- **Recommended next packet.** (i) Independent audit of this note
  (especially Lemmas 4.3–4.4 and the §5.2 slice argument). (ii) Extend
  the overlap/grid method to balanced words with more blocks or other
  repeated-letter patterns, or prove where it breaks. (iii) Decide the
  balanced excursion family in $O(nL)$ by a non-lag-query statistic, or
  extend the adversary obstruction to triples/other $O(nL)$-computable
  statistics. (iv) Close the $|S|>L$ (P-sound) gap for block branches
  (window-law expectations of the cyclic statistics).
- **Branch and commit.** `research/506-s49-blblock-20261211`; this note
  and `verify_506_full_read_blocks.py` at the commits shown by
  `git log -1` on the branch.
