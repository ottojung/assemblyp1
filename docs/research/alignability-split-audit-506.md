# Independent audit of the alignability-split note (#506)

Status: **independent audit**, session 49, 2026-12-11, branch
`research/506-s49-bd4audit-20261211`. The audited packet is
`docs/research/alignability-split-full-read-506.md` together with
`docs/research/verify_506_s49_bldecode4.py` at commit `a00a92a` of
`origin/research/506-s49-bldecode4-20261211`. The audited branch was not
edited. This is an audit of a research note: it settles no milestone, makes
no Lean claim, and changes no goal.

Controlling plan: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(owner directive 2026-12-08; exactly 5% symmetric substitution). The scope
lock is the one stated there: primitive circular truths of unknown length
$h\ge L\ge2$ with singleton own-length $L$-spectrum fibre, branching allowed,
$n$ iid uniform-start oriented reads of common length $L$, the estimator
receiving neither $h$ nor $B$. This audit stays on the $B=L$ branch ($h=L$),
which is the branch the audited note treats.

Context notes read and used: the audited $B=L$ decoder note
[linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md)
and its audit [linear-time-full-read-decoder-audit-506.md](linear-time-full-read-decoder-audit-506.md),
the sharp-rate note [full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md)
and its audit [full-read-nstar-sharp-audit-506.md](full-read-nstar-sharp-audit-506.md)
($10^{-8}L(t+\ln L)\le N^*(L,L)\le15000L(t+\ln L)$). The audited
alignability note is not on this branch, so it is named here in code font
only.

Companion bounded verifier:
[verify_506_s49_bd4audit.py](verify_506_s49_bd4audit.py) (standard library
only; exact `Fraction`/integer arithmetic except where a line is labelled
numeric). Recorded output is in §7.

## 0. Summary of verdicts

| # | Claim | Verdict |
|---|---|---|
| A1 | Setting, exact constants $\mu=271/300$, $p_0=29/300$, $p_\ne=29/900$, $\beta=29/813$, and identity (1.1) | **PASS** |
| A2 | Lemma 1.2: $k$-spaced matching count MGF and its two Chernoff tails | **PASS** |
| A3 | Tail bound (2.2) $\le1/20$ under the displayed hypothesis (H), $\max_{d\ne0}W_d\le L/10$ | **PASS with a stated repair**: the derivation uses $\sum_{e\ne0}m_e\le m_0/10$, which is the *sum* hypothesis, not (H). With only (H) the union over the $L-1$ shifts gains a factor $(L-1)$; the bound is still $\le1/20$ (worst $0.0487$ at $L=100$, exact) |
| A4 | "The reference read needs no special treatment" | **PASS with a repair**: read $1$ is always placed at offset $0$ ($M_0=L$ is maximal); the tail analysis applies to $j\ge2$ |
| A5 | Majority step and union over positions/letters | **PASS with an arithmetic repair**: the gap is $1003/1200$, not $4007/4800$; both exceed $0.8$ |
| A6 | $\beta^{k(1-\varphi_e)}\le1/10\Rightarrow 1-\varphi_e\le0.7/k$, hence $\varphi_e\le1-0.7/k$ | **FAIL as printed** (direction reversed): the correct conclusion is $1-\varphi_e\ge0.6907\ldots/k$. The line is not used downstream, so nothing else depends on it |
| A7 | $n=O(t+\ln L)$ reads is consistent with the audited $N^*\ge10^{-8}L(t+\ln L)$ | **PASS (no conflict)**: (H) is a promise subclass and its hard excluded words include the lower-bound family |
| A8 | Corollary A′: worst-case $O(nL)$ time and error $\le2\delta$ under (H) plus $\sum_{d\ne0}W_d\le L/10$ | **PASS with repairs** (A4; the mean is $1.1nL\mu$) |
| B1 | Proposition B1: repeated substring $\Rightarrow W_d\ge m-k+1$ | **PASS** |
| B2 | Proposition B2: $d$-periodic off $r$ defects $\Rightarrow W_d\ge L-2kr$ | **PASS** |
| B3 | Proposition B3: $A^{L-1}C$ has flat alignment profile | **PASS** |
| B4 | Proposition B4: run words have $(r-1)!$ rotation-class realizations of one $k$-mer spectrum | **PASS** |
| C1 | Folding invariants: $r=1$ determines $[S]$; $r\ge2$ leaves the defect differences | **PASS** (the "pairwise differences" wording needs a label caveat) |
| C2 | Folding recovery in $O(nL)$ time from $n=O(L(t+\ln L))$ reads, as a *proved* proposition | **FAIL as proved**: it is an explicit proof sketch; the read alignment, the defect-residue detection and the error bounds are not derived |
| D1 | Dispatch covers (H) $\cup$ the $9$-mer-rigid class | **FAIL** |
| D2 | *Corrected* dispatch: covers (H) $\cup$ the out-degree-$1$ class, $O(nL)$ | **PASS with repairs**: the error is $\le3\delta$ by the union bound (spectrum, branch statistics, guard), not $1-2\delta$ unless the guard is assumed not to fire |
| D3 | Exact uncovered set is $\{W_{\max}>L/10\}\cap\{\text{$9$-mer graph non-rigid}\}$ | **FAIL**: the correct proof-level set is $\{W_{\max}>L/10\}\cap\{\text{out-degree}\ne1\}$ (and the abort set under (H)); it contains $A^{L-1}C$, which is rigid |
| E1 | Imported facts and the convolution conjecture are labelled | **PASS with the C2/D repairs** |

The central statistical inequality (Theorem A) survives with small repairs:
the constants are right, the tail bound is correct after the hypothesis
repair, and the read count $n=O(t+\ln L)$ is not in conflict with the sharp
lower bound. The dispatch's coverage claim and the "proved" status of the
folding recovery are the two real failures.

## 1. Method

- Read the audited note and its verifier at `a00a92a`, the two context
  notes and their audits on `origin/optimal-noisy`, and the controlling
  scope lock.
- Re-derived every claim by hand from the definitions: the channel
  constants, the $k$-mer matching identity, the $k$-spaced MGF, the tail
  bound and the union bounds, the majority step, the lower-bound
  consistency, Propositions B1–B4, the folding invariants, and the
  dispatch.
- Wrote a fresh finite verifier, [verify_506_s49_bd4audit.py](verify_506_s49_bd4audit.py),
  not importing the audited one: exact channel algebra, the corrected tail
  bound, the majority-gap arithmetic, the $\varphi_e$ direction, B1–B4,
  the folding invariants, Eulerian rigidity of $A^{L-1}C$, and the
  lower-bound consistency.
- Ran additional seeded end-to-end simulations of the alignment decoder
  (evidence only) at $L=100,\dots,250$ and on $A^{199}C$.
- Labels: **proof** (written argument re-derived here), **verified finite**
  (exact bounded computation, evidence only), **numeric** (floating
  point), **conjecture** (no proof).

## 2. Theorem A and Corollary A′

### 2.1 Constants and the matching identity

Recomputed exactly: $\mu=\sum_yK(u,y)^2=(19/20)^2+3(1/60)^2=271/300$,
$p_0=1-\mu=29/300$, $p_\ne=\sum_yK(u,y)K(v,y)=(19/20)(1/60)+(1/60)(19/20)+2(1/60)^2=29/900$,
and $\beta=p_\ne/\mu=29/813=0.03567\ldots$. For independent noisy copies of
clean letters $u,v$, $\Pr[Y=Y']=\mu\beta^{\mathbf 1[u\ne v]}$; multiplying over
a $k$-window gives $\Pr[\text{noisy windows equal}]=\mu^k\beta^{H_k(x,d)}$.
The verifier checks this by exact enumeration at $L=5$, $k=2$ for all
$x,d$. **PASS.**

### 2.2 The $k$-spaced MGF

Lemma 1.2 is correct. Splitting $M=\sum_rS_r$ by residues, each $S_r$ is a
sum of independent Bernoullis with mean $m_r$; from
$1-p+pe^\lambda\le e^{p(e^\lambda-1)}$ one gets
$\mathbf Ee^{\lambda(S_r-m_r)}\le e^{m_r(e^\lambda-1-\lambda)}$, and
multiplication gives the claim with total mean $m$. The two Chernoff
optimisations are standard. (The MGF inequality holds for every real
$\lambda$, not only $\lambda>0$ as the note writes; the lower tail uses
$\lambda<0$.) In the application, for a read independent of
the reference, windows at distance $k$ are disjoint on both sides, so the
residue classes are independent whenever $2k\le L$ (true for $L\ge100$).
**PASS.**

### 2.3 The tail bound (2.2): a hypothesis gap

The displayed bound is

$$
p_0\le e^{-x}+\Big(\frac e5\Big)^\theta,\qquad
x=\frac{(m_0-\theta)^2}{2m_0},\quad \theta=\lceil m_0/2\rceil,\quad m_0=L\mu^k .
$$

The lower-tail term is right. The upper-tail term uses
$\sum_{e\ne0}m_e\le m_0/10$. But (H) as displayed is
$\max_{d\ne0}W_d\le L/10$, which gives only $m_e\le m_0/10$ for each of the
$L-1$ shifts, hence $\sum_{e\ne0}m_e\le(L-1)m_0/10$, not $m_0/10$. The
inequality $\sum_em_e^\theta\le(\sum_em_e)^\theta$ therefore produces an
extra factor $L-1$; the correct term is
$(L-1)(e/5)^\theta$, not $(e/5)^\theta$.

**Repair.** Either (i) state (H) with the sum,
$\sum_{1\le d<L}W_d\le L/10$ (which is what the time corollary already
assumes), or (ii) keep the max and use
$p_0\le e^{-x}+(L-1)(e/5)^\theta$. Both are $\le1/20$: the exact check over
$100\le L\le400$ gives worst $0.0487$ at $L=100$ in either form, and for
$L\ge400$ one has $m_0\ge110$, so $\theta\ge55$, $x\ge13.25$, and
$(L-1)(e/5)^\theta<e^{-47}$. My verifier checks this independently. The
audited verifier's check of (2.2) silently assumes the sum
hypothesis. **PASS with repair.**

Note also that the sum hypothesis is strictly stronger than (H): a random
primitive word at $L=100$ has $\sum_{d\ne0}W_d\approx16.7>10=L/10$ (computed),
while it satisfies (H). So the $O(nL)$-without-abort guarantee is genuinely
conditional, not a consequence of (H).

### 2.4 The reference read

For $j=1$ the read is the reference itself, so $M_0=L$ is maximal and
$d_1=0=d_1^*$ always. But for $d\ne0$ the two compared windows come from the
same read and may overlap; the claimed $\mathbf EM_{d^*+e}=\mu W_e$ and the
$k$-spaced independence are not valid for $j=1$. They are valid for $j\ge2$,
where read and reference are independent. **Repair:** handle $j=1$
separately (it never fails) and apply the tail analysis to $j\ge2$. This is
one line, but it is missing.

### 2.5 The majority step

With $p_0\le1/20$, a correctly placed read votes the true letter with
probability $19/20$, a wrongly placed one with probability at most
$\varphi_e19/20+(1-\varphi_e)/60\le19/20$, and any fixed wrong letter with
probability at most $p_0+1/60$. Hence per read

$$
\Pr[\text{true}]\ge(1-p_0)\frac{19}{20},\qquad
\Pr[\text{fixed wrong}]\le p_0+\frac1{60},
$$

and the gap is at least
$(19/20)^2-1/20-1/60=1003/1200=0.8358\ldots>0.8$. The note prints
$4007/4800$, which is $1003/1200-1/960$; the fraction is wrong but the
bound "$>0.8$" is right. Hoeffding with deviation $0.4$ gives per-position,
per-letter failure $e^{-0.08n}$, and the union over $3L$ events is
$3Le^{-0.08n}\le\delta$ for $n\ge500(t+\ln L)$ since
$40(t+\ln L)\ge t\ln2+\ln(3L)$. **PASS with the arithmetic repair.**

The vote probabilities are used conditionally on the estimated offsets.
This is legitimate: offsets are functions of individual reads, reads are
independent, and the per-read bounds are uniform over the offset.

### 2.6 The $\varphi_e$ line

From Lemma 1.3, $W_e\ge L\beta^{k(1-\varphi_e)}$; with $W_e\le L/10$ this gives
$\beta^{k(1-\varphi_e)}\le1/10$, hence
$1-\varphi_e\ge\log_\beta(1/10)/k=0.6907\ldots/k$, and
$\varphi_e\le1-0.6907\ldots/k$. The note writes $1-\varphi_e\le0.7/k$ and
$\varphi_e\le1-0.7/k$, reversing the inequality (the check
$\beta^{0.7}<1/10$ is true but the implication runs the other way). This is
harmless: the subsequent bound $\varphi_e19/20+(1-\varphi_e)/60\le19/20$
holds for every $\varphi_e\in[0,1]$. **FAIL as printed, unused.**

### 2.7 $n=O(t+\ln L)$ versus $N^*\ge10^{-8}L(t+\ln L)$

There is **no conflict**, and neither side is wrong.

- $N^*(L,L,\delta)\ge10^{-8}L(t+\ln L)$ (audited sharp note) is a minimax
  lower bound over the whole $B=L$ class of primitive length-$L$ truths.
- Theorem A's estimator is guaranteed only on the promise class (H), a
  proper subclass.
- The lower bound's hard families are outside (H). For the one-defect pair
  $A^{L-1}C,A^{L-1}G$, Proposition B3 gives $W_d\ge L-2k$ for every $d$, so
  $\max_dW_d>L/10$ for every $L\ge10$; my verifier also checks
  $\max_dW_d>L/10$ for $A^{L-1}C$ at $L=100,101,200,1000$. The two-defect
  spacing family is excluded the same way for $L\ge100$ (B2 with $r=2$ gives
  $W_1\ge L-4k>L/10$).

A promise-restricted algorithm may legitimately use far fewer reads; the
promise, not the algorithm, is doing the work. For completeness, even if
one misread Theorem A as covering the full class, the constants
$500(t+\ln L)$ and $10^{-8}L(t+\ln L)$ only clash for $L>5\cdot10^{10}$;
in that hypothetical the lower bound would be the correct side, because it
is proved for the full class and Theorem A would have silently dropped the
promise. As stated, both are consistent.

### 2.8 Corollary A′

Under (H) and $\sum_{d\ne0}W_d\le L/10$ the total vote count has mean
$n\mu(L+\sum W_d)\le1.1nL\mu$. Splitting pairs into $k^2$ residue classes
gives independent indicators per class for $j\ge2$ (the $j=1$ read
contributes at most $L$ pairs and is negligible), so Lemma 1.2 applies. At
the cap $1000nL$ the Bernstein exponent is $\approx1494nL$, hence the guard
fires with probability at most $e^{-1494nL}\le\delta$. On the complement
the time is capped and Theorem A applies. The $(j=1)$ repair of §2.4 is
still needed for the statistical part. **PASS with repairs.**

Without the sum hypothesis the guard still caps the worst-case time, but
the abort probability is bounded only through the actual mean
$\mu n\sum_dW_d$, which can exceed the cap for large $L$ under (H) alone
(the note says this). No success guarantee is claimed there, correctly.

## 3. Proposition B

### 3.1 B1 and B2

B1: $m-k+1$ windows inside a repeated arc of length $m$ have $H_k=0$, each
contributing $1$. B2: if $S_{x+i}\ne S_{x+i+d}$ then $x+i$ or $x+i+d$ lies in
the defect set $E$; for each of the $k$ offsets at most $2r$ positions $x$
are covered, so $\sum_xH_k(x,d)\le2kr$ and
$W_d=\sum_x\beta^{H}\ge\#\{H=0\}\ge L-2kr$. Both are correct; my verifier
rechecks them on exact examples. The consequences
$m\le L/10+k-1$ and $2kr\ge9L/10$ follow by (H). **PASS.**

### 3.2 B3

For $S=A^{L-1}C$, at most $2k$ windows meet the $C$, so $H_k(x,d)=0$ for at
least $L-2k$ values of $x$ and $W_d\ge L-2k$ for every $d\ne0$. The expected
vote at offset $d$ is $\mu W_d$ when read and reference are independent, so
$\mathbf EM_d\ge\mu(L-2k)$ while $\mathbf EM_{d^*}=\mu L$; for $L\ge4k$ the
ratio is at least $1/2$. (For the reference read the same inequalities hold
trivially.) **PASS.** The conclusion is about the expected profile; a
seeded simulation at $L=200$ with $n=500(t+\ln L)$ failed to recover the
class for $t=3,5$, as expected, but that is evidence, not proof.

### 3.3 B4

For $S=A^{m_1}B_1\cdots A^{m_r}B_r$ with $m_i\ge k$ and distinct pairs
$(m_i,B_i)$, every length-$k$ window is either $A^k$ or $A^jB_iA^{k-1-j}$
with $0\le j<k$, and each such window occurs once per $B_i$ and $j$ because
the neighbouring $A$-runs have length $\ge k-1$. The spectrum therefore
depends only on the multisets $\{m_i\}$ and $\{B_i\}$. Reordering the pairs
cyclically gives $(r-1)!$ words; they are primitive because each $B_i$
occurs once, and they lie in distinct rotation classes because a rotation
would have to match each $(m_i,B_i)$ pair. **PASS.** (The note says "the
$(r-1)!$ cyclic orders", i.e. at least that many realizations; the verifier
checks $r=3,4$.)

## 4. Proposition C

### 4.1 The invariants (PASS)

Suppose $d\mid L$ and $S_x=W_{x\bmod d}$ off the defect set $E$, $|E|=r$.

- **$r=1$.** Given $W$ up to rotation, $e\bmod d$ and the defect letter $a$,
  every consistent word is a rotation of $S$: if $W'$ is $W$ rotated by
  $s$ and $e'\equiv e-s\pmod d$, then the rotation of $S$ by $e-e'$
  (which is $\equiv s\pmod d$) has period word $W'$ and defect at
  $e'$. The argument is exhaustive over small $d,L$ in the verifier (183
  cases). $[S]$ is determined. **PASS.**
- **$r\ge2$.** Rotations by multiples of $d$ preserve $W$ and the residues
  and move all defects by the same amount, so the classes are exactly the
  lifts modulo a common shift, and the (labelled, directed) differences
  $e_i-e_j\bmod L$ separate them. **PASS**, with a caveat: the multiset of
  differences *without* labels does not separate configurations. In
  $\mathbf Z_7$ the sets $\{0,1,3\}$ and $\{0,2,3\}$ are homometric (same
  unordered difference multiset) but not rotations. The intended invariant
  must keep the defect labels (which folding does observe).

### 4.2 The recovery algorithm (not proved)

The note's proof sketch claims: fold each read mod $d$; try all $d$ shifts
at cost $O(d^2)$ per read; majority per residue; defect residues appear as
consistent outliers; per-residue error $e^{-\Omega(L/d)}$. Several steps are
not derived:

- the alignment is circular: to choose a read's shift one needs $W$, and to
  estimate $W$ one needs aligned reads. No bootstrap or error analysis is
  given.
- at a defect residue the defect letter is a minority of fraction
  $d/L\le1/\sqrt L$, which for large $L$ is far below the 5% substitution
  noise; "consistent outliers" needs a test and a sample-size calculation
  that are not provided.
- the displayed per-residue error $e^{-\Omega(L/d)}$ does not mention $n$.

So the structural statement (what would be determined if $W$ and the
residues were known) is proved, but the algorithmic recovery is a sketch.
The §6 table's label "proved here conditionally on $d$" is too strong; it
should be "sketch; open". Also, finding $d$ is explicitly not solved, so
even the conditional statement has no input. **C1 PASS, C2 FAIL as proved.**

## 5. Dispatch

### 5.1 Rigidity is not the same as out-degree one

The algorithm runs the Eulerian decoder only when **every vertex has
out-degree 1** (the sufficient condition of Definition 1.1 in the decoder
note). It does not test rigidity. The note nevertheless claims coverage of
"the $9$-mer-rigid class".

Counterexample: $S=A^{L-1}C$, $L\ge10$, $k=9$. Its $9$-mer multigraph is
Eulerian, and every Eulerian realization is a word with one $C$ and $L-1$
$A$'s, hence a rotation of $S$: it is $9$-mer **rigid**. My verifier enumerates
all Eulerian circuits for $L=10,\dots,14$ and finds exactly one rotation
class each time. But the vertex $A^8$ has out-degree $L-8\ge2$, so the
dispatch sends $S$ to the alignment branch, where (H) fails and B3 proves the
profile is flat. A seeded simulation at $L=200$ indeed fails to recover the
class. So the dispatch does **not** cover all rigid truths, and
$A^{L-1}C$ is a witness. (The decoder note's rigidity claim about
$A^{L-1}C$ is correct; the dispatch conflates it with the out-degree test.)

### 5.2 The corrected statement

- Covered by proof: (H) truths via alignment (Theorem A, at $n\ge500(t+\ln L)$,
  with the §2 repairs and no guard abort), and out-degree-$1$ truths via
  Euler (spectrum exact w.p. $\ge1-\delta$, then unique realization).
- Error probability on the union of (H) and the out-degree-$1$ class: charge
  the spectrum failure ($\delta$), the branch's statistical failure
  ($\delta$) and the guard ($\delta$) separately. The union bound is
  $1-3\delta$ under the sum hypothesis; the note's $1-2\delta$ (and its
  §5 "$1-\delta$ per case") is justified only if the guard is assumed not
  to fire, and the §5 per-case statement also ignores the spectrum failure
  when a truth can take either branch.
- Exact uncovered set for the proof:
  $\{W_{\max}>L/10\}\cap\{\text{out-degree}\ne1\}$, together with (H)
  truths on which the guard aborts. The note's
  $\{W_{\max}>L/10\}\cap\{\text{non-rigid}\}$ is too small, and its claim
  that it "contains $A^{L-1}C$" contradicts its own definition (that word is
  rigid) while being true for the corrected set.
- Time: $O(nL)$ for the spectrum branch; $O(nL)$ for alignment under the sum
  hypothesis, else $O(nL)$ plus matching work with the guard. The dispatch's
  "$O(nL)$" is therefore conditional as stated.

**D1 FAIL; D2 PASS with repairs; D3 FAIL.**

The dispatch is also not defined for $L<9$ (cyclic $9$-mers); those lengths
are already fully decoded by the decoder note, but the restriction should be
stated.

## 6. Labels, imports and the conjecture

- The audited note labels the decoder note's A1/A2 as imported, the
  convolution obstruction as a conjecture, and the alignment flatness as
  proved. That is accurate except for the two items above: Proposition C's
  recovery is presented as proved in the §6 table, and the dispatch's
  rigidity coverage is presented as proved.
- The standard convolution conjecture is not used as a theorem; §4.2 says
  "no $O(L)$-time length-$L$ convolution is known". The $O(nL\log L)$ FFT
  route is an upper bound. No unproved lower bound is asserted.
- The note's statement "the exact $k$-mer spectrum ... no spectrum-only
  inversion can be uniform" is an obstruction to a method, correctly
  labelled, not a lower bound for all algorithms.
- The note does not claim milestone completion, a selector, $B>L$, or a
  general lower bound. That is correct.

## 7. Finite verifier

`python3 docs/research/verify_506_s49_bd4audit.py` (standard library only).
It checks independently of the audited script: the exact channel constants
and identity (1.1); the exponential bounds used in the tail; the tail bound
both under the sum hypothesis and under the max-only repair for
$L=100,\dots,400$, plus the $L\ge400$ monotonicity reduction; the majority
gap arithmetic; the direction of the $\varphi_e$ implication; Propositions
B1, B2 and B3; the run-word spectrum ambiguity of B4 for $r=3,4$; the
$r=1$ folding invariant exhaustively on small instances; the $r=2$ lift
ambiguity; the rigidity of $A^{L-1}C$ by Eulerian enumeration together with
its out-degree $L-8$; and the lower-bound consistency. Recorded output
2026-12-11:

```
[ok] channel constants: mu=271/300, p0=29/300, p_ne=29/900, beta=29/813 (exact)
[ok] e < 2.7183; e^-x <= (1+x/2)^-2; e^-x <= 1-x+x^2/2 on [0,3]
[ok] tail (2.2) <= 1/20: sum-hypothesis worst 0.0487 at L=100; max-only repair worst 0.0487 at L=100; L>=400 by m0>=110
[ok] majority gap (19/20)^2-1/20-1/60 = 1003/1200 > 0.8 (note prints 4007/4800, short by 1/960)
[ok] beta^(0.7) < 1/10, so beta^{k(1-phi)} <= 1/10 gives 1-phi >= 0.6907/k (note's <= 0.7/k is reversed; unused downstream)
[ok] Propositions B1 (repeat) and B2 (period with r defects) on exact examples
[ok] A^(L-1)C: W_d >= L-2k for every d, L=4..60 (exact); flat within factor 2 for L>=4k
[ok] B4 run words: all permutations share one k-mer spectrum and fall in (r-1)! rotation classes; primitive
[ok] r=1 folding invariant: every word with (W up to rotation, e mod d, letter) is a rotation (183 cases)
[ok] r=2 folding: residues mod d leave the lift ambiguity; the pairwise difference mod L separates the examples
[ok] dispatch gap: A^(L-1)C is 9-mer rigid (L=10..14) but has out-degree L-8 at A^8, so the out-degree test sends it to alignment (which is flat); out-degree 1 => unique Eulerian word
[ok] lower-bound consistency: the hard families violate (H); (H) nonempty; 500(t+lnL) >= 1e-8 L(t+lnL) for L<=5e10 anyway
[ok] identity (1.1): P(noisy windows equal) = mu^k beta^H, exact enumeration L=5, k=2
[ok] windows at distance k are disjoint for 2k<=L (residue classes independent)
OK: all bd4audit checks passed
```

The audited verifier also passes as shipped (I ran it), but its tail check
uses the sum hypothesis and its rigidity check does not test the dispatch.
The computations are evidence for the finite instances only; the
all-parameter statements are the proofs above.

## 8. Limitations of this audit

- I did not re-prove the imported sharp-note uniqueness theorem or the
  decoder note's front end; I re-derived the uses made of them and checked
  their constants.
- The finite checks are evidence, not proof; the end-to-end simulations are
  seeded and bounded.
- No statement is made about $B>L$, about a length selector, about the
  double-strand read model, or about milestone completion.
- Proposition C's algorithmic part is judged incomplete, not false; I did
  not find a counterexample to the recovery claim.

## 9. Ledger

- **Question.** Is the alignability-split note correct in (1) Theorem A at
  $n=O(t+\ln L)$ reads under (H), including the constant $29/813$, the tail
  and union bounds, and consistency with the audited $B=L$ lower bound;
  (2) Proposition B; (3) Proposition C; (4) the dispatch; (5) the labelling
  of imports and conjectures?
- **Result.** Mostly yes with repairs: Theorem A passes after (i) using the
  sum hypothesis or adding the factor $L-1$ to the false-offset union
  bound, (ii) handling the reference read separately, and (iii) fixing two
  arithmetic slips; $n=O(t+\ln L)$ does not conflict with
  $N^*\ge10^{-8}L(t+\ln L)$ because (H) is a promise subclass excluding the
  lower-bound family. B1–B4 pass. Proposition C's invariant part passes,
  its recovery algorithm is a sketch and fails as a proved claim. The
  dispatch fails as stated: it covers the out-degree-$1$ class, not the
  rigid class, and $A^{L-1}C$ is rigid but sent to the failing alignment
  branch; the correct uncovered set is
  $\{W_{\max}>L/10\}\cap\{\text{out-degree}\ne1\}$ plus guard aborts.
- **Epistemic class.** Analytical audit of a research note (re-derivation),
  with exact bounded computations as supplementary evidence; no Lean, no
  formalization.
- **Assumptions.** Exactly $\varepsilon=1/20$ symmetric substitution;
  primitive circular truth; $h=B=L$; $n$ iid uniform-start oriented
  single-strand reads; word-RAM with $\Omega(\log n)$-bit words; (H) or the
  sum hypothesis where stated.
- **Evidence.** Re-derived proofs in §§2–5; the companion verifier's exact
  checks in §7; seeded end-to-end simulations (evidence only).
- **Failed approaches.** In the audited note: the tail derivation from (H)
  alone, the coverage of the rigid class by an out-degree test, and the
  folding recovery proof. In this audit: my first Eulerian enumerator was
  wrong (I passed the last letter instead of the de Bruijn suffix), which
  briefly suggested $A^{L-1}C$ was non-rigid; the corrected enumeration
  shows it is rigid, which is what makes it a dispatch counterexample. My
  first exponential upper-bound check was numerically inadequate at
  $x\approx14.7$; the inequality $(1+x/2)^2\le e^x$ is proved instead.
- **Recommended next packet.** (i) Prove the folding recovery (alignment
  bootstrap, defect detection at fraction $d/L$, sample-size bounds) or
  reduce it to the all-lag correlation barrier; (ii) close the dispatch gap
  by testing rigidity (or by proving that out-degree $\ne1$ forces
  non-rigidity on the (H) complement) and characterize the exact uncovered
  set; (iii) extend Theorem A's $O(nL)$-without-abort guarantee beyond the
  sum hypothesis.
- **Branch and commit.** `research/506-s49-bd4audit-20261211`; this note and
  `verify_506_s49_bd4audit.py` at the commit shown by `git log -1` on the
  branch.
