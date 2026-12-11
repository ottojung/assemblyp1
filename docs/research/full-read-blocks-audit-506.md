# Independent audit of the $B=L$ block-family note (#506)

Status: **independent audit**, session 49, 2026-12-11, branch
`research/506-s49-blkaudit-20261211`. The auditor did not write the
audited note. The audited object is
`docs/research/full-read-blocks-506.md` together with
`docs/research/verify_506_full_read_blocks.py` on
`origin/research/506-s49-blblock-20261211`: the note at commit `138f1c33`
and the verifier at `69f3c561`. The audited branch was not edited. This
is an audit of a research note: it settles no milestone, makes no Lean
claim, and changes no goal.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506, milestone 2; exactly
$\varepsilon=1/20$ symmetric substitution; primitive circular singleton
own-length $L$-spectrum fibre truths of unknown length $h\ge L\ge2$;
branching allowed; $n$ iid uniform-start oriented reads of common length
$L$; the estimator gets neither $h$ nor $B$; target
$N_A\le C\,N^*(B,L,\delta)$ uniformly in $B\ge L$ and $0<\delta\le1/8$;
worst-case word-RAM $O(nL)$ for $n\ge1$, including preprocessing and
output). This audit stays on the $B=L$ branch ($h=L$).

Context notes read and used, at their audited statements:
[full-read-dispatch-506.md](full-read-dispatch-506.md) with
[full-read-dispatch-audit-506.md](full-read-dispatch-audit-506.md)
(R1, (H), the work guard, the exact complement);
[near-periodic-repair-506.md](near-periodic-repair-506.md) with
[near-periodic-repair-audit-506.md](near-periodic-repair-audit-506.md)
(verdicts 2g and 5b–5d on read-based selection and Definition P);
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (Definitions P
and V, obligation $X10'$);
[linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md)
with [linear-time-full-read-decoder-audit-506.md](linear-time-full-read-decoder-audit-506.md)
(the $9$-mer spectrum front end, $A1$–$A5$ PASS);
[alignability-split-full-read-506.md](alignability-split-full-read-506.md)
with [alignability-split-audit-506.md](alignability-split-audit-506.md)
(alignment under (H), Propositions B1–B4);
[full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md) with
[full-read-nstar-sharp-audit-506.md](full-read-nstar-sharp-audit-506.md)
($10^{-8}L(t+\ln L)\le N^*(L,L,\delta)\le15000L(t+\ln L)$).

Companion bounded verifier:
[`verify_506_full_read_blocks_audit.py`](verify_506_full_read_blocks_audit.py)
(standard library only; exact integer/`Fraction` arithmetic except where a line
is explicitly labelled numeric). It was written from the definitions and
imports neither the audited verifier nor any branch verifier. Recorded
output is in §7.

Labels used below: **proof** (written argument, re-derived here),
**imported** (proved in an accepted note), **verified finite** (exact
bounded computation, evidence only), **numeric** (floating point),
**open** (no proof).

## 0. Summary of verdicts

| # | Claim of the audited note | Verdict |
|---|---|---|
| 1 | Exact remainder $\mathcal U(L)=\{\neg\mathrm{R1}\}\cap(\{L<100\}\cup\{\neg(\mathrm H)\})$ modulo the dispatch work guard, with the $L\le9$, $10\le L<100$ and $L\ge100$ cases | **PASS** (§2.1) |
| 2 | $\mathcal U(L)$ nonempty for large $L$; balanced four-block family has $\binom{L-4\lceil L/8\rceil+3}{3}=\Theta(L^3)$ classes | **PASS** for $L\ge1600$ (the range where $\neg(\mathrm H)$ is proved; the note's "large $L$" is read that way) |
| 3 | Balanced three-marker excursions have $2\binom{L-3\lceil L/8\rceil-1}{2}=\Theta(L^2)$ classes | **PASS** for $L\ge1600$ |
| 4 | Both families are primitive with singleton own-length fibre | **PASS** (primitivity proved; the fibre is automatic at $h=L$, imported Lemma 1.1 of the sharp note) |
| 5 | Both families are outside R1 | **PASS** |
| 6 | Both families fail (H) for $L\ge1600$ | **PASS** (repeat at $s+m_2$ / $a_i+1$; exact $W$ check at $L=1600$) |
| 7 | The near-periodic layer $\mathrm{NP}_1$ is conditional and $\mathcal U^*=\mathcal U\setminus\mathrm{NP}_1$ is only the remainder after that conditional extension | **PASS with stated repairs** (§2.2: pin the selection to the folding range $h\le\sqrt{L/\ln L}$ and record the Theorem-C range; §2.3 gives arguments that the two families are outside $\mathrm{NP}_1$ for *every* divisor, so the repair does not change the conclusion) |
| 8 | Lemma 4.1: $9$-mer spectrum of $A^sC^{m_2}A^tG^{m_4}$ is exactly $A^9=S_A-16$, $C^9=m_2-8$, $G^9=m_4-8$, $32$ boundary windows of count $1$, no other support | **PASS** |
| 9 | Lemma 4.2: every realization is a rotation of $A^{s'}C^{m_2}A^{S_A-s'}G^{m_4}$, $s'\in[8,S_A-8]$ | **PASS** (independent Eulerian enumeration at $k=9$ reproduces $S_A-15$ classes) |
| 10 | Lemma 4.3: $Q_{m_4+x}(G,C)=\big|[x,x+m_4)\cap[s,s+m_2)\big|$, and $=e-x$ on $[e-a,e]$ | **PASS** |
| 11 | Lemma 4.4: the grid vector is injective on all splits $s\in[8,S_A-8]$ | **PASS** (proof re-derived case by case; finite check over all splits on 84 parameter sets, $L=64$–$2400$) |
| 12 | At most $17$ grid lags | **PASS** (the actual maximum over the tested range is $14$) |
| 13 | Pair estimator unbiased, variance $\le3L\alpha^4$, Bernstein exponent $\ge n/(33L)$, union over lags $\le\delta/4$ | **PASS** (exact denominator $119972665/3687936=32.5311\ldots\le33$) |
| 14 | Spectrum event is dominated at $n=24000L(t+\ln L)$ | **PASS** (margin exactly $2000$ at $t=3$) |
| 15 | Theorem 2: deterministic $O(nL)$ decoder on $\mathcal H_{\mathrm{ACAG}}^{\mathrm{bal}}$ at $n=\lceil24000L(t+\ln L)\rceil$, success $\ge1-\delta$ | **PASS** |
| 16 | Theorem 4 statement: spectrum plus $q=o(L)$ adaptive lag queries cannot decode all balanced excursions from exact statistics | **PASS with a stated repair** (§4.1: the query model should be fixed; the appended "hence not from noisy reads either" is a scope remark, not a consequence proved from exact statistics) |
| 17 | Theorem 4 proof: generic-lag table, $O(L)$ eliminations per query, adversary, randomized case | **PASS** (the averaging over coins has a wording slip, repaired in §4.2; conclusion unchanged) |
| 18 | Theorem 4 is labelled an obstruction to this method only, not a general lower bound | **PASS** (scope paragraph and Theorem 4 are explicit) |
| 19 | Self-check certificate and verifier checks (i)–(v) fit Definition V | **PASS** (with the requirement that $\mathrm{VERIFY}_u$ recompute the estimates from the reads, which the note states) |
| 20 | Completeness of the self-check on $\mathcal H_{\mathrm{ACAG}}^{\mathrm{bal}}$ | **PASS** |
| 21 | (P-complete) on $H_q$ at $N_q=24000L(u+\ln L)\le c_qN^*$, $c_q=2.4\times10^{12}$ | **PASS** |
| 22 | (P-sound) on the slice $\{|S|=L\}$ with error $\le2^{-(u+1)}$ | **PASS with a stated repair** (§5.3: the unique passing candidate is $[S]$ only when the truth's split lies in the searched range; otherwise the branch abstains, so the soundness conclusion is unchanged) |
| 23 | Full (P-sound) for $|S|>L$ is open and not claimed; $X10'$ is not discharged | **PASS** as an honest open statement |

The mathematical content survives. The remainder characterization matches the
audited dispatch, the four-block decoder's four lemmas and constants are
correct, the excursion obstruction is sound as a method obstruction, and the
Definition-P claims are correctly scoped. The repairs are bookkeeping and
definitional precision, not changes to the theorems.

## 1. Method

- Read the audited note and verifier at the stated commits, the context notes
  and their audits on `origin/optimal-noisy`, and the scope lock.
- Re-derived every mathematical claim by hand: the exact remainder from the
  dispatch audit's corrected coverage, the structure and counts of the two
  families, Lemmas 4.1–4.4, the pair concentration and its constants, the
  lag-query adversary, and the (P-complete)/(P-sound) status.
- Wrote [verify_506_full_read_blocks_audit.py](verify_506_full_read_blocks_audit.py)
  independently of the audited script (own Eulerian enumerator, own exact
  $W$ computation, own overlap and injectivity checks, own exact
  elimination counts for the obstruction).
- Ran the audited verifier read-only; its recorded §7 output is reproduced
  exactly.

## 2. Question 1: the exact remainder and the conditional layer

### 2.1 The remainder

The audited dispatch proves coverage of $\{\mathrm{R1}\}\cup\{L\ge100,
(\mathrm H)\}$ modulo the work guard, and its audit (verdict 13) repairs the
complement to
$$
\{\neg\mathrm{R1}\}\cap(\{L<100\}\cup\{\neg(\mathrm H)\})
$$
(or, exactly, intersected with guard aborts). The audited note's
$\mathcal U(L)$ is exactly this set over primitive truths, so the
characterization is correct. The three cases are also correct:

- $L\le9$: $k_s=L$, $G(S)$ is a simple cycle, so R0 and R1 hold and
  $\mathcal U=\emptyset$ (imported from the dispatch audit §4.3).
- $10\le L<100$: the alignment theorem needs $L\ge100$, so the only proved
  covered class is R1 and $\mathcal U=\{\neg\mathrm{R1}\}$. The dispatch
  audit's $L=51$ example (primitive, not R1, satisfies (H)) is the witness
  that this is strictly larger than $\{\neg\mathrm{R1}\wedge\neg(\mathrm H)\}$.
- $L\ge100$: $\mathcal U=\{\neg\mathrm{R1}\wedge\neg(\mathrm H)\}$ modulo
  guard aborts.

**Verdict: PASS.** The bounded enumeration may certify more truths at
runtime, and the note correctly says that this does not change the proved
union.

### 2.2 The conditional near-periodic layer

$\mathrm{NP}_1(L)=\{S:L\ge2000,\ S\text{ near-periodic as above, and the
exact-word selected }r_{h^*}=1\}$ and
$\mathcal U^*=\mathcal U\setminus\mathrm{NP}_1$ are explicitly labelled
conditional. This matches the audited status of the near-periodic repair:
the folding stage is proved *given* $h^*$, while read-based selection at the
sharp count is not proved (audit verdicts 2g and 5b–5d), so nothing is
added to the proved coverage today.

Two precision repairs are needed in the definition:

1. The selection rule of the repair note is used in Theorem B with the
   minimisation restricted to the folding range $h\le H_{\max}=\sqrt{L/\ln L}$
   (§2.4 there). The note's phrase "the exact-word selected $r_{h^*}=1$" does
   not say which minimisation. It should say the folding-range one (or the
   disjointness arguments below must cover every divisor).
2. Theorem C also carries the range $t+\ln L\le16L/c_1^2$; $\mathrm{NP}_1$
   should inherit it if it is meant to be exactly the class the conditional
   branch would cover.

Neither repair changes the two family statements, because both families are
outside $\mathrm{NP}_1$ for *every* divisor $h<L$ (not only those below
$H_{\max}$); see §2.3.

### 2.3 The two families

**Primitivity and the fibre.** A four-block word $A^sC^{m_2}A^tG^{m_4}$ has
one $C$-block and one $G$-block; a period $d$ would have to preserve the
$C$-position set $[s,s+m_2)$, a proper cyclic interval, which is invariant
under no nonzero shift. So it is primitive. The excursion
$A^{a_1}CA^{a_2}GA^{a_3}T$ has three markers with distinct letters, each
occurring once; a period maps markers to markers, hence is $0$. For $h=L$ the
own-length $L$-spectrum fibre is automatically a singleton (imported
Lemma 1.1 of the sharp note: the $L$-multiset contains the word itself, so
any realization is a rotation). **PASS.**

**Outside R1.** For the four-block word, $A^8$ has the non-loop exits
$A^8C$ and $A^8G$. For the excursion, $A^8$ has $A^8C$, $A^8G$, $A^8T$. Both
need all runs $\ge8$, true for $L\ge64$ in the balanced families. **PASS.**

**Outside (H).** At shift $d=s+m_2$ the prefix $A^{\min(s,t)}$ repeats, so
$W_d\ge\min(s,t)-k_a+1\ge L/8-\lceil\ln L\rceil+1>L/10$ for $L\ge1600$; the
same repeat argument applies to an excursion at a marker distance. The exact
computation at $L=1600$ (balanced $(200,600,200,600)$) gives
$\max_dW_d=1569.14>160$ at $k_a=8$. **PASS.**

**Outside $\mathrm{NP}_1$.** The note argues this only for $h\le H_{\max}$.
The following two elementary facts make the conclusion independent of the
selection range.

*Excursions.* For $h\mid L$, $h<L$, put $M=L/h\ge2$. A residue class with
$k$ markers contributes $k$ to $r_h$ if $M>k$, and $k-1$ if $M=k$
(markers have distinct letters). Hence $r_h=3-\#\{$classes with $k=M\}$
(classes with $k=0$ contribute $0$), which is $2$ or $3$; in particular
$r_h\ne1$ for every proper divisor.

*Four-block words.* If $r_h=1$ then $D_h=2$ (one defect position $y$ gives
the two disagreeing pairs at $x=y$ and $x=y-h$). But for $m_2,m_4\ge2$ and
every $h\ne0$, $D_h\ge4$: the number of $C$-positions mapped outside the
$C$-interval is $\min(\mathrm{dist}(h),m_2,L-m_2)\ge2$ whenever
$\mathrm{dist}(h)\ge2$, and the same for $G$, and the two sets of positions
are disjoint; for $\mathrm{dist}(h)=1$, $D_1=4$ because the word has exactly
four block transitions. (The arc identity used is
$|I\setminus(I-h)|=\min(\mathrm{dist}(h),|I|,L-|I|)$, checked exactly in §7.)
So $r_h\ge2$ for every proper divisor here too.

**Verdict: PASS**, with the definitional repair of §2.2.

### 2.4 Counts

The four-block parameter tuples are in bijection with rotation classes
(the unique $C$-block reads off a rotation), so the count is
$\binom{L-4\lceil L/8\rceil+3}{3}$. The excursion count is
$2\binom{L-3\lceil L/8\rceil-1}{2}$ (two cyclic marker orders, compositions
of $L-3$ into three parts). Both are verified by exact enumeration at small
$L$ and are $\Theta(L^3)$ and $\Theta(L^2)$. The trivial upper bound
$4^L/L$ on primitive classes is correct. **PASS.**

## 3. Question 2: the four-block decoder

### 3.1 The spectrum (Lemmas 4.1–4.2)

For blocks $\ge9$, each $9$-window meets at most one boundary. Counting windows gives
$A^9=S_A-16$, $C^9=m_2-8$, $G^9=m_4-8$, and one window for each
$A^jC^{9-j}$, $C^jA^{9-j}$, $A^jG^{9-j}$, $G^jA^{9-j}$ ($1\le j\le8$), with
no other support. This is exactly Lemma 4.1 and was checked directly on five
parameter sets. It determines $m_2,m_4,S_A$ and $L$, not the split.

For Lemma 4.2, in the de Bruijn graph the vertex $C^8$ has the single entering
edge $AC^8$, so its $C^9$ loops form one consecutive visit; likewise for
$G^8$. The vertex $A^8$ is entered from $C^8A$ and $G^8A$ and exited by
$A^8C$ and $A^8G$, with the $A^9$ loops split between the two visits. Hence
every realization is a rotation of an $ACAG$ word with the same $m_2,m_4,S_A$
and some split $s'\in[8,S_A-8]$. My independent enumerator at $k=9$
reproduces exactly $S_A-15$ classes on four small instances, all of that form.
**PASS.**

### 3.2 The overlap formula and injectivity (Lemmas 4.3–4.4)

For $d=m_4+x$ with $0\le x<L-m_4$, the image of the $G$-block under $+d$ is
$[x,x+m_4)$ (no wrap), so $Q_d(G,C)$ is the overlap with $[s,s+m_2)$. On
$[e-a,e]$, $e=s+m_2$, $a=\min(m_2,m_4)$, the overlap is exactly $[x,e)$.
Both were checked exactly on thousands of in-range instances.

Lemma 4.4 is the delicate step. Re-derived: with $W=\lfloor L/16\rfloor$,
$j^*=\lfloor e/W\rfloor$, $x^*=j^*W$, $r=e-x^*\in[0,W)$, the lags $x^*$ and
$x^*-W$ are grid lags in $[e-a,e]$ because $e<L-m_4$ and $2W\le L/8\le a$.
Thus $Q^{(s)}(x^*)=r$ and $Q^{(s)}(x^*-W)=r+W$. For $s'>s$, the three cases
$x^*\ge s'$, $x^*<s'$ with $x^*+m_4\ge s'+m_2$, and $x^*<s'$ with
$x^*+m_4<s'+m_2$ each force $Q^{(s')}(x^*)\ne r$ or $Q^{(s')}(x^*-W)<r+W$.
The case analysis is correct (including $r=0$: then $x^*=e$ and the third case
forces $\delta\ge m_2+m_4$). Finite check: all splits on $84$ parameter sets
with $L=64$–$2400$, plus direct pair-count cross-checks. **PASS.**

### 3.3 Lags, read count, concentration, work

The lag $x_j=jW$ must satisfy $x_j<L-m_4$; the count is at most
$\lceil L/W\rceil\le17$, and the exact maximum in the tested range is $14$.
No wrap occurs since $x_j+m_4<L$.

The per-read statistic $T=\sum_xM(G,Y_x)M(C,Y_{x+d})$ has
$\mathbf E[T\mid R]=Q_d(G,C)$ (constant in the latent rotation) and
$\operatorname{Var}(T\mid R)\le3L\alpha^4$: the position pairs $\{x,x+d\}$
meet only for $x'\in\{x-d,x,x+d\}$. Bernstein at deviation $1/2$ with range
$2L\alpha^2$ gives
$$
\Pr[|\widehat Q_d-Q_d|\ge\tfrac12]
\le2e^{-n/(8L(3\alpha^4+\alpha^2/3))}
=2e^{-n/(L(24\alpha^4+8\alpha^2/3))}
\le2e^{-n/(33L)},
$$
and $24\alpha^4+\frac83\alpha^2=119972665/3687936=32.5311\ldots\le33$
exactly. At $n=24000L(t+\ln L)$ this is $2e^{-727(t+\ln L)}$, and the union
over the $17$ lags is at most $34\cdot2^{-727t}\le2^{-t-2}=\delta/4$. The
spectrum front end at exponent $t+2$ needs
$14000L(t+2+\ln L)\le24000L(t+\ln L)$, i.e. $t\ge2.8$; the margin is $2000$ at
$t=3$. Total failure $\delta/4+\delta/4=\delta/2\le\delta$.

One precision: the lags depend on the estimated spectrum, hence on the reads.
On the spectrum-good event they are the true grid lags, and the spectrum-bad
event is charged separately, so the union over the $17$ true lags is valid;
the note does not spell this out but its budget is correct.

Work: spectrum $O(nL)$; per read $M(G,\cdot),M(C,\cdot)$ in $O(L)$; $17$ lags
times $O(L)$ per read; $O(L)$ split search. Worst-case $O(nL)$ for $n\ge1$
including output. **PASS.**

## 4. Question 3: the excursion obstruction

### 4.1 Statement

Theorem 4 says no decoder using only the $9$-mer spectrum and $Q_d$ at
$q=o(L)$ adaptively chosen lags decodes every balanced excursion from exact
statistics. The intended model is a decision tree: query a lag, receive the
whole $4\times4$ table $Q_d$, stop after $q$ queries and output a rotation
class. Under that model the statement is correct. Two repairs:

- The phrase "hence not from noisy reads either" is not a consequence of the
  exact-statistics statement as such: a decoder for noisy reads is not
  literally a decoder for exact statistics, and a formal reduction would
  need the query model to say that noisy access is only through estimates of
  the same tables. The note's own scope paragraph already treats the result
  as a method obstruction, so the remark can simply be dropped or labelled.
- The family should be fixed before the adversary runs; the proof does this
  implicitly (the candidate set is all balanced excursions with both marker
  orders).

### 4.2 Proof

All balanced excursions have the same letter counts and the same $9$-mer
spectrum ($A^9$ count $L-27$ and, for each marker $X$, the nine windows
$A^jXA^{8-j}$, $0\le j\le8$; this is a slight correction to the note's
parenthetical "boundary windows", but the conclusion that the spectrum is
common is right).

Off $\Delta(S)\cup\{0\}$ the table is forced: $Q_d(A,A)=L-6$,
$Q_d(A,X)=Q_d(X,A)=1$, $Q_d(X,Y)=0$ for markers (including $X=Y$). The
derivation in the note is correct and was checked exactly on $5358$ lags.

Counting: for fixed $d$, each of the six ordered marker distances is a
linear form in $(a_1,a_2,a_3)$ ($a_i+1$, $a_i+a_j+2$, and complements), so at
most $O(L)$ compositions satisfy it. My exact count at $L=2000$ gives at
most $3744$ eliminated candidates per query out of $|\mathcal C_0|=1558752$,
so $q\le L/24$ already leaves half. The adversary answers the generic table
as long as a consistent candidate remains, which holds because at most
$O(qL)$ of the $\Theta(L^2)$ candidates have been eliminated for $q=o(L)$.

Deterministic case: after $q$ queries all remaining candidates give the same
transcript, so the single output is wrong on all but at most one of them.
Randomized case: for each coin string $\omega$ the same holds; since for
every $S\in\mathcal C_0$ the transcript is the same generic one, correctness
of $S$ is the event $g(\omega)=S$, and $\sum_{S\in\mathcal C_0}\Pr[g=S]\le1$
because $g$ is one word. Hence some $S$ has success $\le1/|\mathcal C_0|$,
contradicting $1-\delta$ with $\delta\le1/8$ for large $L$. The note's
intermediate sentence "correct on at most one candidate in $\mathcal C_\omega$"
should be "in $\mathcal C_0$" (or the sum argument above), but the
conclusion is right. **PASS with that wording repair.**

### 4.3 Scope

The note says explicitly that this rules out spectrum-plus-$o(L)$-lag-pair
decoders for the family, not other statistics, not a statistical
impossibility (the sharp upper bound on $N^*$ already gives an unrestricted
estimator), and not a general $O(nL)$ lower bound; the all-lag route is
$O(nL\log L)$ by convolution and the $O(nL)$ convolution is a labelled
conjecture. That is the correct scope. **PASS.**

## 5. Question 4: the self-check and Definition P

### 5.1 Certificate and verifier

The certificate $(L,m_2,m_4,S_A,s^*,\widehat q_j)$ and checks (i)–(v) are a
fixed deterministic predicate with $O(nL)$ work, so they fit Definition V.
For (P-sound) to be meaningful, $\mathrm{VERIFY}_u$ must recompute the
spectrum and the pair vector from the reads rather than trust the
certificate's fields; the note says it is "recomputed from the reads", so
this is satisfied as stated. Acceptance alone proves nothing, as Definition
V requires. **PASS.**

### 5.2 Completeness and (P-complete)

On the home class $H_q=\{S\in C_{506}:|S|=L\ge1600,\ S\in
\mathcal H_{\mathrm{ACAG}}^{\mathrm{bal}}\}$, Theorem 2 gives the true
parameters on the good events, and Lemma 4.4 gives uniqueness of the split,
so checks (i)–(v) pass. Failure is at most $2^{-(u+2)}+2^{-(u+2)}
=2^{-(u+1)}\le2^{-u}$ at $n\ge24000L(u+\ln L)$.

Competitiveness: $N_q=24000L(u+\ln L)$ and
$N^*(B,L,2^{-u})\ge N^*(L,L,2^{-u})\ge10^{-8}L(u+\ln L)$ (imported $X5(3)$
and monotonicity $X5(1)$), so $c_q=24000/10^{-8}=2.4\times10^{12}$. The
spectrum range with $u$ is dominated as in §3.3. **PASS.**

### 5.3 (P-sound) on $|S|=L$

On the good events (exact spectrum, pair rounding at the queried lags) a
verified wrong output would force: the candidate $\widehat g$ is balanced
ACAG with $D(\widehat g)=D(S)$ (check ii), so by Lemma 4.2 the truth $S$
itself is a rotation of $A^{s'}C^{m_2}A^{S_A-s'}G^{m_4}$ with
$s'\in[8,S_A-8]$; check (iv) and the rounding give $V(s^*)=V(s')$, so
$s^*=s'$ by Lemma 4.4 and $\widehat g=[S]$. The union bound gives
$2^{-(u+2)}+2^{-(u+2)}=2^{-(u+1)}\le2^{-u}$.

One wording repair: if the truth's split $s'$ is not in the searched balanced
range $[\lceil L/8\rceil,S_A-\lceil L/8\rceil]$, then no balanced candidate
passes check (iv) and the branch abstains; the correct statement is "the
unique passing candidate, if any, is $[S]$", not "is $[S]$". The soundness
bound is unaffected. Also, (P-sound) is required at $n\ge C_0N^*$ with
$C_0=c_q$, and $C_0N^*\ge N_q$, so the proof at $n\ge N_q$ applies.
**PASS with that repair.**

### 5.4 Full (P-sound) and $X10'$

For $|S|>L$ the reads are length-$L$ windows of $S$ and the cyclic
spectrum/pair expectations are not those of $S$; the note states that no
bound and no counterexample is given, and that the branch therefore does not
discharge $X10'$. This agrees with the composition audit: $X10'$ needs
(P-sound) for every truth in $C_{506}$ with $|S|\le B$, and the home class
here is a proper subclass of $\{|S|=L\}$. The open gap is stated honestly,
not claimed. **PASS as an open statement.**

## 6. Repairs and strengthenings collected

1. $\mathrm{NP}_1$: state the folding-range minimisation ($h\le\sqrt{L/\ln
   L}$) and the Theorem-C range; then the family exclusions are as claimed.
   (Independently, §2.3 shows the two families have $r_h\ne1$ for every
   divisor, so the exclusion holds under either reading.)
2. Theorem 4: fix the query model explicitly; drop or label the "hence not
   from noisy reads" remark.
3. Theorem 4 randomized step: the "at most one candidate in $\mathcal C_\omega$"
   sentence should be the one-word sum argument.
4. §5.2: "unique passing candidate is $[S]$" should be conditional on the
   truth's split lying in the searched range (otherwise abstain).
5. §4.4: the union over lags is over the true grid because the spectrum
   failure is charged first; worth one sentence.
6. Theorem 1: the family statements are for $L\ge1600$ (where $\neg(\mathrm H)$
   is proved), not literally all large $L$; the note's "large $L$" is
   consistent with this but should be explicit.
7. Minor: in §3 the run statement "a run of length $\ell$ contributes
   $\ell-8$ copies of $a^9$" is for $\ell\ge9$; the excursion spectrum is not
   only "boundary windows" (the marker can be interior to a $9$-window), but
   it is still common to all excursions.

## 7. Finite verifier

`python3 docs/research/verify_506_full_read_blocks_audit.py` (standard
library only, independent of the audited script). It checks: the exact
channel constants and Bernstein denominator; the integer inequalities for
the read count; the ACAG spectrum formula by direct counting; the k=9
realization lemma by an independent Eulerian enumerator; the overlap and
right-edge formulas; grid injectivity over all splits on 84 parameter sets;
exact $\max W_d>L/10$ at $L=1600$; the repeat bound; $D_h=4h$ below the
smallest block; $D_h\ge4$ for all shifts of four-block words with
$m_2,m_4\ge2$ (the arc identity included); the excursion generic-lag table;
$r_h\ge2$ for all proper divisors of excursions; the obstruction instance;
the class counts; the exact per-query elimination counts; and the grid-lag
count. Recorded output 2026-12-11:

```
[ok] mu = 271/300
[ok] p_ne = 29/900
[ok] beta = 29/813
[ok] lambda^2 = 196/225
[ok] pair Bernstein denominator 119972665/3687936 = 32.531114 <= 33
[ok] 24000 >= 727*33 (exact), so n/(33L) >= 727(t+lnL)
[ok] spectrum dominance margin at t=3 is exactly 2000
[ok] 34*2^(-727t) <= 2^(-t-2) at t=3 (and hence t>=3)
[ok] ACAG spectrum formula at (9, 9, 9, 9) (exact)
[ok] ACAG spectrum formula at (20, 15, 30, 25) (exact)
[ok] ACAG spectrum formula at (100, 200, 150, 180) (exact)
[ok] ACAG spectrum formula at (300, 250, 400, 200) (exact)
[ok] ACAG spectrum formula at (11, 10, 12, 10) (exact)
[ok] k=9 realization lemma at (9, 9, 9, 9): 3 classes = SA-15 = 3, all in [8,SA-8]
[ok] k=9 realization lemma at (8, 9, 8, 9): 1 classes = SA-15 = 1, all in [8,SA-8]
[ok] k=9 realization lemma at (10, 9, 9, 10): 4 classes = SA-15 = 4, all in [8,SA-8]
[ok] k=9 realization lemma at (9, 12, 9, 9): 3 classes = SA-15 = 3, all in [8,SA-8]
[ok] Q_(m4+x)(G,C) = overlap([x,x+m4),[s,s+m2)) on 5091 in-range instances
[ok] right-edge Q = e-x on [e-a,e] in 1640 in-range instances
[ok] at x = L-m4 the overlap is 0 = Q_0(G,C) (the no-wrap argument nevertheless needs x < L-m4)
[ok] grid-lag injectivity over ALL splits [8,SA-8] on 84 parameter sets, L=64..2400 (exact)
[ok] grid formula equals direct pair counts at L=1100, blocks=(200, 300, 250, 350)
[ok] grid formula equals direct pair counts at L=900, blocks=(250, 200, 200, 250)
[ok] balanced ACAG L=1600: max W_d = 1569.14 > L/10 = 160.0 at k_a=8 (exact Fraction)
[ok] repeat at d=s+m2 gives at least min(s,t)-k_a+1 = 193 zero-H windows (found 386)
[ok] L/40 > ceil(ln 1600) = 8 exactly (1600/40 = 40 > 8)
[ok] L/40 - k_a > L/10 - ... margin positive at L=1600
[ok] D_h = 4h for h = 1..49 < min block (exact)
[ok] D_h >= 4 > 2 for every h < min block, so no total-defect-one representation there
[ok] L*lnL >= L >= 2000 > 64 for L>=2000, so sqrt(L/lnL) < L/8
[ok] D_h = 4h at every divisor h <= floor(sqrt(L/lnL)) for a balanced ACAG word, L=2000 (7 divisors)
[ok] four-block words with m2,m4>=2: D_h >= 4 for every h != 0 (exhaustive blocks 2..6)
[ok] arc exit count |I \(I-h)| = min(dist(h), |I|, L-|I|) on all small arcs and shifts
[ok] excursion generic-lag table exact on 5358 lags
[ok] excursions: r_h >= 2 for every proper divisor h (exhaustive small L, min found 2); r_h=1 impossible, so NP_1 membership is independent of the selection range
[ok] excursion at L=2000: r_h = 3 at every divisor h <= sqrt(L/lnL)
[ok] found two balanced excursion words avoiding the 15 fractional lags
[ok] L=1600 obstruction instance (200, 200, 1197) vs (200, 237, 1160): same spectrum, same pair counts on 15 lags, different classes
[ok] balanced ACAG class count = C(L-4*ceil(L/8)+3,3) at L=64
[ok] balanced excursion class count = 2*C(L-3*ceil(L/8)-1,2) at L=64
[ok] balanced ACAG class count = C(L-4*ceil(L/8)+3,3) at L=100
[ok] balanced excursion class count = 2*C(L-3*ceil(L/8)-1,2) at L=100
[ok] balanced ACAG class count = C(L-4*ceil(L/8)+3,3) at L=160
[ok] balanced excursion class count = 2*C(L-3*ceil(L/8)-1,2) at L=160
[ok] balanced ACAG class count = C(L-4*ceil(L/8)+3,3) at L=400
[ok] balanced excursion class count = 2*C(L-3*ceil(L/8)-1,2) at L=400
[ok] L=200: |C0|=15252, max eliminated per query=369 over 149 lags, q=20 >= L/24 still leaves half
[ok] L=400: |C0|=61752, max eliminated per query=744 over 299 lags, q=41 >= L/24 still leaves half
[ok] L=800: |C0|=248502, max eliminated per query=1494 over 599 lags, q=83 >= L/24 still leaves half
[ok] L=1600: |C0|=997002, max eliminated per query=2994 over 1199 lags, q=166 >= L/24 still leaves half
[ok] L=2000: |C0|=1558752, max eliminated per query=3744 over 1499 lags, q=208 >= L/24 still leaves half
[ok] number of grid lags x_j < L-m4 is at most 14 <= 17
[ok] balanced ACAG: A^8 has non-loop exits A^8C and A^8G, so not R1
[ok] balanced excursion: A^8 has non-loop exits A^8C, A^8G, A^8T, so not R1
OK: all full-read-blocks audit checks passed
```

The computations are evidence for the finite instances only; the
all-parameter statements are the proofs in §§2–5.

## 8. What this audit establishes

| Claim | Status |
|---|---|
| $\mathcal U(L)$ characterization modulo guard | **proof** (from the audited dispatch and its audit) |
| Two explicit families in $\mathcal U^*(L)$, $\Theta(L^3)$ and $\Theta(L^2)$ | **proof** for $L\ge1600$ (with the $\mathrm{NP}_1$ repair) |
| Four-block decoder at $24000L(t+\ln L)$, $O(nL)$ | **proof** (Lemmas 4.1–4.4 re-derived; finite checks supplementary) |
| Excursion lag-query obstruction | **proof** for exact statistics; noisy-read corollary needs a query model |
| Self-check complete on home class; (P-complete); (P-sound) on $|S|=L$ | **proof** with the §5.3 wording repair |
| Full (P-sound) for $|S|>L$; $X10'$ | **open**; not claimed |

No milestone completion, no general lower bound, and no $B>L$ statement is
claimed or established here.

## 9. Ledger

- **Question.** Is the $B=L$ block-family note correct in (1) its exact
  remainder $\mathcal U(L)$ and conditional layer $\mathrm{NP}_1$, including
  the $\Theta(L^3)$ and $\Theta(L^2)$ member families; (2) the four-block
  decoder (spectrum, grid-lag pair counts, overlap and injectivity, read
  count, concentration, $O(nL)$ work); (3) the excursion obstruction's
  precision, proof and scope; and (4) the self-check and its Definition-P
  status, including the $|S|=L$ slice and the open $|S|>L$ case?
- **Result.** Yes, with bookkeeping repairs. The remainder matches the
  audited dispatch exactly modulo the guard. Both families are primitive,
  have the automatic singleton fibre at $h=L$, are outside R1 and (H) for
  $L\ge1600$, and are outside $\mathrm{NP}_1$ for every divisor (two short
  arguments in §2.3 strengthen the note's range-restricted reasons). Lemmas
  4.1–4.4 and the concentration constants are correct; the decoder is a
  deterministic $O(nL)$ estimator at $24000L(t+\ln L)$. The lag-query
  obstruction is sound for exact statistics and correctly scoped as a method
  obstruction only; the "hence not from noisy reads" remark needs a query
  model. The self-check is complete on its home class, (P-complete) with
  $c_q=2.4\times10^{12}$, and (P-sound) on the $|S|=L$ slice (with the
  unique-candidate wording repair); full (P-sound) for $|S|>L$ is open and
  $X10'$ is not discharged, as the note says.
- **Epistemic class.** Analytical audit of a research note (independent
  re-derivation), with exact bounded computations as supplementary evidence.
  No Lean, no formalization.
- **Assumptions.** Exactly $\varepsilon=1/20$ symmetric substitution;
  primitive circular truth; $h=B=L$ for the decoding claims; common read
  length $L$; $n$ iid uniform-start oriented single-strand reads; word-RAM
  with $\Omega(\log n)$-bit words; the imported front end, dispatch and $X5$
  at their audited statements.
- **Evidence.** Re-derived proofs in §§2–5; the independent verifier's exact
  checks in §7; the audited verifier rerun read-only and its §7 output
  reproduced exactly.
- **Failed approaches.** In the audited note: none that changes a theorem;
  the range ambiguity in $\mathrm{NP}_1$ and the noisy-read sentence are the
  points that need repair. In this audit: my first independent Eulerian
  enumerator had a terminal-length bug (it stopped at $L$ letters instead of
  $L+k-1$) and briefly reported zero realizations; the corrected version
  reproduces $S_A-15$ classes. I also initially tested the overlap formula at
  $x=L-m_4$ expecting a failure; both sides are in fact $0$ there, so the
  check was removed (the no-wrap proof still needs $x<L-m_4$).
- **Recommended next packet.** (i) Extend the overlap/grid method to other
  balanced block patterns, or prove where it breaks. (ii) Decide the
  excursion family in $O(nL)$ by a statistic outside the lag-query class, or
  extend the adversary to more statistics. (iii) Attack the $|S|>L$
  (P-sound) gap for block branches, i.e. the window-law expectations of the
  cyclic spectrum and pair statistics. (iv) A formal query model for the
  obstruction, if the noisy-read corollary is wanted.
- **Branch and commit.** `research/506-s49-blkaudit-20261211`; this note and
  `verify_506_full_read_blocks_audit.py` at the commit shown by
  `git log -1` on the branch.
