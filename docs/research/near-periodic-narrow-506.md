# The near-periodic narrow residual at 5%: class-shift structure, a selection-free defect-mass decline, and the exact remaining classes (#506 milestone 2, B = L slice, h = L)

Status: **research note, new result; independently audited in
[near-periodic-narrow-audit-506.md](near-periodic-narrow-audit-506.md)
(all items pass; minor: one reversed parenthetical in Theorem G, the
`(4, >= 9)` tie entry is vacuous, and one tie-table check used a binary
float, redone exactly in the audit); no Lean; no manuscript change.** Session 49, 2026-12-12, branch
`research/506-s49-npnarrow-20261212`, base `origin/optimal-noisy` at
`070d02ed`. This note works only on the $B=L$ branch ($h=L$) at exactly
$\varepsilon=1/20$. It does not solve milestone 2, does not discharge
$X10'$, and claims no general lower bound. A failed construction is not
an impossibility proof.

**Headline results.** (1) **Lemma S (proved): the fold at class $\kappa$
is a cyclic shift of bins of the fold at class $0$**,
$n_{c,a}(\kappa)=n_{c-\kappa,a}(0)$. Hence the multiset of bin tops, the
exact folded total $D$, the defect-cap vector and the majority word are
all class-independent up to a cyclic shift: $D$ is a property of
$(S,h^*)$ alone, not of the realised alignment class $u^*$.
(2) **Theorem G (proved): a selection-free defect-mass decline.** If
$D\ge h^*M(3/14+\varepsilon)$ with
$\varepsilon^2=225(28+(7/10)u)/(6272Ls)$, then `out_q` fails the top gate
with probability at least $1-\delta/C_0$, hence declines, for **every**
selection distribution, tie-breaking rule and fold profile (no score
margin, no (P-M1), no class invariance). This is a decline
criterion that uses the total defect mass rather than a max-mean or a
margin. (3) **Corollary: the tie residual at
$h^*=2$ is settled.** A tie at $u^*$ forces $D\ge M/2$, and
$h^*M(3/14+\varepsilon)<M/2$ at $h^*=2$: every pair of
R2-tie-amb-narrow$''$ with $h^*=2$ is soundly declined, so none is left
open. More generally a
$k$-way tie is declined for $(h^*,k)=(2,\ge2),(3,\ge3),(4,\ge9)$.
(4) **The residual shrinks exactly:** every pair of
R2-tie-amb-narrow$''\cup$R2-amb-narrow$''$ with
$D\ge h^*M(3/14+\varepsilon)$ is soundly declined; the open part has
$D<h^*M(3/14+\varepsilon)\le0.2217\,h^*M$. (5) **Proposition O (exact
arithmetic, verified finite): mixture rounding does not track $D$.**
For $h^*=3$, a fold with $D=2$ and a shift mixture $p=(3/5,1/5,1/5)$,
the rounded total is $1$ and every cap is $\le M/4$; $V$ is constant, so
the $V$-period gate is what declines it. Hence no mixture-centre
rounding argument can prove soundness from $D$ alone. (6) A finite
census at $h^*=2$ ($488167$ exact cases, $M\le7$, $p=k/20$) finds no
rounded total $1$ with $D\ge2$; this is evidence only, stated as a
labelled conjecture.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2; exactly $\varepsilon=1/20$ symmetric substitution;
primitive circular singleton own-length $L$-spectrum fibre truths of
unknown length $h\ge L\ge2$; branching allowed; $n$ iid uniform-start
oriented reads of common length $L$; the estimator gets neither $h$ nor
$B$; target $N_A\le C N^*(B,L,\delta)$ uniformly in $B\ge L$,
$0<\delta\le1/8$; worst-case word-RAM $O(nL)$ for $n\ge1$ including
preprocessing and output).

Sources read and used, at their audited statements:
[near-periodic-remainder-506.md](near-periodic-remainder-506.md) with
[near-periodic-remainder-audit-506.md](near-periodic-remainder-audit-506.md)
(Theorem D$'''$ and the exact residual R2-tie-amb-narrow$''\cup$
R2-amb-narrow$''$; Lemma CI; Lemma 4.1$''$; the `rem` and $D=1$ cells);
[near-periodic-corner-506.md](near-periodic-corner-506.md) with
[near-periodic-corner-audit-506.md](near-periodic-corner-audit-506.md)
(Theorem E, Lemma M, Lemma N, the sym/tamb/rem exhibits and the original
R2-tie-amb-narrow$\cup$R2-amb-narrow);
[near-periodic-marginal-fix-506.md](near-periodic-marginal-fix-506.md)
with
[near-periodic-marginal-fix-audit-506.md](near-periodic-marginal-fix-audit-506.md)
($(\mathrm{P}\text{-}\Delta^*)$, $u^*$, (P-M1), Lemma R$'$, Lemma 4.1$'$,
the $(P\text{-mean})$ refutation cell);
[near-periodic-final-506.md](near-periodic-final-506.md) (the `out_q`
specification of \S4.1, Theorem B, Lemma 3.5, $H_{\rm div}$,
$M\ge\sqrt{L\ln L}$);
[near-periodic-open-pieces-506.md](near-periodic-open-pieces-506.md) (the
tag-6 one-defect structure of `VERIFY_u`);
[composition3-promise-506.md](composition3-promise-506.md) (Definitions
P/V, $X10'$, \S6.4);
[shared-verify-composition-506.md](shared-verify-composition-506.md)
(the shared `VERIFY_u`, tag 6, $H_V$, Corollary 4.5);
[full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md)
($10^{-8}L(t+\ln L)\le N^*(L,L,\delta)$).

Companion bounded verifier:
[`verify_506_near_periodic_narrow.py`](verify_506_near_periodic_narrow.py)
(standard library only; exact integer and `Fraction` arithmetic; no
Monte Carlo). Recorded output in \S6.

Labels: **proved** (written argument), **verified finite** (exact bounded
computation, evidence only), **imported** (proved in an accepted note),
**open**, **conjecture** (labelled, one-way).

## 0. Result summary

| Item | Verdict |
|---|---|
| Lemma S: $n_{c,a}(\kappa)=n_{c-\kappa,a}(0)$; $D$, top multiset, caps, $V$ class-independent up to shift | **proved** (\S2) |
| Theorem G: $D\ge h^*M(3/14+\varepsilon)$ $\Rightarrow$ top gate fails, decline | **proved** (\S3) |
| R2-tie-amb-narrow$''$ at $h^*=2$: settled (every pair declined, none open) | **proved** (\S3.2) |
| $k$-way tie table $(2,\ge2),(3,\ge3),(4,\ge9)$; none for $h^*\ge5$ | **proved** (\S3.2) |
| Residual: the part at $D\ge h^*M(3/14+\varepsilon)$ is declined; the open part has $D<\cdot$ | **proved** (\S3.3) |
| Proposition O: mixture rounding can give total $1$ at $D=2$ with caps passing | **proved arithmetic + verified finite** (\S4.1) |
| $h^*=2$ census: no total $1$ at $D\ge2$ | **verified finite**; general claim **conjecture** (\S4.2) |
| (P-complete) per truth on the residual | **open**, unchanged (\S5) |
| Composition / unconditional set / constant | **unchanged**; open list shrinks (\S5) |

## 1. Setting, imports, and the residual

Throughout $\varepsilon=1/20$, $K(a,a)=19/20$, $K(a,b)=1/60$
($a\ne b$), letters ordered $A<C<G<T$, $t=\log_2(1/\delta)$,
$u=\lceil\max(3,t)\rceil$, $s=u+\ln L$,
$H_{\max}=\sqrt{L/\ln L}$,
$H_{\rm div}=\{h:h\mid L,\ h<L,\ h\le H_{\max}\}$, $M_h=L/h$,
$C_0=331\times 10^8$. The truth slice is $h=B=L$: $S$ primitive circular
of length $L$, every read a full noisy rotation of $S$ (imported read
law). For a realised reference $T$ of length $h^*\in H_{\rm div}$:

* folded counts $n_{c,a}(\kappa)=\#\{j:S_{c-\kappa+jh^*}=a\}$,
  $c\in\mathbb Z_{h^*}$, $j\in[0,M)$;
* $M_T(\kappa)=\#\{y:S_y=T_{y+\kappa}\}$,
  $u^*=\arg\max_\kappa M_T(\kappa)$,
  $\Delta^*=\min_{s\ne0}(M_T(u^*)-M_T(u^*+s))$;
* per-read aligned bin count $g_{c,a}(Y)$ under the selected class
  $u_i$, with $\mathbf E[g\mid u_i=\kappa]=M/60+(14/15)n_{c,a}(\kappa)$
  (imported Lemma 3.1);
* exact total $D_\kappa=\sum_c(M-\max_a n_{c,a}(\kappa))$;
* `out_q` and its gates are the imported final-note specification
  (\S4.1): decline unless $h^*$ is defined, $V$ has minimal period
  exactly $h^*$, every bin top frequency is $\ge3/4$, every class defect
  cap is $\le M/4$, and the rounded total is $1$; then output the
  Lemma 3.5 rotation class.

The residual classes of the remainder note (their \S5) are

* **R2-tie-amb-narrow$''$:** tied at $u^*$, $\neg$(i),
  $\neg(\mathrm{P}\text{-}\Delta^*)$, $\neg$(v);
* **R2-amb-narrow$''$:** (P-M1) at $u^*$, $\neg$(i),
  $\neg(\mathrm{P}\text{-}\Delta^*)$, $\neg\mathrm{QM}$, $\neg$(v), and
  the fold profile is not class-invariant;

where (i) is imported decline Theorem 3.1's global gap condition,
$(\mathrm{P}\text{-}\Delta^*)$ is
$\Delta^*\ge(5/2)\sqrt{L\ln L}$, (P-M1) is a unique majority in every bin
at $u^*$, $\mathrm{QM}$ is the quantitative margin
$M(h^*-1)e^{-E}\le1/100$, $E=t_{\min}^2/(2(L+t_{\min}/3))$,
$t_{\min}=(14/15)\Delta^*$, and (v) is Lemma M's strict max-mean
condition with a closed Hoeffding budget.

Standard toolbox (imported): Hoeffding for sums of independent bounded
variables; $1-x\le e^{-x}$; $e\ge27/10$; $\ln2\le7/10$; $\ln L\ge7$,
$\ln2000\le125/16$, $\ln331\le6$, $\ln10\le12/5$ for $L\ge2000$; hence
$\ln C_0\le26$; and $M\ge\sqrt{L\ln L}\ge118$ for $h^*\in H_{\rm div}$
(final note \S1.3).

## 2. Lemma S: the class shift

**Lemma S (proved).** Fix $L$, $h^*\mid L$, $M=L/h^*$ and a circular word
$S$ of length $L$. For all $\kappa,c\in\mathbb Z_{h^*}$ and letters $a$,
$$
n_{c,a}(\kappa)=n_{c-\kappa,a}(0).
$$
Consequently, with indices mod $h^*$:

1. $\{\max_a n_{c,a}(\kappa)\}_{c\in\mathbb Z_{h^*}}$ is the cyclic shift
   $\{\max_a n_{c-\kappa,a}(0)\}_c$; its multiset, sorted, does not depend
   on $\kappa$;
2. $D_\kappa=\sum_c(M-\max_a n_{c,a}(\kappa))=D_0$ for every $\kappa$;
3. the fold majority $V_c(\kappa)=\arg\max_a n_{c,a}(\kappa)$ (letter
   order on ties) satisfies $V_c(\kappa)=V_{c-\kappa}(0)$;
4. the cap vector $r_c(\kappa)=\sum_{a\ne V_c(\kappa)}n_{c,a}(\kappa)$ is
   the cyclic shift $r_{c-\kappa}(0)$.

*Proof.* $n_{c,a}(\kappa)$ counts the $j$ with $S_{c-\kappa+jh^*}=a$;
substituting $c'=c-\kappa$ gives $n_{c-\kappa,a}(0)$ exactly. Items 1-4
follow by reindexing $c\mapsto c-\kappa$ in the respective sums and
maxima (the letter order is shift-independent, so the argmax rule
commutes with the shift). $\square$

**Why it matters.** $D$ is a function of the truth word $S$ and the
divisor $h^*$ only: every alignment class sees the same total defect
mass, merely rotated. In particular the "$D_{u^*}\ge2$" wrong-$q$
criterion of the fix note is class-independent, and the residual
predicates can be written with $D$ instead of $D_{u^*}$. (The notes use
$D_{u^*}$ at the realised class; the invariance is elementary but was
not stated there.)

## 3. Theorem G: a selection-free defect-mass decline

Fix a realised $(h^*,T)$. Let $p_\kappa=\Pr[u_i=\kappa]$ be the selection
distribution of one consensus read (a fixed distribution: reads are iid
and $T$ is fixed), and define the mixture fold
$\bar n_{c,a}=\sum_\kappa p_\kappa n_{c,a}(\kappa)$. Then
$$
\mathbf E\,C[c][a]
=N\Bigl(\frac{M}{60}+\frac{14}{15}\bar n_{c,a}\Bigr)
$$
and $C[c][a]$ is a sum of $N$ independent variables in $[0,M]$.

### 3.1 The theorem

**Theorem G (proved).** Let $L\ge2000$, $h^*\in H_{\rm div}$, $M=L/h^*$,
$u\ge3$, $s=u+\ln L$, $N=\lceil16Ls\rceil$, and
$$
\varepsilon=\sqrt{\frac{225\,(28+\frac{7}{10}u)}{6272\,Ls}}
\qquad\Bigl(\text{so }2N(14/15)^2\varepsilon^2\ge28+\frac{7}{10}u
\ge\ln\frac{4C_0}{\delta}\Bigr).
$$
If $D\ge h^*M(3/14+\varepsilon)$, then
$$
\Pr\Bigl[\text{the top gate fails (some bin has }\max_a C[c][a]
<\frac{3MN}{4})\Bigr]\ \ge\ 1-\frac{\delta}{C_0},
$$
so `out_q` declines with probability at least $1-\delta/C_0$ at
consensus size $N$, for every selection distribution, tie-breaking rule
and fold profile, in the inherited $O(nL)$ work.

*Proof.* By Lemma S, $T_0:=\sum_c\max_a n_{c,a}(0)=h^*M-D$, and
$\sum_c\max_a n_{c,a}(\kappa)=T_0$ for every $\kappa$. Since
$\max_a\sum_\kappa p_\kappa n_{c,a}(\kappa)
\le\sum_\kappa p_\kappa\max_a n_{c,a}(\kappa)$,
$$
\sum_c\max_a\bar n_{c,a}
\le\sum_\kappa p_\kappa\sum_c\max_a n_{c,a}(\kappa)
=T_0\le h^*M\Bigl(\frac{11}{14}-\varepsilon\Bigr).
$$
Hence some bin $c^*$ has $\max_a\bar n_{c^*,a}\le M(11/14-\varepsilon)$,
so for every letter $a$,
$$
\mathbf E\,C[c^*][a]
\le N\Bigl(\frac{M}{60}+\frac{14}{15}M\Bigl(\frac{11}{14}-\varepsilon\Bigr)\Bigr)
=N\Bigl(\frac{3M}{4}-\frac{14}{15}\varepsilon M\Bigr).
$$
One-sided Hoeffding at $t=N(14/15)\varepsilon M$ gives
$$
\Pr\Bigl[C[c^*][a]\ge\frac{3MN}{4}\Bigr]
\le\exp\Bigl(-\frac{2t^2}{NM^2}\Bigr)
=\exp\bigl(-2N(14/15)^2\varepsilon^2\bigr)
\le e^{-28-\frac{7}{10}u}
\le\frac{\delta}{4C_0},
$$
using $2^{-u}\ge\delta$ (as $u\ge t$), $\ln4\le14/10$ and
$\ln C_0\le26$: $28+\frac{7}{10}u\ge26+\frac{14}{10}+\frac{7}{10}u
\ge\ln C_0+\ln4+u\ln2\ge\ln(4C_0/\delta)$. A union over the four letters
bounds the probability that bin $c^*$'s top reaches the gate by
$\delta/C_0$, so the top gate (which requires every bin to reach it)
fails with probability $\ge1-\delta/C_0$. The decision procedure is the
unchanged `out_q`; the estimator uses only the reads, $L$ and $\delta$
(neither $h$ nor $B$ is used), and the work is inherited. $\square$

**Explicit $\varepsilon$ envelope.** Since $s=u+\ln L\ge u+7$ and
$\frac{28+\frac{7}{10}u}{u+7}\le\frac{301}{100}$ for $u\ge3$
($2800+70u\le301u+2107\iff u\ge3$, exact),
$$
\varepsilon^2\le\frac{225\cdot301}{100\cdot6272\cdot2000}
=\frac{67725}{1254400000}=:\varepsilon_{\max}^2,
$$
and $\varepsilon_{\max}^2\le(1/28)^2$ ($67725\cdot784=53096400
\le1254400000$). The envelope uses only $L\ge2000$, $u\ge3$ and
$\ln L\ge7$.

### 3.2 Tie corollaries

**Corollary G1 (proved).** R2-tie-amb-narrow$''$ is settled at
$h^*=2$: every pair in it is soundly declined, so none is left open.

*Proof.* A tie at $u^*$ in bin $c_0$ gives
$\max_a n_{c_0,a}(u^*)\le M/2$, hence by Lemma S
$D\ge M/2$. Theorem G applies since
$h^*M(3/14+\varepsilon)=2M(3/14+\varepsilon)=M(3/7+2\varepsilon)<M/2$
because $\varepsilon\le1/28$. $\square$

**Corollary G2 ($k$-way tie, proved).** If at $u^*$ some bin has
$\max_a n_{c_0,a}(u^*)\le M/k$, then $D\ge M(1-1/k)$, so if
$1-1/k\ge h^*(3/14+\varepsilon)$ that pair is declined. With
$\varepsilon\le\varepsilon_{\max}$ this holds for
$$
(h^*,k)=(2,k\ge2),\quad(3,k\ge3),\quad(4,k\ge9),
$$
and for no $k$ when $h^*\ge5$ (since $1-1/k<1<5\cdot3/14$).

*Proof.* The first display is Theorem G. The table is exact arithmetic:
$h^*=2$: $\frac12-\frac37=\frac1{14}\ge2\varepsilon$;
$h^*=3,k=3$: $\frac23-\frac{9}{14}=\frac1{42}\ge3\varepsilon$
($\varepsilon\le1/126$); $h^*=4,k=9$:
$\frac89-\frac{12}{14}=\frac{2}{63}\ge4\varepsilon$ (same bound
$\varepsilon\le1/126$). Both $1/126$ bounds follow from
$\varepsilon_{\max}^2\le 1/15876$. $\square$

### 3.3 The shrunk residual

**Corollary G3 (proved).** Every pair of
R2-tie-amb-narrow$''\cup$R2-amb-narrow$''$ with
$D\ge h^*M(3/14+\varepsilon)$ is soundly declined by Theorem G. Hence the
open part of both classes (the part not settled by a proved decline
theorem) is exactly their intersection with
$$
D<h^*M\Bigl(\frac{3}{14}+\varepsilon\Bigr)
\le\frac{22165}{100000}\,h^*M
\qquad(\varepsilon\le\varepsilon_{\max}),
$$
where $\frac{3}{14}\le\frac{21429}{100000}$ and
$\varepsilon_{\max}\le\frac{736}{100000}$
($\varepsilon_{\max}^2=67725/1254400000\le(736/100000)^2$:
$67725\cdot10^{10}\le736^2\cdot1254400000$; verifier [C]).

In particular, on $h^*=2$ the amb open part needs
$D<M(3/7+2\varepsilon)<0.4433M$, while a tie forces $D\ge M/2$: the
$h^*=2$ tie class is settled and the $h^*=2$ amb open part is the
$D<0.4433M$ band.

## 4. What the rounding step cannot do, and the $h^*=2$ census

### 4.1 Proposition O: mixture rounding does not track $D$

**Proposition O (proved arithmetic; verified finite).** Let $h^*=3$,
$M\ge5$, and let $S$ be the length-$3M$ circular word whose residue class
$0$ mod $3$ is $A^3C^2A^{M-5}$ and whose other two classes are $A^M$. Then
$S$ is primitive, $D=2$, and for the shift mixture
$p=(3/5,1/5,1/5)$ the mixture fold is
$$
\bar n_{c,A}=M-\frac{6}{5}\mathbf1[c=0]-\frac{2}{5}\mathbf1[c=1]
-\frac{2}{5}\mathbf1[c=2],\qquad
\bar n_{c,C}=\frac{6}{5}\mathbf1[c=0]+\frac{2}{5}\mathbf1[c=1]
+\frac{2}{5}\mathbf1[c=2],
$$
so $V=A^3$ and the rounded total is $\mathrm{round}(6/5)=1$ while
$D=2$. Every cap is at most $6/5\le M/4$ for $M\ge5$. Since $V$ has
minimal period $1\ne h^*=3$, the $V$-period gate declines.

*Proof.* $S$ is primitive: every period $p$ maps the two $C$'s (all in class
$0$) to $C$'s, so $p\equiv0\pmod3$; then $p/3$ is a period of the
class-$0$ word $A^3C^2A^{M-5}$, whose two adjacent $C$'s force
$p/3\equiv0\pmod M$. At class $\kappa$ the fold is the class-$0$ fold
shifted by $\kappa$ (Lemma S), so the two $C$'s sit in bin $\kappa$; the
mixture gives bin $c$ the defect mass $2p_c$, i.e. $(6/5,2/5,2/5)$. The
$A$ counts are $M$ minus that mass. Each bin's $A$ count exceeds its $C$
count ($M-6/5>6/5$ for $M\ge3$), so $V=A^3$. Rounding half to even, the
total is $1+0+0=1$; the caps are the same three numbers, at most
$6/5\le M/4$ for $M\ge5$. $\square$

**Consequence (proved for the displayed instance).** A "mixture-centre
rounding" proof of the residual that uses only the exact total $D$ (and
the cap gate) cannot establish that a rounded total of $1$ certifies
$D=1$: the total gate can read $1$ at $D=2$. Such a proof must use the
$V$-period gate and the actual selection law. This is an obstruction to
the candidate method, not to the branch: on the instance the branch still
declines.

### 4.2 The $h^*=2$ census

For $h^*=2$ the two fold profiles are $(a,b)$ and $(b,a)$, the mixture is
$x=pa+(1-p)b$, $y=pb+(1-p)a$, and $x+y=a+b$ componentwise. Exhaustively
over $M=2,\dots,7$, all pairs of compositions of $M$ into four letters,
and $p=k/20$, the verifier computes the rounded total of `out_q` (with
$V_c=\arg\max$ and half-to-even rounding) and finds

* no rounded total $1$ when $D\ge2$ ($488167$ exact cases);
* $\mathrm{round}(x)+\mathrm{round}(2-x)=2$ for every $x=k/20$.

**Conjecture (labelled; one-way).** At $h^*=2$, a rounded total of $1$
implies $D=1$. The census is finite evidence only; no proof is claimed.
If it held, the $h^*=2$ residual would reduce to $D=1$ together with the
$V$-period gate, and Theorem G would cover all $D\ge2$ at $h^*=2$.

## 5. What remains, interface status, and composition

**The exact remaining set (proved reduction).** The part of
R2-tie-amb-narrow$''\cup$R2-amb-narrow$''$ left open after Theorem G
satisfies all of:

* $D<h^*M(3/14+\varepsilon)$ (Corollary G3);
* in the tie class, $h^*\ge3$ or the tie multiplicity is below the table
  of Corollary G2 (at $h^*=2$: none);
* in the open part of the amb class, (P-M1), not class-invariant,
  $\neg$(P-$\Delta^*$), $\neg$QM, $\neg$(v), and $D<0.2217\,h^*M$;
* the mixture-rounding obstruction of Proposition O applies: a
  rounding proof must use $V$-period and the selection law, not $D$.

**Interface status.** The shared `VERIFY_u` and its tag 6 are unchanged
([shared-verify-composition-506.md](shared-verify-composition-506.md)
\S2, [near-periodic-open-pieces-506.md](near-periodic-open-pieces-506.md)
\S2.4). On the pairs covered by Theorem G, `out_q` declines and emits no
certificate, so `VERIFY_u` sees nothing and the (P-sound) clause is
trivially satisfied there (no wrong verified word exists). This is
soundness-side progress only: **the per-truth (P-complete) clause is not
advanced** by a decline, and no truth class of $X10'$ is discharged. A
per-truth (P-complete) proof would need every realised pair of a truth to
produce a verified rotation; the residual pairs above are exactly where
that is unproved.

**Composition.** The unconditional set and constant are unchanged
($U_{\rm aud}=R4\cup W_{R1}\cup H_{\gamma3}$ with $C=2\times10^{15}$, and
$H_V\cup H_{ACAG}^{\rm bal}$ at $B=L$ with $C_{BL}=3\times10^{14}$,
[shared-verify-composition-506.md](shared-verify-composition-506.md)
Theorems 4.4, 4.6, Corollary 4.5). Only the near-periodic open list
changes: the item R2-tie-amb-narrow$''$ at $h^*=2$ is settled (every such
pair is declined), and the remaining near-periodic items are the
$D$-bounded residual above, the marginal band, and full (P-sound)
outside the near-periodic class, exactly as listed in the remainder
note \S6. No composition theorem is restated.

## 6. Finite verifier

`python3 docs/research/verify_506_near_periodic_narrow.py` (standard
library only; exact integer/`Fraction` arithmetic; no Monte Carlo).
Recorded output:

```
[A] toolbox
[ok] [A] ln2<=7/10: 27^7 >= 2^10*10^7
[ok] [A] ln7>=2: 27^2 >= 7*10^2
[ok] [A] ln2000<=125/16: (27/10)^7*(1097/512) >= 2000
[ok] [A] ln331<=6: 27^6 >= 331*10^6
[ok] [A] ln10<=12/5: 27^12 >= 10^17
[ok] [A] lnC0<=26 for C0=331*10^8
[B] Lemma S (shift structure, class-independent total)
[ok] [B] sym primitive (minimal period L)
[ok] [B] sym: n_{c,a}(kappa) = n_{c-kappa,a}(0) for all kappa,c,a
[ok] [B] sym: exact total D = 500 at every class
[ok] [B] sym: multiset of bin tops is class-independent
[ok] [B] tamb primitive (minimal period L)
[ok] [B] tamb: n_{c,a}(kappa) = n_{c-kappa,a}(0) for all kappa,c,a
[ok] [B] tamb: exact total D = 750 at every class
[ok] [B] tamb: multiset of bin tops is class-independent
[ok] [B] rem primitive (minimal period L)
[ok] [B] rem: n_{c,a}(kappa) = n_{c-kappa,a}(0) for all kappa,c,a
[ok] [B] rem: exact total D = 200 at every class
[ok] [B] rem: multiset of bin tops is class-independent
[ok] [B] D1 primitive (minimal period L)
[ok] [B] D1: n_{c,a}(kappa) = n_{c-kappa,a}(0) for all kappa,c,a
[ok] [B] D1: exact total D = 1 at every class
[ok] [B] D1: multiset of bin tops is class-independent
[C] Theorem G arithmetic
[ok] [C] (28+7u/10)/(u+7) <= 301/100 at u=3: 693 = 231*3
[ok] [C] eps_max^2 <= (1/28)^2: 67725/1254400000 <= 1/784
[ok] [C] h*=2 threshold: 2(3/14 + 1/28) = 1/2 (strict for eps < 1/28)
[ok] [C] tie table h*=2, k=2: 1-1/k=1/2 >= 2(3/14+eps)
[ok] [C] tie table h*=3, k=3: 1-1/k=2/3 >= 3(3/14+eps)
[ok] [C] tie table h*=4, k=9: 1-1/k=8/9 >= 4(3/14+eps)
[ok] [C] tie table h*=3, k=2 fails
[ok] [C] tie table h*=4, k=8 fails
[ok] [C] tie table h*>=5 impossible: 1 < 15/14
[ok] [C] residual envelope: 3/14 + eps_max <= 22165/100000
[ok] [C] tie table bound eps_max <= 1/126: 67725/1254400000 <= 1/15876
[ok] [C] N/N* envelope: 16*(11/10)*1e8 = 1.76e9 <= 3e9
[D] Proposition O (mixture rounding does not track D)
[ok] [D] S = A^9 C A A C A A primitive (minimal period 3M)
[ok] [D] fold at class 0 = [A^3 C^2, A^5, A^5], D = 2
[ok] [D] D = 2 (two defects in bin 0)
[ok] [D] V = A^3 (all bin majorities A)
[ok] [D] rounded total = round(6/5)+round(2/5)+round(2/5) = 1
[ok] [D] every cap <= M/4 = 5/4
[ok] [D] V has minimal period 1 != h* = 3 (the V-period gate declines)
[ok] [D] banker's rounding: round(1/2) = 0 (the balanced h*=2 case is total 0)
[E] h* = 2 census (exact, finite) and round identities
[ok] [E] round(x) + round(2-x) = 2 for x = k/20, 0<=k<=40
[ok] [E] h*=2 census: no rounded total 1 with D>=2 (488167 exact cases, M<=7, p=k/20) -- finite evidence for the stated h*=2 conjecture
[F] residual partition (boolean bookkeeping)
[ok] [F] outside the six cases the residual is exactly R2-tie-amb-narrow'' | R2-amb-narrow'' (exhaustive, disjoint)
OK: all near-periodic narrow checks passed
```

The exact blocks are finite evidence for the displayed instances and
inequalities; the all-parameter statements are the arguments in \S\S2-4.

## 7. Limitations and honest open list

* Theorem G is decline-only (one-sided). It does not produce a verified
  rotation, so it does not advance (P-complete).
* The remaining residual is $D<h^*M(3/14+\varepsilon)$ with the
  tie-multiplicity restriction; its (P-sound) analysis (mixture rounding
  with $V$-period and caps, or a certified wrong-output cell) is **open**.
* The $h^*=2$ conjecture is verified finite only ($M\le7$, $p=k/20$); it
  is labelled a conjecture, not a proof.
* Constants are explicit but crude ($C_0$ inherited; the Hoeffding
  exponent unoptimised); $L<2000$ is outside the branch; $u\ge3$.
* No length selector, no $B>L$ statement, no milestone completion, no
  Lean, no manuscript change.

## 8. Ledger

* **Question.** Settle the residual R2-tie-amb-narrow$''$ and
  R2-amb-narrow$''$ at exactly $\varepsilon=1/20$: an $O(nL)$ decision
  step fitting the shared `VERIFY_u` with (P-sound) and (P-complete) and
  a sample need within a constant of $N^*$ on every truth, with explicit
  constants; or an explicit obstruction for the candidate methods, or
  the largest self-contained piece with the exact remainder.
* **Result.** Lemma S makes $D$ class-independent. Theorem G proves a
  selection-free decline for $D\ge h^*M(3/14+\varepsilon)$,
  $\varepsilon^2=225(28+(7/10)u)/(6272Ls)\le\varepsilon_{\max}^2
  =67725/1254400000$, at $N=\lceil16Ls\rceil$ (within $3\times10^9N^*$
  by the imported envelope). Corollaries: R2-tie-amb-narrow$''$ is
  settled at $h^*=2$ (all pairs declined); $k$-way ties close for
  $(2,\ge2),(3,\ge3),(4,\ge9)$; the open residual is exactly the
  $D<h^*M(3/14+\varepsilon)$ part. Proposition O
  shows mixture rounding can give total $1$ at $D=2$ with caps passing,
  so a rounding proof needs $V$-period and the selection law. The
  $h^*=2$ census supports, but does not prove, a no-undercount
  conjecture. (P-complete) is not advanced; no $X10'$ class is
  discharged; the composition is unchanged.
* **Epistemic class.** Analytical research note with exact finite
  verification. Lemma S and Theorem G with its corollaries and
  Proposition O are proved here; the census is verified finite; the
  $h^*=2$ no-undercount claim is a labelled conjecture. Read law, gates,
  ceiling, Lemma R$'$, Lemma 4.1$'$, Lemma 3.5, Theorems A/C$'$/E/M and
  the residual partition are imported at their audited statements.
* **Assumptions.** Exactly $\varepsilon=1/20$ symmetric substitution;
  primitive circular singleton-fibre truths; $h=B=L$ slice; $L\ge2000$;
  $u\ge3$; realised $h^*\in H_{\rm div}$; Definition P/V of composition3;
  sharp $B=L$ lower bound $10^{-8}L(u+\ln L)$ (imported); standard
  toolbox of \S1.
* **Evidence.** Proofs in \S\S2-4; the exact verifier output in \S6
  (Lemma S on four cells, the $\varepsilon$ envelope and tie table,
  Proposition O, the $h^*=2$ census, the residual partition).
* **Failed approaches.** Proving the residual empty by a max-mean or
  margin argument: Lemma M and Theorem E fail there by definition.
  Proving the residual empty by mixture-centre rounding on $D$:
  Proposition O gives total $1$ at $D=2$ (with caps passing); the
  $V$-period gate, not $D$, is what declines it. Proving
  $h^*=2$ no-undercount in general: not completed; only the finite census
  is claimed.
* **Recommended next packet.** (i) The remaining residual
  $D<h^*M(3/14+\varepsilon)$: a mixture rounding proof that tracks
  $V$-period and the per-bin caps, or a certified wrong-output cell. (ii)
  A proof (or counterexample) for the $h^*=2$ no-undercount conjecture.
  (iii) Independent audit of this note (Lemma S's use, Theorem G's
  budget, Proposition O's arithmetic, the census). (iv) (P-complete) for
  all primitive length-$L$ truths and (P-sound) outside the near-periodic
  class stay with $X10'$.
* **Branch and commit.** `research/506-s49-npnarrow-20261212`, based on
  `origin/optimal-noisy` at `070d02ed`; this note and
  `verify_506_near_periodic_narrow.py` are committed on it (see
  `git log -1` on the branch). Not merged.
