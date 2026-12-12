# Closing the near-periodic residual band at 5%: the $h^*=2$ undercount in full, and mixture-centre soundness for general $h^*$ (#506 milestone 2, $B=L$ slice)

Status: **research note, new result; independently audited at `adb7fd6`
(`near-periodic-band2-audit-506.md`): PASS. Repairs R1-R3, Theorem H2-close
and Theorem BN hold at the mixture centre; the 224488-case exhaustion is
reproduced. Two one-line gaps in the `M >= 9` shape split: SC2 drops
`a_3, b_3`, and SC3's stated symmetry maps to the already-excluded crossed
case. The noisy-count transfer is open. No Lean; no manuscript change.** Session 49, 2026-12-12, branch
`research/506-s49-npband2-20261212`, based on
`origin/research/506-s49-npband-20261212` at `021ff06`. This note works
only on the $B=L$ branch ($h=L$) at exactly $\varepsilon=1/20$. It does
not solve milestone 2, does not discharge $X10'$, and claims no general
lower bound. A decline is not a completeness result.

**What this note builds on (no silent revision).** The base note
[near-periodic-band-506.md](near-periodic-band-506.md) (`021ff06`) proves
Lemma MC ($\bar D\ge D$), Lemma RB ($R=1\Rightarrow D\le1+\frac32 h^*$),
and Theorem H2 at $h^*=2$ except the case $V_0\ne V_1$, rounding error
$E\le-1$, $D\in\{3,4\}$. Its independent audit is now available:
`docs/research/near-periodic-band-audit-506.md` on
`research/506-s49-npbaudit-20261212` at `9a30a31`, verdict **PASS with
two repairable proof errata and one missing step** (no FAIL of a
claimed result; Lemma RB is correct with $V=\arg\max\bar n$ as defined,
not $\arg\max X$). This note takes Lemma MC and Lemma RB as **proved
there**, **repairs the two Theorem H2 errata and supplies the missing
$V$-rotation step in §2.0** (stating explicitly that these repair the
audited note at `021ff06` per the audit at `9a30a31`), and adds
exactly the missing cases: the $h^*=2$ remainder (§2) and the
general-$h^*$ residual decision step (§3). Its finite check [C]
independently recomputes the $M\le8$, $D\in\{2,3,4\}$ all-real-$p$
census; it neither edits nor replaces the base note's claims. The
narrow note (Lemma S, Theorem G, Proposition O) is
`docs/research/near-periodic-narrow-506.md` on
`origin/research/506-s49-npnarrow-20261212`, cited at its audited
statements by path (not on this base, hence not linked).

**Headline results.** (0) **Audit repairs (§2.0):** the two Theorem H2
proof errata of the audit at `9a30a31` are repaired (the false equality
$D=2M-s_V$ is replaced by $D\le2M-s_V$ with the completed argument, and
the half-to-even boundary is split at $>1/2$ with $X_k$ used at
equality), and the missing step "$V$ is a rotation of $V^*$" is proved.
(1) **Theorem H2-close (proved, modulo Lemma RB and the repaired
H2(a),(b) of §2.0): at $h^*=2$, $R=1$ implies $D=1$, for all $M$ and
all real $p$.** The remaining case $V_0\ne V_1$, $D\in\{3,4\}$ is closed
by the $A+B=2M-3$ / $2M-4$ shape split for $M\ge9$ (§2) and an exact
all-real-$p$ exhaustion for $M\le8$ (224488 cases, verifier [C]); no
counterexample cell exists. (2) **Theorem BN (proved at the mixture
centre): for every $h^*\in H_{\rm div}$ (so $M\ge7h^*$ in the branch),
every fold profile and every selection distribution $p$, if the rounded
total is $R=1$ and $V$ has minimal period exactly $h^*$, then $D=1$ and
the unique rounded-$1$ entry is the true defect, so the Lemma 3.5 output
is $[S]$.** In particular no certified wrong-output cell exists at the
mixture centre under $M\ge7h^*$ — for *any* $D$, so the residual-band
hypothesis $D<h^*M(3/14+\varepsilon)$ is not needed for this step. The
cap gate is automatic at $R=1$ and the top gate only ever declines, so
neither is used. (3) **Verified finite:** 252848 exact sweep trials at
$h^*=3,4,5$ (3430 hits with $R=1$ and $V$ primitive; every hit has
$D=1$ and rotation-checked correct output), the penalty identity
$\bar D=D+\sum_\kappa p_\kappa P_\kappa$, and controls reproducing
Proposition O (declined by the $V$-period gate) and a $D=1$
correct-output cell. **What is not proved:** the passage from the
mixture centre to the actual noisy counts of `out_q` (imported
Theorem B good events, whose hypotheses are not redone here), full
(P-sound) over $\mathcal C_{506}$, any (P-complete) clause, and $X10'$.
The composition, interface and constants are unchanged (§5).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2; exactly $\varepsilon=1/20$ symmetric substitution;
primitive circular singleton own-length $L$-spectrum fibre truths of
unknown length $h\ge L\ge2$; branching allowed; $n$ iid uniform-start
oriented reads of common length $L$; the estimator gets neither $h$ nor
$B$; target $N_A\le C N^*(B,L,\delta)$ uniformly in $B\ge L$,
$0<\delta\le1/8$; worst-case word-RAM $O(nL)$ for $n\ge1$ including
preprocessing and output).

Sources used on this base, at their audited statements:
[near-periodic-band-506.md](near-periodic-band-506.md) (Lemma MC, Lemma
RB, Theorem H2(a),(b) as repaired in §2.0 per the audit at `9a30a31`,
the $E\le-1$ reduction, §5 framing);
[near-periodic-remainder-506.md](near-periodic-remainder-506.md)
(Theorem D$'''$; residual classes R2-tie-amb-narrow$''$ and
R2-amb-narrow$''$; Lemma CI; Lemma 4.1$''$);
[near-periodic-final-506.md](near-periodic-final-506.md) (`out_q` §4.1,
Theorem B, Lemma 3.5, $H_{\rm div}$, $M\ge\sqrt{L\ln L}$);
[near-periodic-corner-506.md](near-periodic-corner-506.md) (Theorem E,
Lemmas M, N);
[near-periodic-marginal-fix-506.md](near-periodic-marginal-fix-506.md)
((P-$\Delta^*$), $u^*$, (P-M1), Lemma R$'$, Lemma 4.1$'$);
[near-periodic-open-pieces-506.md](near-periodic-open-pieces-506.md)
(tag-6 certificate, Definition P/V);
[composition3-promise-506.md](composition3-promise-506.md) (Definitions
P/V, $X10'$);
[shared-verify-composition-506.md](shared-verify-composition-506.md)
(shared `VERIFY_u`, tag 6, $H_V$);
[full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md)
($10^{-8}L(t+\ln L)\le N^*(L,L,\delta)$). Lemma S, Theorem G and
Proposition O are imported from the narrow note by path (above).

Companion bounded verifier:
[`verify_506_near_periodic_band2.py`](verify_506_near_periodic_band2.py)
(standard library only; integers and `Fraction`; no floats, no Monte
Carlo). Recorded output in §6.

Labels: **proved** (written argument), **verified finite** (exact bounded
computation, evidence only), **imported** (proved in an accepted note),
**open**.

## 0. Result summary

| Item | Verdict |
|---|---|
| Pair lemma $\mathrm{round}(x)+\mathrm{round}(s-x)\ge f(s)$ | **proved** (§2.1) |
| $h^*=2$, $D\in\{3,4\}$, $M\ge9$: $R=1$ impossible (shape split) | **proved** (§2.2) |
| $h^*=2$, $M\le8$, $D\in\{2,3,4\}$, all real $p$: no $R=1$ | **verified finite** (§2.3) |
| $h^*=2$ conjecture: $R=1\Rightarrow D=1$ in full | **proved** mod. repaired H2/RB (§2.3) |
| Audit repairs R1-R3 at `9a30a31` (H2(a) inequality, H2(b) boundary, $V$ rot. $V^*$) | **repaired** (§2.0, §3.2) |
| Penalty identity $\bar D=D+\sum p_\kappa P_\kappa$ | **proved** (§3.1) |
| General $h^*$: $R=1$, $V$ primitive, $M\ge7h^*$ $\Rightarrow$ $D=1$, correct entry | **proved** at mixture centre (§3) |
| General-$h^*$ sweeps ($h^*=3,4,5$): hits all $D=1$, output $=[S]$ | **verified finite** (§4) |
| Wrong-output cell at mixture centre, $M\ge7h^*$ | **none exists** (Theorem BN) |
| Noisy-count transfer; full (P-sound); (P-complete); $X10'$ | **unchanged, open** (§5) |

## 1. Setting, imports, and the geometry $M\ge7h^*$

The abstraction is exactly the base note's mixture-centre decision step.
Throughout $\varepsilon=1/20$, letters $A<C<G<T$, $t=\log_2(1/\delta)$,
$u=\lceil\max(3,t)\rceil$, $s=u+\ln L$, $H_{\max}=\sqrt{L/\ln L}$,
$H_{\rm div}=\{h:h\mid L,\ h<L,\ h\le H_{\max}\}$, $M_h=L/h$. Truth slice
$h=B=L$: $S$ primitive circular of length $L$. For realised
$h^*\in H_{\rm div}$, $M=M_{h^*}$: fold counts $n_{c,a}(\kappa)$,
$M_T(\kappa)$, $u^*$, $\Delta^*$ as in the base note §1; exact total
$D=\sum_c(M-\max_a n_{c,a}(0))$; selection distribution $p_\kappa$;
mixture $\bar n_{c,a}=\sum_\kappa p_\kappa n_{c,a}(\kappa)$;
$\bar D=\sum_c(M-\max_a\bar n_{c,a})$; $X_{c,a}=\mathrm{round}(\bar
n_{c,a})$ (half-to-even); $V_c=\arg\max_a\bar n_{c,a}$ (letter order on
ties); $R=\sum_c\sum_{a\ne V_c}X_{c,a}$. `out_q` declines unless $h^*$
defined, $V$ minimal period exactly $h^*$, every bin top frequency
$\ge3/4$, every class defect cap $\le M/4$, rounded total $=1$; then it
outputs the Lemma 3.5 rotation class. The cap gate is automatic when
$R=1$ (per-bin rounded off-sums are $\le R=1\le M/4$ for $M\ge4$, base
note §5); the top gate can only decline.

**Imported (proved in the base note).** Lemma S (narrow note):
$n_{c,a}(\kappa)=n_{c-\kappa,a}(0)$, $D$ class-independent. Lemma MC:
$\bar D\ge D$, letter totals class-independent. Lemma RB: $D\le\bar
D\le R+\frac32h^*$; $R=1\Rightarrow D\le1+\frac32h^*$, with integer
rounding error $E$. Theorem H2: at $h^*=2$, (a) $R=1$ and $V_0=V_1$
imply $D=1$; (b) $V_0\ne V_1$ excludes $D=2$, and $E\ge0$ with $R=1$
implies $D=1$. Hence at $h^*=2$ the only open case after the base note
was $V_0\ne V_1$, $E\le-1$, $D\in\{3,4\}$ (Lemma RB gives $D\le4$;
$D=2$ excluded; $D=0$ excluded by primitivity of $S$). Theorem G
(narrow note): $D\ge h^*M(3/14+\varepsilon)$ makes the top gate fail,
hence decline, with probability $\ge1-\delta/C_0$ for every $p$.
Proposition O (narrow note): at $h^*=3$, $D=2$ can have $R=1$ with caps
passing, but $V$ is then constant, so the $V$-period gate declines it.

**Geometry.** In the branch $L\ge2000$ and $\ln L>7$ ($e<14/5$ by the
exact series bound and $(14/5)^7<2000\le L$, verifier [A]; also the
narrow toolbox). For $h^*\in H_{\rm div}$, $(h^*)^2\le L/\ln L$, so
$7(h^*)^2\le 7L/\ln L\le L=Mh^*$, i.e.

$$
M\ \ge\ 7h^* .
$$

Theorem BN uses only this consequence (plus $M\ge7$).

## 2. Closing $h^*=2$: $R=1$ implies $D=1$ in full

Write the class-0 rows as $a$ (bin 0) and $b$ (bin 1), $p=p_0$,
$x=\bar n_{0,\cdot}=pa+(1-p)b$, $y=\bar n_{1,\cdot}=pb+(1-p)a$, so
$x_i+y_i=a_i+b_i=:s_i$ for each letter $i$. Let $A=\max a$,
$B=\max b$, $D=2M-A-B$. By the symmetry $(a,b,p)\mapsto(b,a,1-p)$
($R$ and $D$ invariant, bins swapped) assume $p\ge1/2$; at $p=1/2$,
$x=y$, so $V_0=V_1$ and imported H2(a) applies. Thus $p>1/2$ below.

**Goal.** Assume $R=1$ and $D\in\{3,4\}$; derive a contradiction for
$M\ge9$. ($D=2$ is excluded by H2: $V_0=V_1$ gives $D=1$ by H2(a),
$V_0\ne V_1$ is impossible by H2(b). $D\ge5$ by Lemma RB. $D=0$ by
primitivity.)

If $V_0=V_1$, H2(a) gives $D=1$, a contradiction; hence $V_0\ne V_1$.
Let $\alpha,\beta$ be the (unique-row) maximising letters of $a,b$
after writing $A=M-t_1$, $B=M-t_2$ ($t_1+t_2=D$); if a row maximum is
tied, $\alpha$ is the tie-broken maximiser and $t_1$ is still
$M-A=\sum_{i\ne\alpha}a_i$.

### 2.0 Audit repairs (repairing the audited note at `021ff06` per the audit at `9a30a31`)

The audit of the base note is PASS with two repairable proof errata in
Theorem H2 and one missing step. The repairs, stated here explicitly so
that no audited claim is silently revised:

**Repair R1 (Theorem H2(a), the $V_0=V_1$ case).** The audited proof
displays $D=2M-s_V=\sum_{i\ne V}s_i$, which is not an identity:
$A\ge a_V$ and $B\ge b_V$ give only
$$
D=2M-A-B\ \le\ 2M-a_V-b_V\ =\ 2M-s_V\ =\ \sum_{i\ne V}s_i .
$$
The audit's counterexample: $M=10$, $a=(10,0,0,0)$, $b=(0,9,1,0)$,
$p=1/2$ has $V=(A,A)$, $s_V=10$, $D=1$ but $2M-s_V=10$
(verifier [H]). The audited proof's first step is unchanged: if some
$i\ne V$ has $s_i\ge2$, then $X_i+Y_i\ge s_i-1\ge1$, and in fact
$X_i+Y_i\ge2$ (for $s_i=2$: $\mathrm{round}(x)+\mathrm{round}(2-x)=2$;
$s_i=3$: $\ge2$; $s_i\ge4$: $\ge s_i-1\ge3$), so $R\ge2$; hence
$s_i\le1$ for all $i\ne V$. If $D\ge2$ then
$\sum_{i\ne V}s_i\ge D\ge2$ with every $s_i\le1$ integer, so at least
two indices have $s_i=1$. For such an index $X_i+Y_i\in\{0,1\}$
(both round up would need $x_i>1/2$ and $y_i>1/2$). Since $R=1$, at
most one has $X_i+Y_i=1$; for another, $X_i+Y_i=0$ with $x_i+y_i=1$
forces $x_i=y_i=1/2$, hence $p=1/2$ ($a_i,b_i$ integers with
$a_i+b_i=1$, so $a_i\in\{0,1\}$ and $p a_i+(1-p)(1-a_i)=1/2$ has the
unique solution $p=1/2$); then $x=y$ and $R=2\sum_{i\ne V}X_i$ is
even, contradicting $R=1$. Hence $D\le1$, and $D\ge1$ by primitivity.

**Repair R2 (Theorem H2(b), half-to-even boundary).** The audited
$D=2$ split uses conditions of the form "$Y_\alpha\ge1$ when
$(1-p)(M-1)\ge1/2$". With half-to-even, $\mathrm{round}(1/2)=0$, so the
correct threshold is $>1/2$; at equality the remaining off-max entries
still force $R\ge2$. The audit's boundary cell: $M=3$,
$a=(2,1,0,0)$, $b=(0,0,2,1)$, $p=3/4$ has
$y_\alpha=(1-p)(M-1)=1/2$ (so $Y_\alpha=0$), $V_0\ne V_1$, $D=2$, and
$R=X_j+Y_k=\mathrm{round}(p)+\mathrm{round}(p)=2$ (verifier [H]). The
same strictness caveat applies to every case that splits at $1/2$.
The conclusion "$D=2$ is impossible when $V_0\ne V_1$" is unchanged;
$M=2$ remains covered only by the exact exhaustion, which is moot in
the branch ($h^*=2$ gives $M=L/2\ge1000$).

**Repair R3 (missing step: $V$ is a rotation of $V^*$).** At $D=1$,
$R=1$, the base note's §5 concludes "$S$ is $V$ off one position", but
$D=1$ gives that $S$ is $V^*$ off one position, where $V^*=W$ is the
exact folded majority $\arg\max_a n_{c,a}(0)$; the step $V=\text{rotation
of }V^*$ is needed. It is supplied by the entry-correctness part (iii)
of Theorem BN in §3.2 below (in the branch $M\ge7h^*$): at $D=1$, $R=1$
and $V$ primitive, the case $V\ne\text{shift}_{\kappa_0}(W)$ is
impossible, so $V=\text{shift}_{\kappa_0}(W)$ is a rotation of $V^*$.
The audit verifier checked the same step for every $R=1$, $D=1$,
$V_0\ne V_1$ case at $M\le5$; here it is proved, not sampled.

With R1-R3, Theorem H2(a),(b) stand as repaired statements, and §2.2
below uses only their conclusions ($V_0=V_1\Rightarrow D=1$; $D=2$
impossible for $V_0\ne V_1$).

### 2.1 Pair lemma

**Lemma P (proved).** For integer $s\ge0$ and real $x$,
$\mathrm{round}(x)+\mathrm{round}(s-x)\ge f(s)$, where $f(0)=0$,
$f(s)=s$ for even $s\ge2$, $f(s)=s-1$ for odd $s$.

*Proof.* $\mathrm{round}(t)\ge t-\tfrac12$ always, with equality iff $t$
is a half-integer rounding down. Summing gives $\ge s-1$. Equality
$s-1$ needs both roundings to round down by $1/2$: $\lfloor
x\rfloor$ and $\lfloor s-x\rfloor$ both even, summing to $s-1$, so
$s$ is odd. Hence even $s$ gives $\ge s$. $\square$

### 2.2 The shape split

*Case $\alpha=\beta$ ($M\ge9$).* $x_\alpha\ge M-\max(t_1,t_2)\ge M-4$
while $x_i\le\max(t_1,t_2)\le4$ for $i\ne\alpha$; $M-4>4$, so
$V_0=V_1=\alpha$, contradicting $V_0\ne V_1$.

*Case $\alpha\ne\beta$.* Relabel letters $\alpha=0$, $\beta=1$
(the argument below uses only strict inequalities and the
$(V_0,V_1)$ case list, never the tie order). Then $a_0=M-t_1$,
$a_1+a_2+a_3=t_1$; $b_1=M-t_2$, $b_0+b_2+b_3=t_2$; $t_1+t_2=D\in\{3,4\}$.
For $M\ge7$: $x_0+x_1=s_0+s_1\ge2M-4$, so $\max(x_0,x_1)\ge M-2>4\ge
x_2,x_3$ (each $\le\max(t_1,t_2)\le4$), and similarly for $y$; hence
$V_0,V_1\in\{0,1\}$. The options $(0,0),(1,1)$ contradict $V_0\ne V_1$.
Option $(1,0)$ (crossed): $R\ge\mathrm{round}(x_0)$ with
$x_0=p(M-t_1)+(1-p)b_0>p(M-t_1)>(M-4)/2\ge3/2$ for $M\ge7$, so
$\mathrm{round}(x_0)\ge2$ and $R\ge2$, a contradiction. It remains
$(V_0,V_1)=(0,1)$, where $R$ excludes letter $0$ in bin $0$ and letter
$1$ in bin $1$. Four subcases on $(a_1\ge1?,b_0\ge1?)$; note
$\mathrm{round}(t)\ge1\iff t>1/2$ and $\mathrm{round}(t)\ge2\iff
t\ge3/2$ for $t\ge0$ (half-to-even), and $p>1/2$.

*SC1: $a_1\ge1$, $b_0\ge1$.* $x_1=p a_1+(1-p)(M-t_2)\ge p>1/2$ and
$y_0=(1-p)(M-t_1)+p b_0\ge p>1/2$; both letters are off-max, so
$R\ge2$.

*SC2: $a_1\ge1$, $b_0=0$.* $x_1\ge p a_1>1/2$, so
$\mathrm{round}(x_1)\ge1$. If $a_2\ge1$ then $x_2\ge p a_2>1/2$ and
$R\ge2$; hence $a_2=a_3=0$ and $t_1=a_1$. If $b_2\ge1$ then
$y_2=p b_2+(1-p)a_2\ge p>1/2$ and $R\ge2$; hence $b_2=b_3=0$ and
$t_2=0$. Then $D=t_1$ and
$x_1=p t_1+(1-p)M=t_1+(1-p)(M-t_1)\ge t_1=D\ge3$, so
$\mathrm{round}(x_1)\ge D\ge3$ and $R\ge3$.

*SC3: $a_1=0$, $b_0\ge1$.* Symmetric to SC2 (swap $a\leftrightarrow b$,
$p\leftrightarrow1-p$): the deductions give $t_1=0$, $t_2=b_0=D$, and
$y_0=t_2+(1-p)(M-t_2)\ge D\ge3$, so $R\ge3$.

*SC4: $a_1=b_0=0$.* All defects lie in letters $2,3$:
$s_2+s_3=t_1+t_2=D$. By Lemma P with $x_2+y_2=s_2$, $x_3+y_3=s_3$,
$R\ge f(s_2)+f(s_3)$. For $D=3$ the partitions give
$2,2,2,2$; for $D=4$ they give $4,2,4,2,4$ (verifier [B]); in both
cases $R\ge2$.

All cases contradict $R=1$. $\square$ (for $M\ge9$; the
$\alpha\ne\beta$ thresholds need only $M\ge7$.)

### 2.3 Finite remainder and conclusion

For $M\le8$ the verifier [C] enumerates **all** pairs of compositions
with $D\in\{2,3,4\}$ and **all real $p$** (exact breakpoints where some
$x_i$ is a half-integer or some argmax changes, plus one interior
point per interval; the reflected breakpoints for $y_i(p)=x_i(1-p)$
coincide with those for $x_i$): 224488 exact cases, no rounded total
$1$. Combined with §2.2, the repaired H2(a),(b) (§2.0), Lemma RB and
primitivity ($D\ge1$):

**Theorem H2-close (proved modulo the repaired H2(a),(b) and Lemma
RB).**
*At $h^*=2$, for every $M$ and every real $p$, $R=1$ implies $D=1$.*
The $h^*=2$ no-undercount conjecture of the narrow note is thereby
settled (as a mixture-centre statement; see §5 for the transfer
caveat). No counterexample cell exists at $h^*=2$.

## 3. General $h^*$: the mixture-centre decision step is sound

Fix $h^*\in H_{\rm div}$ with $M\ge7h^*$ (§1), any fold profile
$n_{\cdot,\cdot}(0)$, any selection distribution $p$. Let
$W_c=\arg\max_a n_{c,a}(0)$ (letter-order ties),
$r_c=M-\max_a n_{c,a}$, so $D=\sum_c r_c$ and
$\sum_{a\ne W_c}n_{c,a}=r_c$. Let $\kappa_0=\arg\max_\kappa p_\kappa$
(smallest index on ties), $p_0=p_{\kappa_0}\ge1/h^*$.

### 3.1 Penalty identity and bound

**Lemma PEN (proved).** With
$P_\kappa=\sum_c\bigl(\max_a n_{c,a}(\kappa)-n_{c,a}(\kappa)[V_c]\bigr)
\ge0$ (integers),
$\bar D=D+\sum_\kappa p_\kappa P_\kappa$.

*Proof.* $\sum_\kappa p_\kappa P_\kappa
=\sum_c\bigl[\sum_\kappa p_\kappa\max_a n_{c,a}(\kappa)
-\bar n_{c,V_c}\bigr]$. By Lemma S,
$\sum_c\max_a n_{c,a}(\kappa)$ is $\kappa$-independent, equal to
$h^*M-D$; and $\sum_c\bar n_{c,V_c}=h^*M-\bar D$. Subtracting gives
the identity. $\square$

**Case A bound (proved).** Suppose $V_c=W_{c-\kappa_0}$ for all $c$
($V$ is the $\kappa_0$-shift of $W$; then $V$ primitive implies $W$
primitive). For every $\kappa\ne\kappa_0$, $P_\kappa\ge M-2D$.

*Proof.* Reindex $i=c-\kappa$:
$P_\kappa=\sum_i\bigl(\mathrm{top}_i-n_{i,V_{i+\kappa}}(0)\bigr)$ with
$\mathrm{top}_i=M-r_i$ and $V_{i+\kappa}=W_{i-s}$, $s=\kappa_0-\kappa
\ne0$. Terms are $\ge0$. Since $W$ is primitive it is not invariant
under shift by $s$, so some $i$ has $W_{i-s}\ne W_i$; for that $i$,
$n_{i,W_{i-s}}\le\sum_{a\ne W_i}n_{i,a}=r_i$, so the term is
$\ge(M-r_i)-r_i=M-2r_i\ge M-2D$. $\square$

### 3.2 Theorem BN

**Theorem BN (proved at the mixture centre).** *Assume $M\ge7h^*$,
$R=1$, and $V$ has minimal period exactly $h^*$. Then $D=1$, and the
unique off-max entry with rounded value $1$ is the true defect entry
in $V$-coordinates; consequently the Lemma 3.5 output is $[S]$.*

*Proof.* Lemma RB (imported) gives $D\le\bar D\le1+\frac32h^*$.
$D=0$ contradicts primitivity of $S$. Suppose $D\ge2$ (first part).

*Case B: $V\ne$ shift$_{\kappa_0}(W)$.* Some bin $c_0$ has
$W_{c_0-\kappa_0}\ne V_{c_0}$. That letter is off-max in bin $c_0$ and
$\bar n_{c_0,W_{c_0-\kappa_0}}\ge p_0(M-r_{c_0-\kappa_0})
\ge (M-D)/h^*$. Now $M-D\ge7h^*-1-\frac32h^*=\frac{11}2h^*-1>
\frac32h^*$, so the entry exceeds $3/2$, its rounding is $\ge2$, and
$R\ge2$ — contradiction. (Verifier [A] checks this threshold on a
grid.)

*Case A: $V=$ shift$_{\kappa_0}(W)$.* Then $W$ is primitive. By Lemma
PEN and the Case A bound, $\bar D\ge D+(1-p_0)(M-2D)$ (with
$M-2D\ge4h^*-2\ge2>0$).

- *Subcase $p_0\le1/2$* (so $h^*\ge2$): $\bar D\ge2+\tfrac12(M-2D)
  \ge2+(2h^*-1)=2h^*+1>1+\tfrac32h^*$, contradicting Lemma RB.
- *Subcase $p_0>1/2$:* call $(c',a)$, $a\ne W_{c'}$, a **defect pair**
  if $r_{c',a}:=n_{c',a}>0$. Its mixture entry at bin $c'+\kappa_0$,
  letter $a$ (off-max, since $V_{c'+\kappa_0}=W_{c'}\ne a$) satisfies
  $\bar n_{c'+\kappa_0,a}\ge p_0 r_{c',a}\ge p_0>1/2$, so it rounds
  to $\ge1$. If there are $\ge2$ defect pairs, the entries are
  distinct (distinct bins or distinct letters) and $R\ge2$. If there
  is exactly one defect pair $(c',a)$ then $r_{c',a}=D$: if $D\ge3$
  the entry exceeds $3/2$ and rounds to $\ge2$; if $D=2$ the entry is
  $\ge2p_0$, which exceeds $3/2$ when $p_0>3/4$, while
  $p_0\le3/4$ gives $1-p_0\ge1/4$ and
  $\bar D\ge2+\tfrac14(M-4)\ge2+\tfrac14(7h^*-4)>1+\tfrac32h^*$
  (equivalent to $M>6h^*$), again contradicting Lemma RB.

Hence $D\ge2$ is impossible in all cases.

*Entry correctness at $D=1$ (this also supplies the audit's missing
step R3 of §2.0).* Now the unique defect is
$r_{c',a}=1$. Case B is impossible as above
($(M-1)/h^*\ge7-1/h^*>3/2$). In Case A, Lemma PEN gives
$\sum_{\kappa\ne\kappa_0}p_\kappa P_\kappa=\bar D-1\le\frac32h^*$
(Lemma RB) with $P_\kappa\ge M-2$, so
$1-p_0\le\frac{3h^*}{2(M-2)}\le\frac{3h^*}{2(7h^*-2)}\le\frac{3}{10}
<\frac12$ (verifier [A]; if $h^*=1$ then $p_0=1$ directly). The true
entry $E=(c'+\kappa_0,a)$ has $\bar n_{E}\ge p_0>1/2$, hence rounds
to $\ge1$; since $R=1$ it is the unique rounded-$1$ entry. The
$V$-periodic word is the $\kappa_0$-rotation of the $W$-periodic
word and the defect residue shifts from $c'$ to $c'+\kappa_0$, so by
Lemma 3.5 (imported) applied to $V$ the output class is $[S]$.
Summarising the three conclusions: (i) $D=1$; (ii) the unique
rounded-$1$ entry is the true defect entry in $V$-coordinates;
(iii) $V=\text{shift}_{\kappa_0}(W)$, i.e. $V$ is a rotation of the
exact folded majority $V^*=W$ (Case B is impossible at $D=1$).
$\square$

**Corollaries (proved at the centre).** (i) No tuple
$(h^*,T,S,p)$ with $M\ge7h^*$ gives $R=1$, $V$-period gate passing,
caps passing (automatic) and wrong output: Theorem BN excludes it.
Any purported wrong-output cell must therefore defeat something else
(the centre-to-noisy transfer, realised-$h^*$ selection outside
$H_{\rm div}$, or $B>L$) — it cannot defeat this decision step.
(ii) On the residual band $D<h^*M(3/14+\varepsilon)$ the decision is
sound (truth or decline); by Theorem BN the band hypothesis is in
fact unnecessary for the step — for $D$ above the band, imported
Theorem G declines via the top gate with probability
$\ge1-\delta/C_0$. (iii) Proposition O is consistent: there
$V=A^3$ is not primitive, so Theorem BN does not apply and the gate
declines.

## 4. Finite exact verification

`python3 docs/research/verify_506_near_periodic_band2.py` (exact;
~70 s). It checks: [A] $e<14/5$ by exact series bound, $(14/5)^7<2000$,
and the BN/H2 thresholds on a grid; [B] Lemma P minima and the
$D=3,4$ partitions; [C] the $h^*=2$ all-real-$p$ exhaustion
$M\le8$, $D\in\{2,3,4\}$ (224488 cases, no $R=1$); [D] the SC2
identity on exact cells; [E] Lemma PEN on 60 exact cells; [F]
Proposition O ($R=1$, $D=2$, $V=A^3$: declined) and a $D=1$ control
($h^*=3$, $M=21$, $W=ACG$, $p=(991,5,4)/1000$: $R=1$, $D=1$, entry
$(1,T)$, output rotation-checked $=[S]$); [G] sweeps over
$h^*=3,4,5$, $M\in\{7h^*,7h^*+3\}$, primitive and constant $W$,
$D\in\{1,2,3\}$ defect placements, two-shift mixtures
$p=(1-q)e_0+qe_k$ at all exact breakpoints and interval midpoints:
252848 trials, 3430 hits ($R=1$, $V$ primitive), in every hit
$D=1$, $V$ is a rotation of the exact majority $V^*$, and the output
word is a rotation of the constructed truth; [H] the two audit-repair
cells (the H2(a) inequality with equality false, and the H2(b)
half-to-even boundary cell with $R=2$).
These are finite evidence for the displayed instances; the
all-parameter statements are the arguments of §§2–3.

## 5. Interface, composition, and what remains open

The certificate is the unchanged tag-6 structural one
([near-periodic-open-pieces-506.md](near-periodic-open-pieces-506.md)
§1; [shared-verify-composition-506.md](shared-verify-composition-506.md)
§2): $g$ is $V$ repeated with one position changed, `VERIFY_u` accepts
in $O(L)\subseteq O(nL)$. A decline emits no certificate, so declined
pairs trivially satisfy the (P-sound) NP-check side. The sample need
$N=\lceil16Ls\rceil\le3\cdot10^9N^*$ (imported envelope) and the
worst-case $O(nL)$ work are unchanged; **the composition and constants
do not change**, and **no (P-complete) truth class of $X10'$ is
discharged** here: Theorem BN is soundness-side only (a decline
produces no verified rotation), and the residual classes'
(P-complete) analysis stays open exactly as in the remainder note.

**Transfer caveat (exact).** Theorem BN is stated for the
mixture-centre decision $X=\mathrm{round}(\bar n)$ of the base/narrow
notes. The branch `out_q` rounds scaled noisy estimates; identifying
the two uses the imported Theorem B good events (exact reference,
alignment fraction, majority, per-letter exactness), whose hypotheses
(e.g. $r_{h^*}\le M_{h^*}/4$, $s\le16L-3$) are *not* reproved here.
Full (P-sound) over all $\mathcal C_{506}$ — including realised
references that are inexact and alignments outside the Theorem B
events — therefore remains **open**, as does (P-complete) on the
residual classes. Nothing open is called proved.

## 6. Finite verifier

`python3 docs/research/verify_506_near_periodic_band2.py` (standard
library only; exact integer/`Fraction` arithmetic; no Monte Carlo).
Recorded output:

```
[A] toolbox
[ok] [A] e < 14/5 by exact series bound (partial+tail = 8877691/3265920)
[ok] [A] (14/5)^7 < 2000, hence e^7 < 2000 <= L, ln L > 7
[ok] [A] BN thresholds (TB)(TA1)(TA2) hold on grid h*=1..200 at M=7h*
[ok] [A] D=1 identity bound: 3h*/(2(7h*-2)) <= 3/10 (p0 >= 7/10)
[B] pair lemma (h*=2, letters 2 and 3)
[ok] [B] round(x)+round(s-x) >= f(s) on exact grid x=k/40, s<=6
[ok] [B] D=3: min over partitions of f(s2)+f(s3) = 2 >= 2
[ok] [B] D=4: min over partitions of f(s2)+f(s3) = 2 >= 2
[C] h* = 2: exhaustive over all real p (M <= 8, D in {2,3,4})
[ok] [C] h*=2 all real p, M<=8, D in {2,3,4}: no rounded total 1 (224488 exact cases)
[D] h* = 2 shape identity (SC2): x_1 = t1 + (1-p)(M-t1) when t2 = 0
[ok] [D] SC2 identity and x_1 >= t1 = D on 50 exact cells (M>=9, p>1/2)
[E] penalty identity Dbar = D + sum p_k P_k
[ok] [E] Dbar = D + sum p_k P_k on 60 exact cells (h*=2..5)
[F] controls: Proposition O decline and a D=1 correct-output cell
[ok] [F] Proposition O cell: R=1, D=2, V=A^3 (period gate declines)
[ok] [F] D=1 control: R=1, D=1, V=ACG, entry=(1,T), output is a rotation of S
[G] general-h* sweeps: R=1 and V primitive imply D=1 with correct output
[G] h*=3 done: trials=41948 hits=748 fails=0
[G] h*=4 done: trials=118728 hits=1894 fails=0
[G] h*=5 done: trials=252848 hits=3430 fails=0
[ok] [G] sweeps: 252848 exact trials, 3430 hits (R=1, V primitive), 0 failures: every hit has D=1, V a rotation of V*, and output=[S]
[H] audit repairs: H2(a) inequality and H2(b) half-to-even boundary
[ok] [H] H2(a) cell M=10: D=1 <= 2M-s_V=10, equality false
[ok] [H] H2(b) boundary cell M=3: y_alpha=1/2 rounds to 0, V=0!=2, D=2, R=2 via X_j=Y_k=1

OK: all near-periodic band2 checks passed
```

## 7. Limitations and honest open list

* Theorems H2-close and BN are mixture-centre statements. The
  noisy-count transfer (Theorem B events under ambiguous alignment),
  full (P-sound) over $\mathcal C_{506}$, and every (P-complete)
  clause remain open; see §5. Theorem H2-close depends on H2(a),(b) of
  the base note, here used as repaired in §2.0 per the audit at
  `9a30a31`; the audit's verdict is PASS with no FAIL of a claimed
  result, but the repairs are this note's restatement, not a new
  independent audit.
* $M\ge7h^*$ is used for general $h^*$ (it holds throughout the
  branch, §1); soundness for $M<7h^*$ at the centre is not claimed
  (outside $H_{\rm div}$ geometry / $L<2000$).
* Constants are inherited and crude; $u\ge3$; no length selector, no
  $B>L$ statement, no milestone completion, no Lean, no manuscript
  change.

## 8. Ledger

* **Question.** (1) Close the $h^*=2$ remaining case
  ($V_0\ne V_1$, $E\le-1$, $D\in\{3,4\}$): prove $R=1\Rightarrow D=1$
  at $h^*=2$ in full, or give an exact counterexample cell.
  (2) General-$h^*$ residual on $D<h^*M(3/14+\varepsilon)$: prove the
  band decision step sound (truth or decline) at sample need within a
  constant of $N^*$, or exhibit a certified wrong-output cell.
* **Result.** (1) Proved (modulo the repaired H2(a),(b) of §2.0 and
  Lemma RB): the $A+B=2M-3$/$2M-4$ shape split $M\ge9$ plus exact
  exhaustion $M\le8$ (224488 cases) close the case; no counterexample
  exists. The two H2 proof errata and the missing $V$-rotation step
  reported by the audit at `9a30a31` are repaired in §2.0.
  (2) Proved at the mixture centre (Theorem BN): $M\ge7h^*$, $R=1$,
  $V$ primitive $\Rightarrow$ $D=1$ with the true defect entry, for
  every $p$ and every fold — hence no wrong-output cell at the centre
  and the band decision is truth-or-decline; the band hypothesis is
  not needed. Composition/interface/constants unchanged; noisy
  transfer and (P-complete)/$X10'$ remain open.
* **Epistemic class.** Analytical research note with exact finite
  verification. Lemma P, the §2.2 shape split, Lemma PEN, the §2.0
  repairs and Theorem BN are proved here (Theorem H2-close modulo the
  repaired H2(a),(b)); sweeps/exhaustions are verified finite.
  Lemma S, MC, RB, Theorem G, Proposition O, Lemma 3.5, Theorem B
  events and the $N^*$ envelope are imported at their audited
  statements.
* **Assumptions.** Exactly $\varepsilon=1/20$; primitive circular
  singleton-fibre truths; $B=L$ slice, $L\ge2000$, $u\ge3$; realised
  $h^*\in H_{\rm div}$ (hence $M\ge7h^*$); Definition P/V; mixture-
  centre rounding decision as in the base note.
* **Evidence.** Proofs §§2–3; verifier output §6 (thresholds, pair
  lemma, 224488-case $h^*=2$ exhaustion, shape identity, penalty
  identity, controls, 252848-trial sweeps with 3430 sound hits).
* **Failed approaches.** Soundness from $D$ alone (Proposition O:
  $R=1$ at $D=2$, gate declines); a wrong-output search over exact
  profiles (none exists at the centre by Theorem BN);
  $E\ge0$-whenever-$R=1$ (false, base note).
  An unrestricted general-$h^*$ pair search was abandoned as
  combinatorically infeasible and replaced by the PEN-identity proof
  plus breakpoint sweeps.
* **Recommended next packet.** (i) Independent audit of this note
  (shape-split thresholds, PEN identity, Case A/B entry bounds,
  $M\ge7h^*$ derivation) — jointly with the pending base-note audit.
  (ii) Noisy-count transfer: exact budgets showing the scaled
  `out_q` rounding reproduces $\mathrm{round}(\bar n)$ decisions
  under ambiguous alignment, or a certified noisy wrong-output cell.
  (iii) (P-complete) on R2-tie-amb-narrow$''\cup$R2-amb-narrow$''$
  and $X10'$, unchanged.
* **Branch and commit.** `research/506-s49-npband2-20261212`, based on
  `origin/research/506-s49-npband-20261212` at `021ff06`; this note
  and `verify_506_near_periodic_band2.py` are committed on it (see
  `git log` on the branch). Not merged.

