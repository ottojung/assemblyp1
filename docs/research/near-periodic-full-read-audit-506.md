# Independent audit of the near-periodic full-read decoding note (#506)

Status: **independent audit**, session 49, 2026-12-11, branch
`research/506-s49-bd5audit-20261211`. The audited packet is
`docs/research/near-periodic-full-read-506.md` together with
`docs/research/verify_506_s49_bldecode5.py` at commit `65c9840` of
`origin/research/506-s49-bldecode5-20261211` (found by
`git diff --stat 696dfa3 65c9840`: two files, 1115 insertions). The audited
branch was not edited. This is an audit of a research note: it settles no
milestone, makes no Lean claim, and changes no goal.

Controlling plan: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(owner directive 2026-12-08; exactly 5% symmetric substitution). The scope
lock is the one stated there: primitive circular singleton own-length
$L$-spectrum fibre truths of unknown length $h\ge L\ge2$, branching allowed,
$n$ iid uniform-start oriented reads of common length $L$, the estimator
receiving neither $h$ nor $B$. This audit stays on the $B=L$ branch
($h=L$), which is the branch the note treats.

Context notes read and used: [full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md)
and its audit [full-read-nstar-sharp-audit-506.md](full-read-nstar-sharp-audit-506.md);
[linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md)
and its audit [linear-time-full-read-decoder-audit-506.md](linear-time-full-read-decoder-audit-506.md);
[alignability-split-full-read-506.md](alignability-split-full-read-506.md)
and its audit [alignability-split-audit-506.md](alignability-split-audit-506.md).

Companion bounded verifier:
[verify_506_s49_bd5audit.py](verify_506_s49_bd5audit.py) (standard library
only; exact `Fraction`/integer arithmetic except where a line is labelled
numeric). It was written from the definitions and does not import the
audited verifier. Recorded output is in §6.

Labels used below: **imported** (a fact proved in another accepted note),
**proof** (written argument, re-derived here), **verified finite** (exact
bounded computation, evidence only), **numeric** (floating point),
**conjecture** (no proof).

## 0. Summary of verdicts

| # | Claim | Verdict |
|---|---|---|
| A1 | Lemma 2.1: $D_p\le2r$ | **PASS** |
| A2 | Lemma 2.2: $D_h\ge M\,d_W(h\bmod p)-2r$ for $h\nmid p$ | **PASS with a stated repair**: the proof only needs $h\not\equiv0\pmod p$; the hypothesis $h\nmid p$ is too strong and, for $h<p$ with $h\mid p$, does not hold |
| A3 | Lemma 2.3: $3D_p\le D_h$ for $h<p$ | **PASS with a stated repair**: for $h\mid p$ the cited Lemma 2.2 does not apply as printed (the inequality itself is true) |
| A4 | Corollary 2.4: $p$ is a candidate; at most $\log_3(L/2)+1$ candidates | **PASS with a stated repair**: $h=L$ is always a candidate ($D_L=0$), so either restrict to $h<L$ or the count is $\log_3(L/2)+2$ |
| A5 | Lemma 2.5: validated candidates with minimal $\widehat r_h$ select $p$ | **FAIL as stated**. The claim is false: $L=2000,p=2,r=249$ has $h=8$ validating with $\widehat r_8=1<249$ (and $h=8$ is in range); $L=36,p=1$ has $h=3$ validating with $\widehat r_3=3<9$. The case "(iv) $h\nmid p$" is also the wrong hypothesis (it must be "$h$ not a multiple of $p$"). A weaker statement survives (§2.3) |
| B1 | Lemma 3.1: bin majority bound | **PASS with a stated repair**: the exponent $49/295\cdot M>M/8$ is right, but the final "$pL^{-cM/8}\le\delta$" is false for very small $\delta$; a fixed constant ($\le0.01$) is what the proof needs |
| B2 | Lemma 3.2: alignment to an exact template | **PASS** |
| B3 | Lemma 3.3: defect residues and letters by LLR signs | **FAIL as stated**: the sign rule has constant false-positive probability, and a bin with two defect letters of equal multiplicity loses one of them. A thresholded per-letter test repairs it (§3.3) |
| B4 | Proposition 3.4, statistical correctness with probability $\ge1-\delta$ | **PASS with stated repairs**: the group-template count is inconsistent ($G_1=\Theta(\ln L)$ gives $n/G_1$ templates, not $\Theta(t+\ln L)$), and the displayed medoid score bounds are wrong (the conclusion is repairable; §3.4) |
| B5 | Proposition 3.4, worst-case $O(nL)$ time | **FAIL as written**: with $G_1=\Theta(\ln L)$ the medoid step over $n/\ln L$ templates costs more than $O(nL)$ if done pairwise, while the cost line $O(p^2)$ per template assumes exactly that many templates. Repairable with a fixed-reference alignment, but not proved |
| C1 | Proposition 4.1: $P_g=Q_g-B_{g\bmod p}=\sum_{y-y'=g}\alpha_{y'}\alpha_y$ | **PASS** (independently re-expanded and checked exactly) |
| C2 | Corollary 4.2: $r=2$ spike | **PASS with a stated repair**: the support and $\{1,2\}$ claims are right; "the value is 2 exactly when $g_{12}=-g_{12}$ and $a_1=a_2$" is false |
| C3 | Corollary 4.3: quotient step is cyclic correlation; $O(nL\log L)$ by convolution; $O(nL)$ open | **PASS as an upper bound and as labels**, with two wording repairs: the statistic is the correlation of the four inverse-channel score sequences $M(a,Y_x)$, not the raw letter indicators; the convolution-conjecture implication is one-way (as the bldecode3 audit already recorded) and remains a **conjecture** |
| C4 | Support of $P$ is $E-E$ | **PASS with a stated repair**: in general $P$ is *supported in* $E-E$; equality of the support needs a non-cancellation argument (true for $r=2$). §5's turnpike example is exactly a case where pair data do not separate |
| C5 | §5 finite turnpike evidence ($L=7$ mirror pair; $L=24$ pair-and-triple collision) | **PASS** as finite computation (independently reproduced) |
| D1 | The note's honesty about what it does not prove (no $O(nL)$ for all, no milestone completion, no length selector) | **PASS** |

Bottom line: the exact-word period inequalities and the residual identity are
correct after small hypothesis repairs. The folding decoder's core
(bin majority, alignment, majority consensus) is sound, but its defect
extraction, its selection lemma and its $O(nL)$ cost accounting are not
established as written. The note does not solve milestone 2, and it does not
claim to.

## 1. Method

- Read the audited note and verifier at `65c9840` and ran the shipped
  verifier: it passes and prints the output recorded in the note's §7.
- Read the three context notes and their audits at `696dfa3`, plus the scope
  lock. Nothing in the audited note is taken from a source whose audit
  rejected it, as far as I checked.
- Re-derived from the definitions: the period inequalities, the candidate
  count, the folding-distance bound, the Bernstein/Chernoff exponents, the
  group-template and medoid steps, the residual expansion and the $r=2$
  spike.
- Wrote [verify_506_s49_bd5audit.py](verify_506_s49_bd5audit.py), not
  importing the shipped verifier: exact channel constants; exhaustive
  period inequalities (binary $L\le12$, ternary $L\le7$) over all
  $p\mid L$, all minimal-period $W$, all defect sets with $r\le M/4$; the
  corrected folding-distance formula; an exhaustive selection search
  ($L\le14$) plus explicit in-range counterexamples; the residual identity
  on 1 508 640 exact $(g,a,b)$ equations; the $r=2$ spike on 9 308 words;
  the two homometric examples; exact Bernstein exponents; the numeric
  $pe^{-M/8}$ margin; and the correlation/unbiasedness identity.
- The audited verifier was run read-only. Its own finite checks agree with
  mine except where noted in §2–§4 (it silently skips multiples of $p$ in
  the folding check and does not test the selection rule's conclusion).

## 2. Period selection

Throughout this section $S$ is primitive of length $L$, $p\mid L$,
$M=L/p$, $W\in\Sigma^p$ has minimal period $p$, $S_x=W_{x\bmod p}$ off a
defect set $E$ with $|E|=r\le M/4$, and defect letters differ from the
background.

### 2.1 The exact-word inequalities

**Lemma 2.1 (PASS).** If $S_x\ne S_{x+p}$ then $x\in E$ or $x+p\in E$, so
$D_p\le2r$. Correct as printed.

**Lemma 2.2 (PASS with a repair).** The printed statement is for $h\mid L$,
$h\nmid p$. The proof does not use $h\nmid p$; it uses $s=h\bmod p\ne0$:

> *Corrected.* For every shift $g$ with $g\bmod p\ne0$,
> $D_g\ \ge\ M\,d_W(g\bmod p)-2r$.

*Proof re-derived.* If $x\notin E\cup(E-g)$ then $S_x=W_x$ and
$S_{x+g}=W_{x+g}$, so $S_x\ne S_{x+g}$ exactly when $W_{x\bmod p}\ne
W_{x\bmod p+s}$, $s=g\bmod p$. Each residue class mod $p$ has $M$ positions,
of which at most $e_c$ lie in $E\cup(E-g)$, and $\sum_c e_c\le2r$. Hence
$D_g\ge\sum_c(M-e_c)\mathbf 1[W_c\ne W_{c+s}]
\ge M d_W(s)-2r$. ∎

For $h<p$ the hypothesis $s\ne0$ holds automatically (even when $h\mid p$).
The printed $h\nmid p$ is a sufficient but not necessary hypothesis; the
proof of Lemma 2.3 needs the corrected form when $h\mid p$.

**$d_W(s)\ge2$ (PASS).** For $s\not\equiv0$, $d_W(s)=0$ would make
$\gcd(s,p)<p$ a period of $W$. If $d_W(s)=1$, the unique mismatch lies on
one cycle of the shift $c\mapsto c+s$; a cyclic sequence changes value an
even number of times, contradiction. (The verifier confirms this over all
minimal-period $W$ in its exhaustive range.)

**Lemma 2.3 (PASS with a repair).** For every divisor $h<p$ of $L$,
$D_h\ge2M-2r\ge6r\ge3D_p$ when $r\le M/4$; strict if $r<M/4$. The
inequality is checked exhaustively. The only repair is that for $h\mid p$
the citation "by Lemma 2.2" must use the corrected hypothesis $s=h\ne0$, or
the cycle argument directly.

### 2.2 Candidate generation

**Corollary 2.4 (PASS with a repair).** $p$ is a candidate: $D_p\le2r\le
M/2=L/(2p)$ and every $h<p$ has $D_h\ge3D_p$.

The count needs a repair. The note says "all $D_h\ge2$ for primitive $S$",
but $h=L$ is a divisor with $D_L=0$, and $D_L=0\le L/(2L)$ and
$0\le\min/3$, so $h=L$ is *always* a candidate. The argument for $h<L$ is
correct: $D_h=0$ would make $S$ $h$-periodic, contradicting primitivity, and
$D_h=1$ is impossible (an orbit with exactly one mismatch would force all
its letters equal around the cycle), so $D_h\ge2$; each candidate after the
first is at most one third of the running minimum. With $h=L$ included the
chain ends in $0$ and the count is $\log_3(L/2)+2$, not $+1$. Since $p\le
L/2$, restricting candidates to $h<L$ loses nothing; the conclusion
"$O(\log L)$" is unchanged either way.

### 2.3 The selection lemma

The note's Lemma 2.5 claims that folding each candidate, validating (V1)
minimal period, (V2) top bin frequency $\ge3/5$, (V3) per-class defects
$\le(L/h)/4$, and choosing minimal $\widehat r_h$ (ties: smallest $h$) returns
$p$.

**Verdict: FAIL as stated.** Three separate points.

1. **The case "(iv) $h\nmid p$" is the wrong hypothesis.** The exact
   folding defect count is at least $M-r$ when $h$ is *not a multiple of
   $p$*, not when $h\nmid p$. Counterexample: $p=2$, $W=AC$, $L=8$, $h=4$.
   Then $h\nmid p$ and folding mod $4$ gives $ACAC$ with zero defects, while
   $M=4$. Here $h$ is a multiple of $p$, and V1 rejects $ACAC$ because its
   minimal period is $2\ne4$. I prove the corrected statement:

   > **Corrected folding lemma (proof).** Let $W\in\Sigma^p$ have minimal
   > period $p$, $S_x=W_{x\bmod p}$ off $E$, $|E|=r$, and $h\mid L$ with $p\nmid h$.
   > Then the folded majority word $V\in\Sigma^h$ satisfies
   > $\#\{x:S_x\ne V_{x\bmod h}\}\ge M-r$.

   *Proof.* First $r=0$. Let $g=\gcd(p,h)<p$ and, for $v\in\mathbf Z_g$,
   $m_v=\max_a\#\{u\equiv v\ (g):W_u=a\}$. For a fixed $V$ and a fixed class
   $c\in\mathbf Z_h$, the $p/g$ residues $u\equiv c\ (g)$ each occur
   $T=L/\mathrm{lcm}(p,h)$ times among the $x\equiv c\ (h)$, so the distance
   is $T\sum_c(p/g-\#\{u\equiv c\ (g):W_u=V_c\})
   \ge T\sum_c(p/g-m_{c\bmod g})
   =M(p-\sum_vm_v)$. Since $g<p$ and $W$ has minimal period $p$, some class
   mod $g$ is nonconstant, so $\sum_vm_v\le p-1$ and every $V$ has distance
   at least $L/p=M$. Changing $r$ positions reduces the distance to
   any fixed $V$ by at most $r$, so the majority word of $S$ has distance at
   least $M-r$. ∎

   This is verified exactly on 4 252 bounded cases (all binary minimal $W$
   with $p\le8$, $2p\le L\le3p$, all $h\mid L$). When $p\mid h$ the minimum
   is $0$, attained by $V=W^{h/p}$.

2. **The claim "the chosen candidate is $p$" is false.** The class
   representation is not unique, and an $h\ne p$ can validate with a
   strictly smaller defect count. Two explicit instances (verified finite):
   - $L=2000$, $p=2$, $W=AC$, $E=\{1,9,\dots,1993\}$ (249 positions, letter
     $A$), $r=249\le M/4=250$. Then $h=8$ is a candidate ($D_8=2$,
     $D_2=498$), validates, and has $\widehat r_8=1$: the folded word is
     $AAACACAC$ with one defect. Since $h=8\le\sqrt{2000/\ln2000}$, this is
     inside Theorem B's range. The rule selects $h=8$, not $p=2$.
     (Here $\widehat r_8=1$, so the selected representation still determines
     $[S]$; the note's output statement "returns $W$ up to rotation" is
     what fails. With two leftover positions instead, $\widehat r_8=2$ and
     the selected residues do not determine $[S]$.)
   - $L=36$, $p=1$, $W=A$, $C$ at $0,3,\dots,24$ ($r=9$). Then $h=3$ is a
     candidate, validates with $\widehat r_3=3<9$, and the folded word is
     $CAA$, not a rotation of $A$. Here $\widehat r_3\ge2$, so the selected
     representation does not determine $[S]$ either. (This one is below
     $L=2000$; it illustrates the same non-uniqueness.)

   An exhaustive search over $L\le14$ with the candidate filter finds no
   $p\ge2$ counterexample at that size, but the $L=2000$ example shows the
   claim is not a theorem. The audited verifier never tests the selection
   rule's conclusion; it only checks the folding-defect inequality for
   $h$ not a multiple of $p$.

3. **A weaker statement survives.** Folding at any candidate $h$ produces a
   word $V$ and a per-class defect count, and
   $S_x=V_{x\bmod h}$ off the counted defects by construction. If
   $\widehat r_h=1$ the class $[S]$ is determined (the argument of the
   alignability audit, §4.1). For $\widehat r_h\ge2$ the residue data do not
   determine the defect quotients, which is exactly the §4 problem. So the
   selection stage may be used as "find a valid representation with few
   defects", but not as "find the true $p$".

## 3. Folding at the sharp read count

Setting: $p\mid L$, $M=L/p$, $S$ is $p$-periodic off $E$, $|E|=r\le M/4$,
$L\ge2000$, $p\le\sqrt{L/\ln L}$ (so $M\ge\sqrt{L\ln L}$), and
$n=\lceil C_fL(t+\ln L)\rceil$.

### 3.1 Bin majority (Lemma 3.1)

**PASS with a repair.** For one folded read and one bin, the increment of
$Z=\#W_c-\#a$ per position is $1$ at a clean $W_c$, $-1$ at a defect of
letter $a$, $0$ otherwise. Its mean is $14/15$ at a clean position,
$-14/15$ at an $a$-defect, and $0$ at any other position; the variance is
$43/450$ in the nonzero cases. With $r_c\le r\le M/4$,

$$
\mathbf E Z\ \ge\ \frac{14}{15}(M-2r_c)\ \ge\ \frac{7}{15}M,
\qquad \operatorname{Var}Z\le \frac{43}{450}M<\frac M2 .
$$

Bernstein gives failure at most
$\exp(-\frac{(7M/15)^2}{2(M/2+7M/45)})=e^{-\frac{49}{295}M}$, and
$\frac{49}{295}>\frac18$ (exact). Aggregating $G$ reads gives
$e^{-G\frac{49}{295}M}$, hence at most $pL^{-cM/8}$ after a union over bins
(for a suitable absolute $c$; $c=1$ works).

**Repair.** The note concludes this is "at most $\delta$ in the range
$M\ge\sqrt{L\ln L}$". That is false for very small $\delta$: at
$L=2000$, $p=16$, $M=125$ the bound is $16e^{-125/8}=2.62\cdot10^{-6}$
(numeric, matching the note's $3\cdot10^{-6}$), and
$\delta=10^{-100}\le1/8$ is allowed but the bound exceeds it. What the proof
actually uses is a fixed constant ($\le0.01$), which is fine. Also, "bin $c$
holds $M-r_c$ copies of $W_c$" is understood after a rotation of the read;
the argument is rotation-uniform, so this is only a wording issue.

### 3.2 Alignment (Lemma 3.2)

**PASS.** Let $T=W$ exactly (some rotation). For a read and shift $s\ne0$,
at a position in a disagreeing bin, the correct template entry contributes
$+14/15$ in mean over a clean position and the wrong one $-14/15$; a defect
contributes at worst $-14/15$. With at most $r$ defects,

$$
\mathbf E[\mathrm{score}(0)-\mathrm{score}(s)]
\ \ge\ \frac{14}{15}\bigl(Md_W(s)-2r\bigr)
\ \ge\ \frac{14}{15}Md_W(s)-2r .
$$

The second inequality is the printed one (it is weaker, hence valid). The
variance is at most $Md_W(s)$ because there are $Md_W(s)$ contributing
positions and each term lies in $[-1,1]$. Bernstein at mean gap
$\ge\frac{14}{15}Md_W(s)-2r$ and variance $Md_W(s)$ gives exponent
$\Theta(Md_W(s))$; for $d_W(s)\ge2$ and $r\le M/4$ the exact worst case
$d=2$ is $\frac{1681}{4420}M>0$. So the union over the $p-1$ shifts is
$pe^{-\Theta(M)}$, correct.

### 3.3 Defect residues and letters (Lemma 3.3)

**FAIL as stated.** The per-observation LLR difference
$\log K(a,Y)-\log K(a',Y)$ takes values $\pm\log57,0$; under a defect of
letter $a$ its mean is $\frac{14}{15}\log57\approx3.77$, under a defect of
letter $a'$ it is $-3.77$, and under a clean letter or any other defect
letter it is $0$. The mean calculation is right. What is missing:

- **False positives.** For a bin with no defects the sum has a symmetric
  distribution with mean $0$; the rule "positive entries are defect
  residues" therefore fires with probability $(1-\Pr[\Lambda=0])/2\approx
  1/2$ per tested pair, not $\le\delta/3$. A threshold at half the
  one-defect signal is needed; then the deviation is $\Theta(n)$, the
  variance is $O(Mn\log^2 57)$, and the exponent is $\Theta(n/M)$, as the
  note's last line computes. No threshold is stated.
- **Several defect letters in one bin.** If a bin has one defect of letter
  $a$ and one of $a'$, the mean difference is $0$, so one of them is missed
  with constant probability. A per-letter excess test, not a pairwise sign
  test, is needed.
- The Bernstein variance/range bounds are otherwise correct: variance at
  most $(\log57)^2$ per observation, range $2\log57$, exponent at least
  $\frac14 n/M$ (using $\log57>4$ for the mean and $\log57\le81/20$ for the
  variance, the exact rational lower bound is $25088/95337\,n/M\approx
  0.2632\,n/M$). At the sharp count $n/M=C_fp(t+\ln L)$, so a union over
  $O(p)$ tests is absorbed by $C_f$.

A repaired statement: for each bin $c$ and letter $a$, compare the empirical
frequency of $a$ among aligned reads with its channel baseline under $W_c$;
with threshold half the one-defect excess, all letters with $r_{c,a}\ge1$
are found and no letter with $r_{c,a}=0$ is declared, except with probability
$p e^{-\Theta(n/M)}$, which is at most $\delta/3$ for $C_f$ large.

### 3.4 Proposition 3.4: correctness

**PASS with stated repairs.** The individual statistical ingredients
(bin majority, alignment, majority consensus) are sound, but the written
assembly has gaps.

- **Group-template count.** The algorithm sets $G_1=\Theta(\ln L)$, so the
  number of group templates is $G_2=n/G_1=\Theta(L(t+\ln L)/\ln L)$, not
  $\Theta(t+\ln L)$ as step 2 and the medoid proof say. The cost line
  "$O(p^2)$ per group template, at most $O(nL/\ln L)$" uses the first count;
  the medoid score argument uses the second. They cannot both be right.
- **Medoid comparison.** The displayed "exact template scores at least
  $pG_2-G_2/10$, a wrong template at most $pG_2-9G_2/10$" is not correct:
  an exact template does not match inexact templates in all $p$ bins. The
  conclusion can be repaired: for a bad template $B$, the match
  $m(E,B)$ with an exact template $E$ is independent of $E$ (exact templates
  are rotations of $W$ and the best-shift match is rotation invariant), and
  it is at most $p-1$ because $B$ is not a rotation of $W$. With exact
  fraction $q>1/2$,
  $\mathrm{score}(E)=qG_2p+(1-q)G_2m$, while
  $\mathrm{score}(B)\le qG_2m+(1-q)G_2p$; the difference is
  $(2q-1)G_2(p-m)>0$. So the medoid is exact whenever more than half the
  templates are, and the note's $90\%$ Chernoff step is enough. The printed
  score bounds are still wrong and should be replaced by this argument.
- **Per-template failure.** Each group template is exact with probability
  $\ge0.99$. The Chernoff step over $G_2$ templates gives
  $e^{-\Theta(G_2)}$, which is at most $\delta/3$ for $G_2=c(t+\ln L)$ with
  $c$ large; that part is fine in form. It presupposes the medoid
  comparison above and the count $G_2=\Theta(t+\ln L)$, which conflicts with
  $G_1=\Theta(\ln L)$.
- **Final consensus.** This step is fine: per read and bin the true letter
  leads any fixed wrong letter in mean by at least
  $(M-r_c)\frac{14}{15}-r_c\ge0.45M$ (using $r_c\le M/4$), so over $n$ reads
  the gap is $0.45nM$ with variance $O(nM)$, Bernstein exponent $\Theta(nM)$,
  and a union over $p$ bins is absorbed. The defect LLR step is the one
  with the gaps (§3.3).
- **Time.** With $G_1=\ln L$, finding the medoid by pairwise best-shift
  scores costs $G_2^2\cdot p$ (or $G_2^2 p\log p$); its ratio to the budget
  $nL$ is $C_f(t+\ln L)p/\ln^2L$, which is not bounded by a constant
  uniformly (it grows with $t$ and with $p$).
  With $G_1=\Theta(L)$ (so $G_2=\Theta(t+\ln L)$) the medoid cost is
  $O((t+\ln L)^2p)$, which is $O(nL)$ only when
  $t+\ln L\lesssim L^2/p$ (about $L^{3/2}\sqrt{\ln L}$ at the largest $p$),
  while $t$ is unbounded as $\delta\to0$.

  A repair direction: align every group template to one fixed reference
  (not a medoid) by convolution, $O(G_2\,p\log p)\le O(nL)$, then take the
  binwise majority. If the reference is exact this is correct; making the
  reference exact with probability $1-\delta/3$ needs a group size
  depending on $t$ or a repetition/consensus over several references. The
  note does not give this analysis. I did not prove the repaired theorem
  here.
- **The $3/5$ margin is not enough.** Lemma 2.5 validates candidates by
  folding under the guarantee of §3 "with $3/4$ replaced by $3/5$". But a top
  bin frequency of $3/5$ means $r_c=0.4M$, so Lemma 3.1's mean gap is
  $\frac{14}{15}\cdot0.2M=0.1867M$ and the Bernstein exponent is
  $0.031M$, not $M/8$. At $L=2000$ this gives $pe^{-0.031M}\approx0.33$
  ($p\le16$, $M\ge125$), far from $0.01$; the validation is not justified
  there. The true $p$ has $r_c\le M/4$, i.e. top frequency $\ge3/4$, where
  $M/8$ is available. Candidates with a weaker margin cannot be validated
  reliably at the sharp count.

  **Verdict for the $O(nL)$ claim: FAIL as written, repairable in
  principle.**

## 4. The quotient residual

### 4.1 Residual identity (Proposition 4.1)

**PASS.** Write $\iota_x=w_x+\alpha_x$ with $w_a(x)=\mathbf 1[W_{x\bmod p}=a]$
and $\alpha_y$ supported on $E$. Expanding
$Q_g(a,b)=\sum_x\iota_x(a)\iota_{x+g}(b)$ gives the three terms
$w\otimes w$, $w\otimes\alpha$, $\alpha\otimes w$, each depending only on
$g\bmod p$ (substitute $y=x+g$; $w_a(y-g)$ depends on $(y-g)\bmod p$), plus
$\sum_{x\in E,\,x+g\in E}\alpha_x(a)\alpha_{x+g}(b)$. With $y'=x$,
$y=x+g$ this is $\sum_{y,y'\in E,\,y-y'=g}\alpha_{y'}(a)\alpha_y(b)$. The
identity is exact; I checked it on 1 508 640 $(g,a,b)$ equations over
12 284 words (binary exhaustive $L=4,6,8$ and random DNA), independently of
the shipped verifier. $P_g=0$ unless $g\in E-E$, and
$R_g=Q_g-Q_{g+p}=P_g-P_{g+p}$ is supported on $(E-E)\cup((E-E)-p)$.

**Repair (support).** The support is contained in $E-E$, not equal to it in
general: the $\alpha$ terms can cancel. Corollary 4.3's phrase "the support
of $P$ is $E-E$" should read "$E-E$ contains the support"; equality holds for
$r=2$ (below) but needs a separate argument for general $r$.

### 4.2 The $r=2$ spike (Corollary 4.2)

**PASS with a repair.** For $E=\{e_1,e_2\}$, $g_{12}=e_2-e_1$ and
$a_i=S_{e_i}$, the only ordered pairs at lag $g$ are $(e_1,e_2)$ for
$g=g_{12}$ and $(e_2,e_1)$ for $g=-g_{12}$ (plus the diagonal at $g=0$).
Since a defect letter differs from its background,
$P_{g_{12}}(a_1,a_2)\in\{1,2\}$, $P_{-g_{12}}(a_2,a_1)\in\{1,2\}$ and
$P_g=0$ for $g\notin\{0,\pm g_{12}\}$; verified on 9 308 words.

The printed parenthetical is wrong: it says the value is $2$ exactly when
$g_{12}=-g_{12}$ and $a_1=a_2$. Counterexample from the verifier: $L=12$,
$p=4$, $W=CCCA$, defects $\{5:A,11:C\}$, $g_{12}=6$, $(a_1,a_2)=(A,C)$ gives
value $2$ with $a_1\ne a_2$. The correct statement is that the value is $2$
iff $g_{12}=-g_{12}$ and the two ordered pairs contribute the same
nonnegative product; $a_1=a_2$ is one such case, not the only one. Also the
support only gives $\pm g_{12}$: the "ordered" lag is not read off from the
support alone (the matrix entries carry the letters).

### 4.3 The quotient step and its cost (Corollary 4.3)

**PASS as an upper bound and as labels, with repairs.**

- For one circular read $Y$, the sharp pair statistic is
  $\sum_xM(a,Y_x)M(b,Y_{x+g})$; its expectation is $Q_g(a,b)$ (I checked
  this exactly at $L=4$ by enumerating all rotations and reads). The four
  sequences $U_a(x)=M(a,Y_x)$ are functions of the read's letters, so all
  $L$ lags for all $16$ pairs are a constant number of length-$L$ cyclic
  correlations. A cyclic correlation is a linear convolution folded modulo
  $L$ (checked exactly for $L=6,8,10$), so exact integer convolution gives
  $O(L\log L)$ word operations per read and $O(nL\log L)$ total. The note's
  "letter indicators" should be "inverse-channel score sequences" for the
  noisy model; the complexity is unchanged.
- $O(nL)$ is open; no method is given. That label is correct.
- The convolution-conjecture obstruction is a **conjecture**, correctly
  labelled. As the bldecode3 audit recorded, the implication is one-way:
  an $O(L)$ general convolution would give an $O(L)$ all-lag correlation,
  but no reduction in the other direction is proved, so the standard
  conjecture does not formally rule out a special-purpose $O(L)$
  correlation of four sequences.
- The two-defect family $S_d=A^{L-2}C^2$ is indeed an $r=2$ instance for
  $L\ge8$ (with $p=1$), but "any $O(nL)$ solution would settle the open
  two-defect case" is a reduction, not a lower bound; the note says no lower
  bound is claimed, which is correct.

### 4.4 Turnpike evidence (§5)

**PASS as finite computation.** I independently reproduced both examples:
$L=7$, $E_1=\{3,5,6\}$ and $E_2=\{3,4,6\}$ on the $A/C$ background have equal
pair counts, differ as rotation classes, and the triple at $((0,1,3),AAA)$
separates them; $L=24$, $E_1=\{0,2,4,8,10,18\}$, $E_2=\{0,2,4,10,18,20\}$
have equal pair and triple counts, differ as classes, and the quadruple at
$(0,2,4,8)$ with pattern $CCCC$ separates ($1$ vs $0$). This is evidence at
two lengths, not an all-$L$ statement, as the note says.

## 5. Exact class covered and what remains

### 5.1 What the $B=L$ decoder notes cover

| Source | Class | Reads / time | Output |
|---|---|---|---|
| bldecode3 (linear-time decoder, audited) | $k$-mer-rigid truths ($k=\min(9,L)$); all primitive truths for $L\le9$ | $n=\lceil14000L(t+\ln L)\rceil$, $O(nL)$ | $[S]$ |
| bldecode4 (alignability split, audited with repairs) | (H) $\max_{d\ne0}W_d\le L/10$, $L\ge100$ | $n=\lceil500(t+\ln L)\rceil$ (far below sharp); $O(nL)$ under the sum hypothesis, else a work guard | $[S]$ |
| bldecode4 dispatch (corrected by its audit) | (H) $\cup$ out-degree-$1$ class | sharp count; $O(nL)$ under the sum hypothesis | $[S]$ |
| this note (bldecode5) | near-periodic: $p\mid L$, $W$ minimal period $p$, $r\le L/(4p)$, $L\ge2000$, and for the folding stage $p\le\sqrt{L/\ln L}$ | sharp count $C_fL(t+\ln L)$; folding $O(nL)$ *given $p$* | intended: $W$ up to rotation and defect residues/letters; $[S]$ if $r\le1$. The selection lemma can return another valid period's word (§2.3) |

The period-selection stage of bldecode5 needs exact $D_h$ for all divisors,
i.e. exact $Q_g$ at all lags, whose known cost is the $O(nL\log L)$ pair
front end. So the note's own total is $O(nL\log L)$ unless the convolution
step is resolved; it says so explicitly.

### 5.2 What remains uncovered at $B=L$ for an $O(nL)$ decoder at the sharp count

1. **The quotient step** for $r\ge2$: defect residues mod $p$ do not give the
   defect positions mod $L$. This is the all-lag-correlation barrier; $O(nL)$
   is open, and the note's reduction to it (with the two-defect family) is
   the right shape but not a lower bound.
2. **Periods $p>\sqrt{L/\ln L}$** (equivalently $M<\sqrt{L\ln L}$): the
   folding theorem's majority and alignment margins are not proved there.
   The bldecode4 folding was a sketch for $d\le\sqrt L$; neither covers this.
3. **Near-periodic truths with $p\nmid L$**: the note's class (and
   bldecode4's Proposition C) assume $p\mid L$; folding residues mod $p$ on
   $\mathbf Z_L$ are not well defined as equal-size classes otherwise.
4. **Near-periodic truths with $r>M/4$**: outside the folding theorem's
   hypothesis (the sharp note's unrestricted $4^L$ decoder still works, but
   it is not $O(nL)$ in any useful sense).
5. **$L<2000$** (for the folding stage): the displayed margins do not cover
   it; $L\le9$ is closed by bldecode3 and each fixed $L$ has the
   astronomical-constant unrestricted decoder.
6. **Truths that are neither $k$-mer rigid, nor (H), nor near-periodic in
   the covered range**: for example $A^{L-1}C$ is $9$-mer rigid but has
   out-degree $L-8\ne1$, so the dispatch as written sends it to the
   alignment branch where (H) fails (the alignability audit records exactly
   this); words with $W_{\max}>L/10$ and a non-rigid de Bruijn graph that
   are not near-periodic remain without a proved $O(nL)$ decoder.
7. **The (H) branch without the sum hypothesis**: the work guard caps the
   time but may abort, and the abort probability is not bounded under (H)
   alone.
8. **The period-selection front end**: $O(nL\log L)$ known, $O(nL)$ open
   (conjecture only).

None of these is a proved impossibility; they are the uncovered set. No
milestone-completion or general lower-bound claim is made here or in the
audited note.

## 6. Finite verifier

`python3 docs/research/verify_506_s49_bd5audit.py` (standard library only).
It checks, independently of the shipped verifier: exact channel constants;
the period inequalities (i)–(iii) and the corrected folding inequality
exhaustively over binary $L\le12$ and ternary $L\le7$; the counterexample to
the "$h\nmid p$" hypothesis; the non-uniqueness of the period
representation; the exact folding-distance formula; the selection rule
(exhaustive $L\le14$ plus explicit counterexamples at $L=2000$, in range,
and $L=36$, below range); the candidate count with $h=L$; the residual
identity on 1 508 640 equations; the $r=2$ spike and its "value 2" repair;
both homometric examples; exact Bernstein exponents and the numeric
$pe^{-M/8}$ margin; and the cyclic-correlation/unbiasedness identity.
Recorded output 2026-12-11:

```
[ok] channel constants exact: mu=271/300, p0=29/300, p_ne=29/900, beta=29/813, lambda^2=196/225
[ok] period inequalities (i)-(iii) and folding (iv): 1204 exact words checked (binary L<=12, ternary L<=7), 320 folding instances
[ok] counterexample to the note's (iv) hypothesis 'h does not divide p': p=2,W=AC,L=8,h=4 gives folding defects 0 < M=4, but h is a multiple of p, so V1 rejects the folded word ACAC
[ok] p=1 representation non-uniqueness: L=12, C at 0,3,6 has p=1,r=3 and p=3,r=1; the h=3 representation still reconstructs [S] (h=3 is outside the range at L=12; the L=36 case below is in range)
[ok] exact folding-distance formula: 4252 cases; it is >= M exactly when h is not a multiple of p
[ok] selection search L<=14 with the candidate filter: p>=2 counterexamples 0, p=1 counterexamples 0
[ok] selection counterexample in range: L=2000, p=2, r=249; h=8 is a candidate (D_8=2) and validates with r_hat=1 < 249, so the rule selects h=8, not p=2 (the h=8 representation still determines [S] because r_hat=1)
[ok] variant with r_hat=2: L=2000, p=2, r=248; h=8 validates with r_hat=2, so the selected residues do not determine [S]
[ok] p=1 variant (below L=2000): L=36, h=3 is a candidate and validates with r_hat=3 < r=9; the chosen word CAA is not a rotation of W=A
[ok] candidate count: h=L is always a candidate; with it the correct bound is log_3(L/2)+2 (observed max 1), not +1
[ok] residual identity Q_g = B_(g mod p) + sum_(y-y'=g) alpha_y' alpha_y: 1508640 exact (g,a,b) equations over 12284 words
[ok] r=2 spike: 9308 words; entry in {1,2} at +-lag and zero off {0,+-lag}
[ok] repair: value 2 also occurs outside the note's clause, e.g. L=12, p=4, W=CCCA, defects={5: 'A', 11: 'C'}, g12=6, (a1,a2)=(A,C)
[ok] L=7 homometric mirror pair: pair counts equal, rotation classes differ, triple separates at ((0, 1, 3), 'AAA')
[ok] L=24 mirror pair (r=6): pair and triple counts equal, classes differ, quadruple at (0, 2, 4, 8) separates (1 vs 0)
[ok] Bernstein exponents exact: bin 49/295 > 1/8; alignment 1681/4420 > 0; defect LLR >= 0.2632 n/M (using log57>4 and log57<=81/20)
[ok] numeric: max over grid L>=2000 of p e^(-M/8) = 2.62e-06 at (2000, 16, 125.0) <= 3e-6
[ok] repair: Lemma 3.1's '<= delta' is only true for delta >= 2.6e-06; e.g. delta=1e-100 is allowed but the bound exceeds it (a fixed 0.01 suffices for the proof)
[ok] quotient step: all-lag pair counts are exact cyclic correlations (convolution identity) and the x-summed inverse-channel statistic is unbiased for Q_g (L=4 exact)
OK: all bd5 audit checks passed
```

The computations are evidence for the finite instances only; the
all-parameter statements are the arguments above.

## 7. Limitations of this audit

- I did not re-prove the imported sharp-note (C) event or the bldecode3/bldecode4
  theorems; I checked the uses and the constants.
- I did not prove the repaired folding theorem for all parameters; I proved
  the corrected folding-distance lemma and flagged the remaining gaps
  (defect extraction, medoid time, selection uniqueness).
- The finite checks are evidence, not proof. The counterexamples are exact
  instances; they refute the printed statements, not the underlying goals.
- No statement is made about $B>L$, a length selector, the double-strand read
  model, Lean, or milestone completion.

## 8. Ledger

- **Question.** Is the near-periodic $B=L$ note correct in (1) the
  period-candidate inequalities and the selection of the true minimal period;
  (2) the folding decoder at the sharp read count for
  $p\le\sqrt{L/\ln L}$, $L\ge2000$, $r\le M/4$, including every
  Bernstein/Chernoff constant and the $O(nL)$ work; (3) the residual
  identity, the $r=2$ spike, and the $O(nL\log L)$/open/$O(nL)$ labels for
  the quotient step; (4) the exact class covered and what remains?
- **Result.** (1) The inequalities pass with hypothesis repairs; the
  selection lemma fails as stated (explicit in-range counterexamples), though
  a weaker "valid representation with few defects" statement survives.
  (2) The statistical core passes with repairs; defect extraction and the
  $O(nL)$ time accounting fail as written and are repairable in principle.
  (3) The identity and spike pass with a repair to the "value 2" clause; the
  cost is correctly $O(nL\log L)$ as an upper bound, $O(nL)$ is open, and the
  obstruction is a labelled conjecture. (4) The covered class is
  near-periodic $p\mid L$, $p\le\sqrt{L/\ln L}$, $r\le M/4$, $L\ge2000$,
  with the quotient step missing for $r\ge2$; the uncovered set is listed in
  §5.2.
- **Epistemic class.** Analytical audit of a research note (re-derivation),
  with exact bounded computations and explicit finite counterexamples as
  supplementary evidence; no Lean, no formalization.
- **Assumptions.** Exactly $\varepsilon=1/20$ symmetric substitution;
  primitive circular truth; $h=B=L$; $n$ iid uniform-start oriented
  single-strand reads; word-RAM with $\Omega(\log n)$-bit words; standard
  Bernstein/Chernoff named; $r\le M/4$ and $p\le\sqrt{L/\ln L}$ where the
  folding theorem is discussed.
- **Evidence.** Re-derived proofs in §§2–4; the independent verifier's exact
  checks and counterexamples in §6; the shipped verifier run read-only
  (passes).
- **Failed approaches.** In the audited note: the "$h\nmid p$" case split,
  the medoid score comparison, the sign-only defect test, and the
  $O(nL)$ cost line. In this audit: my first reading of Lemma 3.2 thought
  the $-2r$ constant was wrong (it is weaker than the derived
  $-\frac{28}{15}r$, hence valid); my first convolution check forgot the
  cyclic wraparound and the $1/L$ in the read mixture (both corrected).
- **Recommended next packet.** (i) Prove a thresholded per-letter defect test
  and a correct medoid/reference step, closing the folding theorem at
  $O(nL)$ for $p\le\sqrt{L/\ln L}$; (ii) the quotient step in $O(nL)$ for
  $r=2$ (the two-defect family) under an explicit word-RAM model, or a
  lower bound for all-lag correlation; (iii) periods $p>\sqrt{L/\ln L}$ by
  defect-anchored alignment; (iv) $p\nmid L$ and $r>M/4$ extensions.
- **Branch and commit.** `research/506-s49-bd5audit-20261211`; this note and
  `verify_506_s49_bd5audit.py` at the commit shown by `git log -1` on the
  branch.
