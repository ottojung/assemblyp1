# Independent audit of the near-periodic noisy-count transfer note (#506 milestone 2, B=L slice)

Status: **independent audit, PASS with two display repairs and one
constant-display clarification; no FAIL of a claimed result.** Audited:
`docs/research/near-periodic-noisy-506.md` and
`docs/research/verify_506_near_periodic_noisy.py` on
`origin/research/506-s49-npnoisy-20261212` at `a22f67af` (commits
`1f789067` verifier, `a22f67af` note, on `208f4e8`). Audit branch
`research/506-s49-npnaudit-20261212`, based on `origin/optimal-noisy` at
`8babb60a`; the audited branch's merge base with it is `208f4e8`.
The auditor did not write the audited note and did not edit it. Exactly
$\varepsilon=1/20$; no Lean, no manuscript change.

Companion exact verifier:
[`verify_506_near_periodic_noisy_audit.py`](verify_506_near_periodic_noisy_audit.py)
(standard library only; integers and `Fraction`; it imports nothing from
the audited verifier).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2; exactly $\varepsilon=1/20$ symmetric substitution;
primitive circular singleton own-length $L$-spectrum fibre truths of
unknown length $h\ge L\ge2$; branching allowed; $n$ iid uniform-start
oriented reads of common length $L$; the estimator gets neither $h$ nor
$B$; target $N_A\le C N^*(B,L,\delta)$ uniformly in $B\ge L$,
$0<\delta\le1/8$; worst-case word-RAM $O(nL)$ for $n\ge1$ including
preprocessing and output).

Objects read at their audited statements: the audited note and verifier
above; [near-periodic-band-506.md](near-periodic-band-506.md) with
[near-periodic-band-audit-506.md](near-periodic-band-audit-506.md);
[near-periodic-band2-506.md](near-periodic-band2-506.md) with
[near-periodic-band2-audit-506.md](near-periodic-band2-audit-506.md);
[composition3-promise-506.md](composition3-promise-506.md) (Definitions
P/V, $X10'$); [shared-verify-composition-506.md](shared-verify-composition-506.md)
(shared `VERIFY_u`, tag 6); [near-periodic-final-506.md](near-periodic-final-506.md)
(`out_q` §4.1, Lemma 3.5, $H_{\rm div}$);
[near-periodic-marginal-fix-506.md](near-periodic-marginal-fix-506.md)
(§8 tilt cell). Since `208f4e8` the only imported source that changed is
the band/band2 pair (they are additions); the other imported documents
are byte-identical on this base, checked with `git diff 208f4e8
origin/optimal-noisy -- <paths>`.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Theorem T: robust BN step, $\bar D$ bound from the output event, single-pair $D=2$ cycle-cuts, P1 discipline | **PASS with repair** (Corollary (a)'s "no wrong-output cell exists" is a wording overclaim; repair in §1.5) |
| 2 | Refutation cell $L=2000$, $h^*=2$: exact recomputation; defeats only reproduction | **PASS with repair** (the Berry–Esseen line drops the $\Phi(x)-1/2$ term and "strengthens with $N$" is reversed; the $\ge2/5$ at $N=\lceil64Ls\rceil$, $s=10$, stands; §2) |
| 3 | Lemma REPRO: margins and exponent budget at consensus $\lceil64Ls\rceil$ | **PASS** |
| 4 | Restricted (P-sound), (P-complete) does not follow, composition change, $c_q$ | **PASS with repair** ($c_q=3.84\times10^{10}$ is exact at $\delta=2^{-u}$; the general-$\delta$ display needs the one-line clarification; §4) |
| 5 | SC2/SC3 repairs against the band2 audit gaps | **PASS** |
| 6 | Shipped verifier; independent verifier; merge safety | **PASS** |

## 1. Theorem T (item 1)

### 1.1 Premise P1 and where it is used

P1 is stated in the audited note §1: given the selected class
$u_i=\kappa$, the $M$ bin indicators of a read are independent Bernoulli
with channel probabilities, equivalently
$\mathbf E[g_{c,a}\mid\kappa]=M/60+(14/15)n_{c,a}(\kappa)$ and
$\mathrm{Var}(g_{c,a}\mid\kappa)\le\mathbf E[g_{c,a}\mid\kappa]$. I
checked the two identities in the $B=L$ fold model: each bin has $M$
positions whose true letters have fold row $n_{c,\cdot}(\kappa)$, the
noise is independent per letter with $K(a,a)=19/20$, $K(a,b)=1/60$, and
$\sum_\ell n_{c,\ell}K(\ell,a)=n_{c,a}(19/20)+(M-n_{c,a})/60
=M/60+(14/15)n_{c,a}$; also $K(1-K)\le K$. The variance inequality is
exact under P1.

P1 is an assumption, not a theorem for the literal selector: it is
labelled imported/load-bearing, Theorem T is explicitly "proved under
P1", and §5 and §8 repeat the restriction. The §8 tilt cell of the
marginal-fix note (per-read fixed-class tilt $\ge439/1350$, which is
$\ge439/1350\cdot15/14>1/12$ in $z$ units) is correctly cited as a
realisable cell where P1 fails for literal argmax selection. The §4
refutation also uses P1's variance, with an arbitrary selection
distribution $p$; the note says it is not claimed realisable by a
literal tie-breaking rule.

### 1.2 Concentration

Lemma VAR: $\mathrm{Var}(g)\le\mathbf E[g]+(14/15)^2\mathrm{Var}_\kappa(n)
\le M/60+(14/15)B+(196/225)B(M-B)$ and hence
$\sigma^2(B)\le15M/784+15B/14+B(M-B)$. The two ingredients
($\mathrm{Var}(g\mid\kappa)\le\mathbf E[g\mid\kappa]$ and
$\mathrm{Var}_\kappa(n)\le B(M-B)$ from $0\le n\le M$) are correct; my
verifier checks the exact inequality on 272216 cells (h=2, M$\le$5, all
profiles, $p=k/6$).

Lemma CONC: with $N=\lceil64Ls\rceil$ the exponents recompute exactly to
the note's fractions. In the $B\le4/3$ regime the Bernstein denominator
divided by $M$ is at most
$2(15/784+15\cdot(4/3)/(14\cdot118)+4/3)+5/42$, and
$(64/36)/\text{den}=370048/592857\ge62/100$; in the $B\ge4/3$ regime
$c_0=30/784$, $c_1=2(1+15/1652)+5/56$, the polynomial
$100B^2-62(c_0+c_1B)$ is increasing for $B\ge4/3$ (root
$62c_1/200<4/3$) and nonnegative at $4/3$ with margin $123833/104076$.
The $\Lambda$ comparison is
$(62/100)\cdot2s-(28/10+\tfrac12\ln L+(7/10)u)
=(54/100)u+(74/100)\ln L-28/10\ge4$. The $h^*=1$ case
($\sigma^2\le225M/784$) gives coefficient $6272/2445\ge5/2$ and
$(5/2)s\ge28/10+(7/10)u$. E1 is Hoeffding with exponent
$49N/7200\ge871s$ because $N\ge64\cdot2000s=128000s$; and
$871s\ge7/2+\tfrac12\ln L+(7/10)u$. The union constants
($8h^*e^{-(62/100)sh^*}\le\delta/2$, $8h^*e^{-871s}\le\delta/4$) are
right.

The consensus constant: at $h^*=2$ the $u$-slope of the exponent is
$(C_N/36)\cdot2/\text{den}$, which is about $0.31$ for $C_N=16$ and
$0.62$ for $C_N=64$; since $\ln2\approx0.693$, $16$ indeed fails for large
$u$ and $64$ is enough (verifier [B]). The claim that the change is needed
is correct.

### 1.3 Steps 1-2: identification and the $\bar D$ bound

Step 1: the top gate gives
$z_{c,\hat W_c}\ge(3M/4-M/60)\cdot15/14=11M/14$. On E1,
$\bar n_{c,\hat W_c}\ge11M/14-M/16=81M/112$, the other entries of the bin
are $\le31M/112$, and their $z\le31M/112+M/16=38M/112<88M/112$. Hence
$\hat W_c$ is the unique argmax of $\bar n$ in every bin, i.e.
$\hat W=\bar V$, and the period gate gives $\bar V$ primitive of minimal
period $h^*$. Correct.

Step 2: on the output event, $\hat R=1$ means that exactly one off-entry
$E^*$ has $z\in(1/2,3/2)$ ($\mathrm{round}(1/2)=0$,
$\mathrm{round}(3/2)=2$ by half-to-even) and every other off-entry has
$z\le1/2$. On E2, a non-$E^*$ off-entry has
$B\le1/2+\max(1/6,B/8)$, which gives $B\le2/3$ (if $B\ge4/3$ then
$B\le4/7$, contradiction); $E^*$ has $B\le3/2+\max(1/6,B/8)\le12/7$ by
the same split. Hence
$\bar D\le12/7+(3h^*-1)(2/3)=2h^*+22/21$ and $D\le\bar D$ by Lemma MC.
Correct. This uses only $R=1$ at the empirical level and E2, so the claim
that Theorem BN's centre hypothesis $\bar R=1$ is not needed here is
right.

### 1.4 Steps 3-4: the case analysis

Step 3 (Case B): some bin has an off-$\hat W$ entry with
$\bar n\ge p_0(M-r)\ge(M-D)/h^*\ge5-22/(21h^*)\ge83/21$. On E2,
$z\ge(7/8)B\ge581/168>3/2$, so the entry rounds to at least $2$ (in fact
at least $3$), contradicting $\hat R=1$. Correct. (The display only
states $>3/2$ before concluding $\ge3$; $581/168>5/2$ is what gives
$3$, and $\ge2$ would already contradict $\hat R=1$.)

Step 4 (Case A): $\bar V=\mathrm{shift}_{\kappa_0}(W)$ with $W$
primitive. PEN gives $\bar D\ge D+(1-p_0)(M-2D)$ when $M\ge2D$.
- $D\ge M/2$: $\bar D\ge D\ge M/2>2h^*+22/21$. Correct.
- (i) $p_0\le1/2$: $\bar D\ge M/2$. Correct.
- (ii) single defect pair, $D\ge3$: the pair entry is at least
  $p_0D\ge3p_0>3/2$; if not $E^*$ it is $\le2/3$, so it is $E^*$ and
  $p_0\le4/7$; then
  $\bar D\ge(3/7)M+D/7\ge(3/7)M+3/7>2h^*+22/21$ because
  $(3/7)M+3/7-2h^*-22/21\ge h^*-13/21>0$. Correct.
- (iii) at least two defect pairs: distinct off-entries at least $p_0$;
  one is not $E^*$, so $p_0\le2/3$; then
  $\bar D\ge(1/3)M+D/3\ge(1/3)M+2/3>2h^*+22/21$ (difference
  $h^*/3-8/21>0$ for $h^*\ge2$; $h^*=1$ has $M\ge118$). Correct.
- (iv) single pair, $D=2$, $p_0>1/2$: the pair entry is $\ge2p_0>1$, so
  it is $E^*$ and $p_0\le6/7$, $1-p_0\ge1/7$. For $\kappa\ne\kappa_0$,
  $s=\kappa_0-\kappa\ne0$; since $W$ is primitive it is not
  $s$-invariant, and on a nonconstant cycle of the shift by $s$ the
  letters change at least twice (telescoping), so there are at least two
  witnesses $j$ with $W_j\ne W_{j-s}$. At most one has
  $(j+\kappa,W_j)=E^*$ because the bin determines $j$; another is
  off-$\hat W$, is not $E^*$, and has
  $\bar n\ge p_\kappa n_{j,W_j}(0)=p_\kappa(M-r_j)\ge p_\kappa(M-2)$.
  Since it is $\le2/3$, $p_\kappa\le(2/3)/(M-2)$, so
  $1-p_0\le(h^*-1)(2/3)/(M-2)$; with $1-p_0\ge1/7$ this needs
  $M-2\le(14/3)(h^*-1)$, contradicting
  $3(M-2)>14(h^*-1)$ from $M\ge7h^*$. This is the claimed spill: PEN
  alone is short by a constant, and the cycle-cuts argument supplies the
  missing $1/7$. Correct, including the witness count.
- (v) $D=1$: $1+(1-p_0)(M-2)\le2h^*+22/21$, so
  $1-p_0\le(2h^*+1/21)/(M-2)<1/3$ because $M-2>6h^*+1/7$ (for $h^*\ge3$
  from $M\ge7h^*$; for $h^*=1,2$ from $M\ge118$). Hence $p_0>2/3$, and
  the true entry $T^*$, with $\bar n\ge p_0>2/3$, must be $E^*$. Lemma
  3.5 then gives $[S]$. Correct.

All six robust-BN inequalities were checked analytically for every
$h^*$ (not only on the $h\le5000$ grid of the shipped verifier): with
$M\ge7h$ each reduces to $3h/2-22/21>0$, $h-13/21>0$, $h/3-8/21>0$
($h\ge2$), $7h+8>0$, $h-15/7>0$ ($h\ge3$), $3h/2-22/21>0$, the remaining
$h=1,2$ cases using $M\ge118$. The grid check is evidence; the
inequalities are proved.

### 1.5 Repair: Corollary (a)

The theorem itself is a probability statement: on $\mathrm{E1}\cap
\mathrm{E2}$ (probability $\ge1-3\delta/4$) output implies $[S]$. The
corollary's "**No wrong-output cell exists** in the conditional-law
model" is stronger than what is proved: a wrong-output configuration on
the complement of $\mathrm{E1}\cap\mathrm{E2}$ is not excluded, and its
probability is only bounded by $3\delta/4$. The correct statement is
"the wrong-output event has probability at most $3\delta/4<\delta$", and
the list "must defeat P1, the realised $h^*\in H_{\rm div}$ hypothesis,
or the $B=L$ fold model" should add "or be a concentration failure on
$\mathrm{E1}^c\cup\mathrm{E2}^c$". This is a wording repair, not a
mathematical gap in Theorem T.

## 2. The refutation cell (item 2): PASS with repair

The cell: $L=2000$, $h^*=2$, $M=1000$, $S$ with even positions $A$ except
position $1000$ which is $C$, odd positions all $C$; $p=(1999/2000,
1/2000)$.

Exact recomputation (my verifier [F], independent code):
- $S$ is primitive: an even period $d$ would move the unique even $C$ to
  an even $A$ unless $d\equiv0\ (2000)$; an odd period maps even $A$ to
  odd $C$. Every proper divisor fails.
- Fold at class 0: bin0 $=[999,1,0,0]$, bin1 $=[0,1000,0,0]$.
- Centre bars: bin0 $A=1997001/2000$, $C=2999/2000$; bin1
  $C=1999001/2000$, $A=999/2000$ (others $0$). $V=(A,C)$, primitive,
  rounded total $R=1$. Direct check: $V$ repeated differs from $S$ only
  at position $1000$ (letter $C$), so Lemma 3.5 returns $[S]$; this
  agrees with Theorem BN.
- Entry $(1,A)$: mean $999/2000$, variance of the conditional mean
  $(14/15)^2p_0p_1 999^2=10861688439/25000000\ge400$, and
  $\sigma^2_{\max}\le33870030317/75000000\le460$.

Berry–Esseen: with $\rho\le M\sigma^2$ (range $M$), $C_{\rm BE}=3/5$,
$\sigma\ge20$ and $\sqrt N\ge1131$ one gets
$C\rho/(\sigma^3\sqrt N)\le C M\sigma^2_{\max}/(20^3\cdot1131)
=33870030317/1131000000000\le3/100$. Chebyshev for entry $(0,C)$:
$101820090951/250629182720000\le1/1000$. E1: $32\cdot2^{-15}\le1/1000$.
On E1 the empirical argmax is $(A,C)$ and both entries are off-max, so
$\hat R\ge2$ and `out_q` declines.

**Repair.** The standard Berry–Esseen bound at threshold $1/2$ is
$\Pr[z_{1,A}\le1/2]\le\Phi(x)+C\rho/(\sigma^3\sqrt N)$ with
$x=(1/2-999/2000)\sqrt N/\sigma>0$, so
$\Pr[z_{1,A}>1/2]\ge1/2-x/\sqrt{2\pi}-3/100$, not $1/2-3/100$: the
$\Phi(x)-1/2$ term ($\le0.0113$) is dropped in the note. With it the
mismatch bound is $405144469647511603033/885817517676000000000\approx
0.4574\ge2/5$ (the note's $415135514633083645243/885817517676000000000
\approx0.4686$), so the final $\ge2/5$ at $N=64\cdot2000\cdot10$ still
holds.

**"Strengthens with $N$" is reversed.** The mean $999/2000$ lies *below*
the threshold $1/2$, so $\Pr[z_{1,A}>1/2]\to0$ as $N$ grows; the
$1/\sqrt N$ Berry–Esseen error shrinks, but $x$ grows like $\sqrt N$. At
$N=128000000$ the same bound is $154072443/400000000\approx0.385<2/5$.
The note's "so reproduction fails at every consensus constant $\ge64$" is
therefore not established by this computation; what is proved is the
failure at the verified instance ($N=\lceil64Ls\rceil$, $s=10$, $u=3$,
$\delta=1/8$). Whether the bound stays above $\delta=2^{-u}$ for larger
$u$ is a separate comparison that the note does not carry out.

What the cell defeats is reproduction (and completeness routed through
it): the empirical decision declines where the centre outputs. It does
not defeat soundness (decline is safe) and does not affect $O(nL)$
time; the note says both, correctly.

## 3. Lemma REPRO (item 3): PASS

Hypotheses: centre $R=1$ (so Theorem BN gives $D=1$, $p_0\ge7/10$, true
entry $T^*$) and (i) $\bar n_{c,\bar V_c}\ge44M/49$ every bin,
(ii) $\bar n_{T^*}\le5/4$, (iii) every other off-$\bar V$ entry $\le1/3$.
On $\mathrm{E1}\cap\mathrm{E2}$ (probability $\ge1-3\delta/4\ge1-\delta$ at
$N=\lceil64Ls\rceil$):
- (i): since $44M/49\ge4/3$ ($M\ge118$), E2 gives
  $z_{\bar V}\ge(7/8)(44M/49)=11M/14$, which also gives the top gate
  $C/N\ge M/60+(14/15)(11M/14)=3M/4$. The other entries are below
  $11M/14$ because their centre value is at most $5M/49$ and
  $z\le(9/8)\bar n+1/6$. (The note cites "Step 1 of Theorem T" for this;
  Step 1 used the top gate, so the citation is slightly loose, but the
  conclusion is immediate from (i).)
- (ii): $\bar n_{T^*}\le5/4<4/3$, so the deviation is $1/6$:
  $z_{T^*}\in[7/10-1/6,5/4+1/6]\subset(1/2,3/2)$, hence
  $\hat r_{T^*}=1$.
- (iii): $z\le1/3+1/6\le1/2$, and half-to-even gives
  $\hat r=0$.
Hence $\hat R=1$ with entry $T^*$ and output $[S]$. The margins are
correctly stated as assumptions, and the note checks they are not
consequences of $R=1$ (the §4 cell violates (ii) and (iii)). The exponent
budget is the E1/E2 budget of §1.2 at consensus $\lceil64Ls\rceil$; no
margin uses a different sample size.

## 4. (P-sound), (P-complete), composition (item 4): PASS with repair

**Scope words.** The "Restricted (P-sound)" paragraph states its
restrictions explicitly: $B=L$ slice, $h^*\in H_{\rm div}$, premise P1,
$L\ge2000$, under the inherited $O(nL)$ work. It does not claim
Definition P's (P-sound) over $\mathcal C_{506}$; §5 lists (a) $|S|>L$
outside the fold model, (b) literal-selection tilt, (c) $L<2000$, and
says "(P-sound) full Definition-P ... not obtained". That is accurate:
Definition P quantifies over all $S\in\mathcal C_{506}$ with $|S|\le B$
and all $B\ge L$, and none of that is proved here.

**(P-complete) does not follow.** Correct: Theorem T is soundness-side
(decline is always allowed); completeness on the band would need
reproduction, refuted without margins in §4. The note does not claim
(P-complete) is impossible, and leaves the $H_q$ completeness of
Theorem C (a different route) unchanged. The residual classes stay open.

**Composition change.** The only change is the consensus block
$16Ls\to64Ls$. The total reads are
$314Ls$ (selection, $14000\sqrt L\,s\le314Ls$ for $L\ge2000$) $+s$
(seeds) $+64Ls\le379Ls\le384Ls$, so $384$ is a valid bound. (The old
budget was $350Ls$ with a $16Ls$ consensus block; the naive replacement
$350-16+64=398$ is avoided because the selection bound $314Ls$ is tighter
than the old $334Ls$ allowance.) $c_q$:
$384/10^{-8}=3.84\times10^{10}$ (old $350/10^{-8}=3.5\times10^{10}$).
`VERIFY_u`, tag 6 and $O(nL)$ are unchanged: the certificate is the same
tag-6 structural one ($V$ repeated with one position changed), accepted
in $O(L)$; the consensus constant only changes `out_q`'s statistical
decision, and $384Ls$ reads of length $L$ are $O(L^2s)=O(nL)$.

**Repair (constant display).** Definition P compares $N_q(B,L,u)$ with
$N^*(B,L,2^{-u})$, where $t=u$ and $s=t+\ln L$ exactly; there
$384Ls\le3.84\times10^{10}N^*$ is correct. The note's §1/§5 write the
comparison with a general $\delta$ and $s=u+\ln L$,
$u=\lceil\max(3,t)\rceil$: since $u\le t+1$, one only has
$s\le t+1+\ln L$ and
$384Ls\le384(1+1/(t+\ln L))L(t+\ln L)\le422.4\,L(t+\ln L)$, i.e. a
general-$\delta$ constant $4.224\times10^{10}$, not $3.84\times10^{10}$.
The one-line clarification is to state the display at $\delta=2^{-u}$
(the Definition P form, as in [near-periodic-final-506.md](near-periodic-final-506.md)
§4.3), or to quote $4.224\times10^{10}$ for general $\delta$. The
composition itself is unaffected (it applies $X2'(c)$ at $u$).

## 5. SC2/SC3 repairs (item 5): PASS

Against [near-periodic-band2-audit-506.md](near-periodic-band2-audit-506.md)
§2:
- **SC2** ($a_1\ge1$, $b_0=0$): the audit's missing $a_3,b_3$ lines are
  present ("if $a_3\ge1$ then $x_3\ge pa_3>1/2$ ... if $b_3\ge1$ then
  $y_3\ge pb_3>1/2$", with $a_3=a_2=0$ used), and the conclusion
  $t_2=0$, $x_1=t_1+(1-p)(M-t_1)\ge D\ge3$, $R\ge3$ follows.
- **SC3** ($a_1=0$, $b_0\ge1$): the incomplete symmetry is replaced by
  the direct argument ($y_0\ge pb_0>1/2$; any of $a_2,a_3,b_2,b_3\ge1$
  gives a second rounded entry), giving $t_1=0$, $t_2=b_0=D$,
  $y_0\ge D\ge3$, $R\ge3$.

Both are exactly the audit's one-line repairs; no conclusion of Theorem
H2-close changes. My exact sweep at $M=9$ over all real $p$ (breakpoints
of both rows and midpoints, 93720 values) finds no $R=1$ at
$D\in\{2,3,4\}$; the shipped sweep (84552 values, it omits the
$y$-argmax ties, which cannot change $R$ because tied entries round
equally) also finds none, and I reproduced its count exactly with the
same convention.

## 6. Verifier and merge safety (item 6): PASS

**Shipped verifier.** `python3 docs/research/verify_506_near_periodic_noisy.py`
runs in about 6 s and ends with `OK: all near-periodic noisy-transfer
checks passed` (all lines `[ok]`). It is exact (`Fraction`, integers; no
floats).

**Independent verifier.**
[`verify_506_near_periodic_noisy_audit.py`](verify_506_near_periodic_noisy_audit.py)
imports nothing from the shipped one. It reproduces: [A] the toolbox;
[B] $370048/592857\ge62/100$, margin $123833/104076$, $6272/2445\ge5/2$,
the $h^*=2$ slope separation ($16$ fails, $64$ succeeds), and the E1
exponent; [C] all robust-BN inequalities analytically for all $h$ and on
a grid to $h=20000$; [D] 272216 exhaustive exact variance cells; [E]
93720 exact $p$ values with no $R=1$; [F] the refutation cell's exact
numerals ($10861688439/25000000$, $33870030317/75000000$,
$33870030317/1131000000000$, $101820090951/250629182720000$) and the
repaired mismatch bound; [G] the margin identities; [H] the SC2/SC3
identities on exact cells; [I] the composition constants. All pass.

**Merge safety.** `git log --merges 208f4e8..a22f67af` is empty (no merge
commits in the branch's range). `git merge-tree --write-tree
origin/optimal-noisy a22f67af` exits $0$ with tree `b6619a6e` (clean
merge into the current tip `8babb60a`). The two commits are signed
(`%G? = U`, good signature, unknown trust) with author and committer
Otto Jung <otto.jung@vauplace.com>.

## 7. Minor observations (none changes a claimed result)

1. Corollary (a) of §3: wording repair as in §1.5.
2. The Berry–Esseen line of §4: retain $\Phi(x)-1/2$, and delete
   "strengthens with $N$"; the $\ge2/5$ is at the verified instance
   only (§2).
3. The $c_q$ display for general $\delta$ (§4).
4. Lemma REPRO's citation "by Step 1 of Theorem T" for the non-top
   entries: the conclusion follows from margin (i) directly (§3).
5. Step 3's display $z>3/2$ before "$\hat r\ge3$": the proven bound is
   $z\ge581/168>5/2$; $\ge2$ would suffice.
6. The shipped verifier's [E] omits the $y$-argmax tie breakpoints;
   harmless because $R$ is continuous there (checked: the augmented
   sweep also has no $R=1$).

## 8. Ledger

* **Question.** Independent, adversarial audit of
  `near-periodic-noisy-506.md` at `a22f67af`: Theorem T's soundness
  transfer (robust BN, the $\bar D$ bound from the output event, the
  single-pair $D=2$ cycle-cuts spill, P1 discipline); the $L=2000$,
  $h^*=2$ refutation cell; Lemma REPRO's margins; the restricted
  (P-sound) statement and the non-derivation of (P-complete); the
  composition change and $c_q$; the SC2/SC3 repairs; the shipped
  verifier; merge safety into the current `origin/optimal-noisy`.
* **Result.** **PASS with two display repairs and one constant-display
  clarification; no FAIL of a claimed result.** Theorem T is correct
  under P1, including the robust-N theorem-B case analysis and the
  cycle-cuts argument for the single-pair $D=2$ case; P1 is stated and
  every downstream claim is labelled with it. The refutation cell's
  arithmetic and its $\ge2/5$ bound at $N=64\cdot2000\cdot10$ are
  reproduced; its Berry–Esseen line drops a $\Phi(x)-1/2$ term and the
  claim that it strengthens with $N$ is reversed, but the final
  inequality still holds. Lemma REPRO's margins and exponents are
  correct. The restricted (P-sound) scope is honest and (P-complete)
  correctly does not follow; $c_q=3.84\times10^{10}$ is exact at
  $\delta=2^{-u}$ (general $\delta$: $4.224\times10^{10}$). SC2/SC3 are
  exactly the audit's repairs. The shipped verifier passes; my
  independent verifier passes; the merge into `8babb60a` is clean with
  no merge commits in range.
* **Epistemic class.** Independent audit of an analytical research note
  with exact finite verification. My verifier is finite evidence for the
  displayed arithmetic; the general statements were checked as written
  arguments against the imported audited statements.
* **Assumptions.** Exactly $\varepsilon=1/20$; the #506 benchmark and
  scope lock; $B=L$ slice with $L\ge2000$; $u\ge3$; realised
  $h^*\in H_{\rm div}$; Definition P/V; Lemma S, Theorem G, Proposition
  O, Lemma 3.5, $H_{\rm div}$, `out_q`, Lemma MC/RB, Theorems H2-close/BN
  at their audited statements; premise P1.
* **Evidence.**
  `verify_506_near_periodic_noisy_audit.py` (all `[ok]`, about 100 s):
  the exponent coefficients, the analytic robust-BN inequalities, the
  exhaustive variance cells, the complete $M=9$ sweep, the refutation
  cell with the corrected mismatch bound, the margin identities, the
  SC2/SC3 cells, the composition constants. Plus the shipped verifier
  run (exit 0, about 6 s) and `git merge-tree` tree `b6619a6e` with an
  empty `--merges` log.
* **Failed approaches.** Trying to fault the $M=9$ shape-split sweep via
  missing $y$-argmax tie breakpoints: $R$ is continuous at argmax ties
  (tied entries round equally), and the augmented sweep (93720 values)
  still finds no $R=1$. Trying to find a Theorem T counterexample in the
  single-pair $D=2$ case without the cycle-cuts spill: PEN alone is
  short by a constant, as the note says. Trying to keep the $2/5$
  margin of the refutation uniformly in $N$: impossible for this cell,
  since the mean $999/2000$ is below the $1/2$ threshold (the bound at
  $N=1.28\times10^8$ is already $0.385$).
* **Recommended next packet.** (i) Apply the two display repairs and the
  $c_q$ clarification (editorial). (ii) Literal-selection transfer:
  bound or refute the tilt under the gates in R2-amb$''$, or a literal
  wrong-output cell. (iii) (P-complete) on
  R2-tie-amb$''\cup$R2-amb$''$ via a margin-free route not routed
  through reproduction; $X10'$ unchanged. (iv) A refutation uniform in
  $N$ (a cell whose mismatch probability stays above $\delta$ for every
  consensus constant) if the band's reproduction is to be refuted beyond
  the verified instance.
* **Branch and commit.** `research/506-s49-npnaudit-20261212`, based on
  `origin/optimal-noisy` at `8babb60a`; this note and
  `verify_506_near_periodic_noisy_audit.py` are committed on it (see
  `git log` on the branch). Not merged.
