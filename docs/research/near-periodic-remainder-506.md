# The last near-periodic remainder: corner-audit repairs, a class-invariant mixture guard for the high-fold cell, a realisable $D=1$ R2-amb cell with certified correct output, and the restated Theorem D$''$ (#506 milestone 2, B = L slice, h = L)

Status: **research note, new result; audited PASS (near-periodic-remainder-audit-506.md, c15ce3f) with minor observations: Lemma CI's proof needs the stated uniformity step u_i = r_i + s_i; the residual R2-tie-amb-narrow'' u R2-amb-narrow'' stays open and no (P-complete) class is discharged. Session 49, 2026-12-12, branch
`research/506-s49-nprem-20261212`, base `origin/optimal-noisy` at
`e9922c3`.** No Lean, no merge, no manuscript or slide change. This note
works only on the $B=L$ branch ($h=L$) at exactly $\varepsilon=1/20$. It
does not solve milestone 2, does not discharge $X10'$, and claims no
general lower bound. A failed construction is not an impossibility
proof.

**Headline results.** (1) **The corner audit's two one-line repairs are
applied (proved).** Theorem E's displayed step is replaced by the direct
chain through $\mathbf E\mu_{\rm sel}$ (Lemma N's own Jensen/Cauchy-
Schwarz argument), and Lemma M is used at the strict margin
$\gamma=10<65/6$; the corner verifier output is regenerated exactly
(41 `[ok]` lines, including the previously omitted `tamb` line).
(2) **The `rem` high-fold cell is closed as a sound decline (proved +
verified finite).** A class-invariant fold profile makes the selection
mixture irrelevant: the per-read bin law is the same at every selected
class, so (P-mean) holds with zero tilt and (P-var) holds with
$\mathrm{Var}\le M/4$. Lemma R$'$ then gives, on an event of probability
$\ge1-\delta/C_0$, a rounded total $200\ne1$ and $V=(A,A)$ of minimal
period $1\ne h^*=2$: `out_q` declines at $N=\lceil16Ls\rceil\le3\cdot
10^9N^*$. The corner note had left this cell open. (3) **A realisable
$D=1$ R2-amb cell with certified correct output (proved + verified
finite).** At $L=2000$, $h^*=16$, $V=A^{15}C$, $S=V$ off one position
and $T=V$: $\Delta^*=248<(5/2)\sqrt{L\ln L}$, (P-M1) holds, Lemma M
fails, $D_{u^*}=1$, and the quantitative selection bound
$E=188356/14605\ge64/5$ gives (P-mean) and (P-var). Hence `out_q`
returns a rotation of $S$ with probability $\ge1-\delta/C_0$ (the
$V$-period, top, cap and total gates all pass; Lemma 3.5). This answers
the corner note's "no $D=1$ R2-amb cell is exhibited". (4) **Theorem
D$'''$ restated** with the two new cases; the residual remainder is
exactly the two narrow classes further intersected with the new
exclusions, and **no (P-complete) truth class of $X10'$ is
discharged**.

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
[near-periodic-marginal-fix-506.md](near-periodic-marginal-fix-506.md)
with
[near-periodic-marginal-fix-audit-506.md](near-periodic-marginal-fix-audit-506.md)
(Lemmas R$'$, 4.1$'$; Theorems A, C$'$, D$'$; $(\mathrm{P}\text{-}\Delta^*)$,
$u^*$, (P-M1), the exact total $D_{u^*}$);
[near-periodic-marginal-506.md](near-periodic-marginal-506.md) with
[near-periodic-marginal-audit-506.md](near-periodic-marginal-audit-506.md)
(the failed printed margin, kept only as history);
[near-periodic-decline-506.md](near-periodic-decline-506.md) with
[near-periodic-decline-audit-506.md](near-periodic-decline-audit-506.md)
(Theorem 3.1 under (H-GAP), $C_0=331\times10^8$, the read ceiling);
[near-periodic-final-506.md](near-periodic-final-506.md) with
[near-periodic-final-audit-506.md](near-periodic-final-audit-506.md)
(the `out_q` gates of \S4.1, Lemma 3.5, the post-normalisation reading of
the minimal-period gate);
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (Definitions P/V,
$X10'$, \S6.4);
[shared-verify-composition-506.md](shared-verify-composition-506.md)
with
[shared-verify-composition-audit-506.md](shared-verify-composition-audit-506.md)
($H_V$, Corollary 4.5 at $B=L$);
[full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md)
($10^{-8}L(t+\ln L)\le N^*(L,L,\delta)$).

The audited corner packet `near-periodic-corner-506.md` and its audit
`near-periodic-corner-audit-506.md` are **not on `origin/optimal-noisy`**
at this base; they were read at the audited commit `3369bd7` of
`origin/research/506-s49-npcorner-20261212` (audit) and are cited here by
path, not as local links. Their statements are used at the audit's
verdicts.

Companion bounded verifier:
[`verify_506_near_periodic_remainder.py`](verify_506_near_periodic_remainder.py)
(standard library only; exact integer and `Fraction` arithmetic; no
Monte Carlo). Recorded output in \S7.

Labels: **proved** (written argument), **verified finite** (exact bounded
computation, evidence only), **imported** (proved in an accepted note),
**open**, **conjecture** (labelled, one-way).

## 0. Result summary

| Item | Verdict |
|---|---|
| Theorem E proof step repaired via $\mathbf E\mu_{\rm sel}$ + Lemma N's second-moment bound | **proved** (\S2.1); tie-cell arithmetic verified finite |
| Lemma M at the strict $\gamma=10$ | **proved** (\S2.2); budget verified finite |
| Corner verifier output regenerated (41 `[ok]` lines) | **exact transcript** (\S2.3) |
| Class-invariant fold guard (mixture-aware): no selection tilt, (P-var) free | **proved** (\S3.1) |
| `rem` high-fold cell: sound decline, $N\le3\cdot10^9N^*$ | **proved + verified finite** (\S3.2) |
| Quantitative realised-class margin Lemma 4.1$''$ ($E$ from the actual $\Delta^*$) | **proved** (\S4.1) |
| Realisable $D=1$ R2-amb cell with correct output | **proved + verified finite** (\S4.2-4.3) |
| Theorem D$'''$ restated; exact residual remainder | **proved conditional + honest open list** (\S5) |
| $X10'$ (P-complete) at $B=L$ discharged | **none**; interface unchanged (\S6) |

## 1. Setting and imports

Throughout $\varepsilon=1/20$, $K(a,a)=19/20$, $K(a,b)=1/60$
($a\ne b$), letters ordered $A<C<G<T$, $t=\log_2(1/\delta)$,
$u=\lceil\max(3,t)\rceil$, $s=u+\ln L$,
$H_{\max}=\sqrt{L/\ln L}$,
$H_{\rm div}=\{h:h\mid L,\ h<L,\ h\le H_{\max}\}$, $M_h=L/h$,
$C_0=331\times10^8$. The truth slice is $h=B=L$: $S$ primitive circular
of length $L$, every read a full noisy rotation of $S$ (imported read
law). For a realised reference $T$ of length $h^*$, the folded counts are
$n_{c,a}(\kappa)=\#\{j:S_{c-\kappa+jh^*}=a\}$,
$M_T(\kappa)=\#\{y:S_y=T_{y+\kappa}\}$, and the per-read aligned bin
count has mean $M_{h^*}/60+(14/15)n_{c,a}(\kappa)$ (imported
open-pieces Lemma 3.1). $u^*=\arg\max_\kappa M_T(\kappa)$,
$\Delta^*=\min_{s\ne0}(M_T(u^*)-M_T(u^*+s))$ (fix note \S2.2),
$D_{u^*}=\sum_c(M_{h^*}-\max_a n_{c,a}(u^*))$. `out_q` and its gates
are the imported specification of the final note \S4.1: decline unless
$h^*$ is defined, $V$ has minimal period exactly $h^*$ (read
post-normalisation), every bin top frequency $\ge3/4$, every class
defect cap $\le M_{h^*}/4$, and the rounded total is $1$; then output the
Lemma 3.5 rotation class.

Standard toolbox (imported): $1-x\le e^{-x}$; Hoeffding; one-sided
Bernstein $\Pr[\sum D-\mathbf E\le-t]\le\exp(-t^2/(2(V+t/3)))$;
Cauchy-Schwarz/Jensen; $e\ge27/10$; $\ln2\le7/10$; $\ln L\ge7$ for
$L\ge2000$; $\ln331\le6$; $\ln10\le12/5$; hence $\ln C_0\le26$. In this
note also: $\ln2000\le125/16$, proved in \S4.2 from
$e^{125/16}\ge(27/10)^7(1097/512)\ge2000$ (exact, verifier [A]).

## 2. Corner-audit repairs

### 2.1 Theorem E's step (proved)

The audited corner note writes
$\mathbf E\mu_{\rm sel}\le\mu_{u^*}+M/100$ and then, "with Lemma N",
$\mathbf E C[c_0][a]/N\le29M/60+M/100+\sqrt{h^*M/4}$. Lemma N bounds by
$\max_\kappa\mu_\kappa(c_0,a)$, not by $\mathbf E\mu_{\rm sel}$; on the
tie cell $\max_\kappa\mu_\kappa({\rm bin}\,1,A)=950>750$
(verified finite). The repair is the first line of Lemma N's own proof
applied to $\mu_{\rm sel}$ instead of $\max_\kappa\mu_\kappa$:

$$
\mathbf E g_{\rm sel}
=\mathbf E\mu_{\rm sel}+\mathbf E[g_{\rm sel}-\mu_{\rm sel}]
\le\mu_{u^*}+\frac{M}{100}
+\sqrt{\mathbf E(g_{\rm sel}-\mu_{\rm sel})^2}
\le\mu_{u^*}+\frac{M}{100}+\sqrt{\frac{h^*M}{4}} .
$$

The second inequality is Cauchy-Schwarz/Jensen; the last is
$\mathbf E(g_{\rm sel}-\mu_{\rm sel})^2
=\sum_\kappa\mathbf E[(g_\kappa-\mu_\kappa)^2\mathbf1_{{\rm sel}=\kappa}]
\le\sum_\kappa\mathrm{Var}(g_\kappa)\le h^*M/4$ (fixed class: $M$
independent Bernoulli indicators). The first inequality is imported Lemma
4.1$'$ ($\Pr[{\rm sel}\ne u^*]\le(h^*-1)e^{-E}$ with
$M(h^*-1)e^{-E}\le M/100$). Nothing else changes: a tied bin has
$\mu_{u^*}(c_0,a)\le29M/60$ for every $a$, and
$\gamma/M\ge3/4-29/60-1/100-\sqrt{h^{*2}/L}/2
\ge3/4-29/60-1/100-189/1000=203/3000$
with the Hoeffding budget $2\cdot16L(u+7)(203/3000)^2
\ge t\ln2+\ln C_0+\ln4$. On the tie cell the repaired bound is
$1450/3+10+45/2=3095/6<750$ (verifier [F]), while the old
$\max_\kappa$ form gives $950>750$: the statement is unaffected and the
displayed proof step is now valid.

### 2.2 Lemma M at the strict margin (proved)

Lemma M needs
$\max_{\kappa}\mu_\kappa(c,a)+\sqrt{h^*M/4}<3M/4-\gamma$ with
$\gamma>0$. At $h^*=2$, $M=1000$, the worst slot of `sym`/`tamb` has
$\max_\kappa\mu_\kappa=2150/3$, so
$\max_\kappa\mu_\kappa+\sqrt{h^*M/4}=4435/6=750-65/6$: the note's
$\gamma=65/6$ gives equality, not a strict inequality. Take
$\gamma=10<65/6$; then $4435/6<740$ (verified finite). The Hoeffding
budget is
$4\exp(-2N\gamma^2/M^2)\le\delta/C_0$ with $N=\lceil16Ls\rceil$:
the exponent is $2\cdot16Ls\cdot100/10^6=Ls/312.5$, i.e.
$6.4s\ge6.4(u+7)$ at $L=2000$, with base $64\ge59/2$ at $u=3$ and
slope $32/5\ge7/10$ in $u$ (the right side is at most
$(7/10)u+26+\ln4\le(7/10)u+27.4$). Hence the `sym`/`tamb` decline
stands at $N\le3\cdot10^9N^*$ (imported envelope).

### 2.3 Regenerated verifier output (exact transcript)

Running the audited corner verifier
`python3 docs/research/verify_506_near_periodic_corner.py` at the
audited packet prints exactly (the note's recorded block omitted the
`tamb f*` line):

```
[ok] [A] ln2<=7/10: 27^7 >= 2^10*10^7
[ok] [A] ln2000<=8: 27^8 >= 2000*10^8
[ok] [A] ln331<=6: 27^6 >= 331*10^6
[ok] [A] ln10<=12/5: 27^12 >= 10^17
[ok] [A] lnC0<=26: 6+96/5=25.2<=26
[ok] [A] 1/(2sqrt7)<189/1000: 10^6<=378^2*7
[ok] [A] eta_CS=45/2: 45^2>=2000 covers sqrt(500)
[ok] [B] sym primitive (brute force over proper divisors)
[ok] [B] sym lag disagreements {1: 1000, 2: 4, 4: 8, 5: 996, 8: 16, 10: 20, 16: 32}: strict min at h*=2 (selection realisability)
[ok] [B] sym f*=3/4, M(3/4-f*-1/60)=-50/3<0: case (i) fails
[ok] [B] tamb primitive (brute force over proper divisors)
[ok] [B] tamb lag disagreements {1: 1001, 2: 4, 4: 8, 5: 1003, 8: 16, 10: 20, 16: 32}: strict min at h*=2 (selection realisability)
[ok] [B] tamb f*=3/4, M(3/4-f*-1/60)=-50/3<0: case (i) fails
[ok] [B] tie primitive (brute force over proper divisors)
[ok] [B] tie lag disagreements {1: 1000, 2: 2, 4: 4, 5: 1000, 8: 8, 10: 10, 16: 16}: strict min at h*=2 (selection realisability)
[ok] [B] tie f*=1, M(3/4-f*-1/60)=-800/3<0: case (i) fails
[ok] [B] rem primitive (brute force over proper divisors)
[ok] [B] rem lag disagreements {1: 400, 2: 4, 4: 8, 5: 396, 8: 16, 10: 20, 16: 32}: strict min at h*=2 (selection realisability)
[ok] [B] rem f*=9/10, M(3/4-f*-1/60)=-500/3<0: case (i) fails
[ok] [B] sym M_T=(1000,1000) Delta*=0, unique A-majorities (P-M1 holds): R2-amb cell
[ok] [B] tamb M_T=(750,750) Delta*=0, bin0 tied A/G (P-M1 fails): R2-tie-amb cell
[ok] [B] tie M_T=(500,1500) u*=1 Delta*=1000 (premise holds), bin1 tied: R2-tie-conc cell
[ok] [B] rem M_T=(1000,1000) Delta*=0, unique A-majorities 900/100, (P-M1) holds: R2-amb remainder cell
[ok] [C] seed word (AC)^1000 folds to template (A,C) of minimal period 2 (seed realisability)
[ok] [D] sym exact folded total at u* = 500 >= 2 (wrong q; decline is correct)
[ok] [D] tamb exact folded total at u* = 750 >= 2 (wrong q; decline is correct)
[ok] [D] tie exact folded total at u* = 500 >= 2 (wrong q; decline is correct)
[ok] [D] rem exact folded total at u* = 200 >= 2 (wrong q; decline is correct)
[ok] [E] sym Lemma-M gate: worst slot bin0 A mean<=4435/6<750, gamma=65/6
[ok] [E] sym budget: base 676/9>=59/2, u-slope 338/45>=7/10 (covers all u>=3 at L=2000)
[ok] [E] tamb Lemma-M gate: worst slot bin0 A mean<=4435/6<750, gamma=65/6
[ok] [E] tamb budget: base 676/9>=59/2, u-slope 338/45>=7/10 (covers all u>=3 at L=2000)
[ok] [E] rem max-mean 856.7+22.5 above gate: Lemma M inapplicable (honest remainder)
[ok] [F] Theorem-E budget: gamma/M>=203/3000, base 659344/225>=59/2, u-slope 329672/1125>=7/10
[ok] [F] Theorem-E E_top increases in L (coefficient >0) and the gamma envelope is L-uniform via lnL>=7
[ok] [G] consensus scale fits N<=3000000000 N* at B=L (exact envelope)
[ok] [H] exhibit truths (h=L=2000) lie outside H_V (needs R1 or L<=9)
[ok] [H] sym: no T-letter (outside excursion family), 1000 cyclic runs (>4, outside four-block family)
[ok] [H] tamb: no T-letter (outside excursion family), 1001 cyclic runs (>4, outside four-block family)
[ok] [H] tie: no T-letter (outside excursion family), 1000 cyclic runs (>4, outside four-block family)
[ok] [H] rem: no T-letter (outside excursion family), 400 cyclic runs (>4, outside four-block family)
OK: all near-periodic corner checks passed
```

The `[E]` lines at $\gamma=65/6$ are numerically correct but non-strict;
\S2.2 is the strict replacement. The `[H]` obstruction lines are the
corner note's interface statement, restated in \S6.

## 3. The class-invariant fold guard and the `rem` cell

### 3.1 Lemma CI (proved)

**Definition.** For a realised $(h^*,T)$ the fold profile is
*class-invariant* if $n_{c,a}(\kappa)=n_{c,a}(0)$ for every
$\kappa\in\mathbb Z_{h^*}$, every bin $c$ and every letter $a$.

**Lemma CI (proved; mixture-aware guard).** If the fold profile is
class-invariant, then for every consensus read and every $(c,a)$ the law
of the aligned bin count $g_{c,a}$ given the selected class is the same
for every class; hence (P-mean) holds with zero tilt and (P-var) holds
with $\mathrm{Var}(g_{c,a})\le M_{h^*}/4$. If moreover (P-M1) holds at
$u^*$, Lemma R$'$ applies: on an event of probability
$\ge1-8h^*\exp(-(192/59)sh^*)$, $V=V^*$ and the rounded total equals
$D_{u^*}$; in particular `out_q` declines when $D_{u^*}\ge2$, and for
$D_{u^*}=1$ it returns a rotation of $S$ unless the $V$-period gate
declines (which is still a decline), at $N=\lceil16Ls\rceil$ in the
inherited $O(nL)$ work.

*Proof.* Given class $\kappa$, $g_{c,a}$ is a sum of $M_{h^*}$
independent Bernoulli indicators with mean
$M_{h^*}/60+(14/15)n_{c,a}(\kappa)$; by hypothesis this mean, and the
whole conditional law, do not depend on $\kappa$. Hence the mixture over
the selection distribution is that same law: $\mathbf E C[c][a]
=N(M_{h^*}/60+(14/15)n_{c,a}(u^*))=F_{c,a}$ exactly, and
$\mathrm{Var}(g_{c,a})$ is the fixed-class variance of a sum of
$M_{h^*}$ independent indicators, at most $M_{h^*}/4$. Lemma R$'$ is
imported with these premises and (P-M1). $\square$

The guard is mixture-aware in the precise sense that it never estimates
the selection distribution: the mixture is irrelevant because its
components coincide bin by bin.

### 3.2 The `rem` cell declines (proved + verified finite)

Take $L=2000$, $h^*=2$, $T=AC$ and $S$ with even positions
$A^{900}C^{100}$ and odd positions $C^{100}A^{900}$ (the corner note's
`rem` exhibit; $S$ is primitive, verified finite). At class $0$ both bins
have letter counts $[900,100,0,0]$; at class $1$ the two bins are swapped
and each is again $[900,100,0,0]$. Hence the fold profile is
class-invariant. Further $M_T(0)=M_T(1)=1000$ ($\Delta^*=0$),
(P-M1) holds with margins $800$, and $D_{u^*}=200\ge2$.

Lemma CI applies with $M=1000$: (P-mean) exact, (P-var)
$\le250$. On the good event $V=V^*=(A,A)$ and the rounded total is
$200$. But $(A,A)$ has minimal period $1\ne h^*=2$, and $200\ne1$: both
the $V$-period gate and the total gate fail, so `out_q` declines with
probability $\ge1-\delta/C_0$. (If one normalises $h$ down to $1$ at
$V$'s period, the fold is $1800/200$ and the rounded total is again
$200\ne1$: decline under either reading of the gate.) At
$N=\lceil16Ls\rceil\le3\cdot10^9N^*$ (imported envelope). The corner
note's `rem` is therefore not an open remainder member: it is a sound
decline. Lemma M indeed does not fire there
($856\frac23+45/2>750$), which is why the class argument, not a
max-mean argument, is the one that closes it.

## 4. A realisable $D=1$ R2-amb cell with certified correct output

### 4.1 Quantitative realised-class margin (proved)

**Lemma 4.1$''$ (proved).** Fix realised $(h^*,T)$ with $\Delta^*>0$
(so $u^*$ is unique) and let $t_{\min}=(14/15)\Delta^*$,
$E=t_{\min}^2/(2(L+t_{\min}/3))$. For each consensus read,
$\Pr[u_i\ne u^*]\le(h^*-1)e^{-E}$. Consequently, if
$M_{h^*}(h^*-1)e^{-E}\le1/100$ then (P-mean) holds, and if
$M_{h^*}^2(h^*-1)e^{-E}\le M_{h^*}/100$ then (P-var) holds with
$\mathrm{Var}(g_{c,a})\le13M_{h^*}/50$.

*Proof.* Lemma 4.1$'$'s argument verbatim up to the Bernstein bound:
$\Pr[\mathrm{diff}_s\le0]\le\exp(-t^2/(2(L+t/3)))$ with
$t\ge t_{\min}$ and the exponent increasing in $t$. The tilt is
$M_{h^*}(h^*-1)e^{-E}$ per read and the variance addition is
$M_{h^*}^2(h^*-1)e^{-E}$, as in Lemma 4.1$'$. $\square$

The difference from Lemma 4.1$'$ is only that no threshold
$(5/2)\sqrt{L\ln L}$ is required: the actual margin is used. This is what
makes a $D=1$ R2-amb cell analysable at all.

### 4.2 The cell (verified finite)

Let $L=2000$, $h^*=16$, $M=125$, $V=A^{15}C$ (the $C$ in bin $7$), $T=V$,
and $S=V$ repeated $125$ times with the single position $7$ changed from
$C$ to $A$. Then:

* $S$ is primitive (minimal period $L=2000$), so $S\in\mathcal C_{506}$.
* At $u^*=0$ (unique, $M_T(0)=1999$ and $M_T(\kappa)=1751$ for
  $\kappa\ne0$) the fold is bin $7=[1,124,0,0]$ and every other bin
  $[125,0,0,0]$; hence $D_{u^*}=1$ and (P-M1) holds (margins $123$ and
  $125$).
* $\Delta^*=1999-1751=248$, and
  $248^2=61504<(25/4)\cdot2000\cdot7\le(25/4)L\ln L$ (using
  $\ln L\ge7$): the cell is R2-amb and $(P\text{-}\Delta^*)$ fails.
* Lemma M fails: $\max_\kappa\mu_\kappa+\sqrt{h^*M/4}
\ge125/60+(14/15)\cdot124+45/2>3M/4$.
* $16\mid2000$, $16<L$, and $16\le H_{\max}$: since
  $\ln2000\le125/16$ (exact: $(27/10)^7(1097/512)\ge2000$),
  $16^2\ln2000\le16^2\cdot125/16=2000=L$.
* The front end selects $h^*=16$ on the all-clean selection tuple:
  $n_{\rm dis}(16)=2$ and $n_{\rm dis}(h)=248$ for
  $h\in\{1,2,4,5,8,10\}$, and the corner note's exact inverse-channel
  formula $Z_h=(900\,n_{\rm dis}(h)-87L)/784$ is strictly increasing in
  $n_{\rm dis}(h)$ (imported at $L=2000$).
* The seed word $V^{125}$ folds at $h^*=16$ to $V$, of minimal period
  $16$: the seed medoid is $T=V$ with positive probability. Both tuples
  have positive probability and the blocks are independent, so the
  realised pair $(16,V)$ occurs with positive probability (qualitative,
  as in the corner note; no constant is claimed).

The global top frequency is $1$ in every bin (some class is unanimous),
so case (i) fails; the cell is genuinely inside the corner note's
R2-amb-narrow.

### 4.3 Correct output (proved)

With $\Delta^*=248$, $t_{\min}=3472/15$, the exact value is
$E=188356/14605\ge64/5$ (verified finite: $188356\cdot5\ge64\cdot14605$).
Using $e\ge27/10$ and $(10/27)^{4/5}\le1/2$
($32\cdot10^4\le27^4$),
$e^{-E}\le(10/27)^{64/5}\le(10/27)^{12}/2=:P_0/15$ with
$P_0=\frac{15}{2}(10/27)^{12}$. Then
$M(h^*-1)e^{-E}\le125P_0\le1/100$ and
$M^2(h^*-1)e^{-E}\le125^2P_0\le125/100$, so Lemma 4.1$''$ gives
(P-mean) and (P-var) with $\mathrm{Var}\le13M/50=32.5$.

Lemma R$'$ applies ((P-M1) holds at $u^*$), and its budget
$8h^*e^{-(192/59)sh^*}\le\delta/C_0$ closes with $h^*=16$, $s\ge10$:
$128(10/27)^{520}\le1/(8\cdot331\cdot10^8)$ (verified finite). On its good
event $V=V^*$ (minimal period $16$), every bin top is at least $3/4$
(the $V$-letter means are $\ge117.4$ of $M=125$, minus the deviation
$2/5$ and tilt $1/100$), the defect cap is $1\le M/4$, and the rounded
total is $D_{u^*}=1$; the unique nonzero certificate entry is
$(c_0,a)=(7,A)$. Lemma 3.5 (imported) then gives a rotation of $S$.
Hence `out_q` returns a rotation of $S$ with probability
$\ge1-\delta/C_0$ at $N=\lceil16Ls\rceil\le3\cdot10^9N^*$, in $O(nL)$.

This is a realisable $D=1$ R2-amb cell with certified correct output. It
is not a truth-class (P-complete) statement: the argument is conditional
on the realised pair $(h^*,T)$, and it does not show that every $D=1$
R2-amb pair outputs correctly. If $\Delta^*=0$ the mixture can smear the
single defect across classes, the rounded total need not be $1$, and the
branch then declines (safe) or in principle rounds wrongly (no such cell
is exhibited); general $D=1$ R2-amb behaviour stays **open**.

## 5. Theorem D$'''$ and the exact residual remainder

**Theorem D$'''$ (proved conditional; restatement of Theorem D$''$ with
the new cases).** On the $B=L$ slice at $\varepsilon=1/20$, let
$(h^*,T)$ be realised with $h^*\in H_{\rm div}$ and $u^*$ as in \S1. If
any one of

* (i) some bin satisfies imported decline Theorem 3.1's gap condition
  with the global $f^*_c$ (imported);
* (ii) $h^*=1$ (Theorem A, imported);
* (iii) (P-M1) at $u^*$ and the quantitative margin condition
  $\mathrm{QM}$: $M(h^*-1)e^{-E}\le1/100$ and
  $M^2(h^*-1)e^{-E}\le M/100$, $E$ as in Lemma 4.1$''$ (this note
  \S4.1 + imported Lemma R$'$; it subsumes $(P\text{-}\Delta^*)$ +
  (P-M1) by the fix note's Lemma 4.1$'$);
* (iv) some bin tied at $u^*$ and $(P\text{-}\Delta^*)$ (Theorem E,
  repaired in \S2.1);
* (v) Lemma M's max-mean condition with a strict $\gamma>0$ whose
  Hoeffding budget closes, e.g. $\gamma=10$ (\S2.2);
* (vi) the fold profile is class-invariant and (P-M1) holds at $u^*$
  (Lemma CI, \S3.1);

then `out_q` declines when $D_{u^*}\ge2$ and, when $D_{u^*}=1$,
returns a rotation of $S$ or declines at the $V$-period gate, with
probability at least $1-\delta/C_0$ at consensus
size $N=\lceil16Ls\rceil$ (inside $331Ls+2\sqrt L+s+2$) in the inherited
worst-case $O(nL)$ word-RAM work, for every tie-breaking rule.

*Proof.* (i), (ii) imported; (iii) Lemma 4.1$''$ + Lemma R$'$; (iv)
Theorem E with \S2.1; (v) Lemma M with \S2.2; (vi) Lemma CI. Gates,
blindness ($h$, $B$ unused) and work are inherited. $\square$

**Exact residual remainder (proved partition).** Outside
(i)$\cup\cdots\cup$(vi), with $h^*\ge2$ and (ii) vacuous, $(P\text{-}\Delta^*)$
must fail: if it held, a tie gives (iv) and (P-M1) gives (iii) (by the
fix note's Lemma 4.1$'$). The residual is exactly the disjoint union of

* **R2-tie-amb-narrow$''$:** tied at $u^*$, $\neg$(i),
  $\neg(P\text{-}\Delta^*)$, $\neg$(v). (Here (iii) fails because (P-M1)
  fails, (iv) fails because $(P\text{-}\Delta^*)$ fails, and (vi) fails
  because (P-M1) fails, whatever $\mathrm{QM}$ and class-invariance do.)
* **R2-amb-narrow$''$:** (P-M1) at $u^*$, $\neg$(i),
  $\neg(P\text{-}\Delta^*)$, $\neg\mathrm{QM}$, $\neg$(v), and the fold
  profile is not class-invariant. (Here (iv) fails for lack of a tie and
  (vi) for lack of class-invariance.)

This is contained in the corner note's R2-tie-amb-narrow
$\cup$ R2-amb-narrow, and it no longer contains either named cell: the
`rem` cell is in (vi), the $D=1$ cell of \S4 is in (iii). No member of
the residual is exhibited here, and **whether the residual is empty is
open**; the corner note's partition and the imported R2/R4/$X10'$
dependencies are otherwise unchanged.

## 6. What this leaves of the near-periodic part of $X10'$ at $B=L$

**No (P-complete) truth class of $X10'$ is discharged.** By
[composition3-promise-506.md](composition3-promise-506.md) \S6.4,
$X10'$ needs (P-complete) on all of $H_{10}=\{S\in\mathcal C_{506}:
|S|=L\}$ and (P-sound) over $\mathcal C_{506}$, both for a fixed
$O(nL)$ verifier interface (Definition V). The results here are about
realised pairs $(h^*,T)$ and the conditional distribution of the
consensus block: \S3 proves a decline for the `rem` pair, \S4 proves a
correct output for one $D=1$ pair, and neither proves a per-truth
statement for all $S$ (the selection and seed blocks can realise other
pairs on the same $S$). The only $B=L$ composition coverage remains
$H_V\cup H_{ACAG}^{\rm bal}$ of
[shared-verify-composition-506.md](shared-verify-composition-506.md)
Corollary 4.5, and the exhibit truths of the corner packet lie outside it
(cited by path; the corner note \S7). Thus the near-periodic branch's
remaining $X10'$ obligations are exactly: (a) the residual remainder of
\S5; (b) a (P-complete) clause for all primitive length-$L$ truths, of
which the near-periodic branch covers only conditional realised pairs;
(c) (P-sound) outside the near-periodic class. Nothing in this note
changes the interface, and `out_q`'s decline emits no certificate, so the
tag-6 NP check sees no new object.

## 7. Finite verifier

`python3 docs/research/verify_506_near_periodic_remainder.py` (standard
library only; exact integer/`Fraction` arithmetic; no Monte Carlo).
Recorded output:

```
[A] toolbox
[ok] [A] ln2<=7/10: 27^7 >= 2^10*10^7
[ok] [A] ln2000<=125/16: (27/10)^7*(1097/512) >= 2000
[ok] [A] ln331<=6: 27^6 >= 331*10^6
[ok] [A] ln10<=12/5: 27^12 >= 10^17
[ok] [A] lnC0<=26 for C0=331*10^8: 6+96/5<=26
[ok] [A] ln7>=2: 27^2 >= 7*10^2
[ok] [A] 1/(2sqrt7)<189/1000: 10^6 <= 378^2*7
[B] rem cell (R2-amb-narrow, high fold)
[ok] [B] rem primitive (minimal period L)
[ok] [B] rem class0 bins: [900,100,0,0] in both bins
[ok] [B] rem fold profile class-invariant: n_{c,a}(0)=n_{c,a}(1) for all c,a
[ok] [B] rem M_T=(1000,1000), Delta*=0
[ok] [B] rem n_dis strictly minimal at h*=2 (selection realisability)
[ok] [B] rem (P-M1): unique majority, margins>=1 (800)
[ok] [B] rem exact folded total at u* = 200 >= 2
[ok] [B] rem V=(A,A) has minimal period 1 != h*=2 (V-period gate fails)
[ok] [B] rem max-mean 856.67 + 22.5 > 750: Lemma M inapplicable
[ok] [B] rem rounded total on the good event = 200 != 1 (total gate fails)
[C] D = 1 R2-amb cell
[ok] [C] S primitive (minimal period L)
[ok] [C] T=V has minimal period h*=16
[ok] [C] fold at u*=0: bin7 [1,124,0,0], other bins [125,0,0,0]
[ok] [C] (P-M1): every bin margin >= 1
[ok] [C] exact folded total at u* = 1 (correct-output case)
[ok] [C] M_T(0)=1999, M_T(kappa)=1751 (kappa!=0): u*=0 unique
[ok] [C] Delta* = 248
[ok] [C] R2-amb: 248^2=61504 < (25/4)*2000*7=87500 <= (25/4)L lnL (lnL>=7)
[ok] [C] max-mean+eta > 3M/4: Lemma M inapplicable
[ok] [C] 16 | 2000, 16 < L, 16 <= H_max (16^2*(125/16)=2000<=L)
[ok] [C] n_dis strictly minimal at h=16: {1: 248, 2: 248, 4: 248, 5: 248, 8: 248, 10: 248, 16: 2}
[ok] [C] seed word V^125 folds to V at h*=16 (seed realisability)
[ok] [C] global f*=1 (some bin unanimous at some class): case (i) fails
[ok] [C] V minimal period = h* (V-period gate passes)
[ok] [C] top gate: E[top]/N - tilt - 2/5 >= 3M/4 in every bin (124 or 125)
[ok] [C] caps: one defect <= M/4=31.25
[ok] [C] rounded total on the good event = 1, unique certificate (c0,a)=(7,A)
[D] selection concentration at Delta*=248
[ok] [D] E = 188356/14605
[ok] [D] E >= 64/5 (188356*5 >= 64*14605)
[ok] [D] (10/27)^(4/5) <= 1/2: 32*10^4 <= 27^4
[ok] [D] tilt: M*(h*-1)*e^-E <= 125*Pbound <= 1/100
[ok] [D] variance: M/4+M^2*Pbound <= 13M/50=32.5
[E] Lemma R' budgets
[ok] [E] rem exponent (192/59)*20 >= 65
[ok] [E] D=1 exponent (192/59)*160 >= 520
[ok] [E] 128*(10/27)^520 <= 1/(8*331*10^8) for the D=1 cell
[ok] [E] 16*(10/27)^65 <= 1/(8*331*10^8) for the rem cell
[ok] [E] N/N* envelope: 16*(11/10)*1e8 = 1.76e9 <= 3e9
[F] corner-audit repairs
[ok] [F] Theorem E repaired: mu(u*)+M/100+sqrt(h*M/4) = 3095/6 < 750
[ok] [F] old max_kappa form fails on the tie cell: 950 > 750
[ok] [F] gamma/M = 203/3000
[ok] [F] Theorem-E budget base 659344/225 >= 59/2
[ok] [F] Theorem-E budget slope 329672/1125 >= 7/10
[ok] [F] Lemma M at gamma=10: 4435/6 < 740 (strict)
[ok] [F] old gamma=65/6 budget base 676/9 >= 59/2
[ok] [F] old gamma=65/6 budget slope 338/45 >= 7/10
[ok] [F] strict gamma=10 budget base 64 >= 59/2
[ok] [F] strict gamma=10 budget slope 32/5 >= 7/10
OK: all near-periodic remainder checks passed
```

The exact blocks are finite evidence for the displayed instances and
inequalities; the all-parameter statements are the arguments in
\S\S2-4.

## 8. Limitations and honest open list

* The class-invariant guard is a sufficient condition only; the `rem`
  decline does not close general R2-amb-narrow members, which have
  non-invariant folds.
* The $D=1$ cell is one realisable pair with a quantitative margin; it
  is not a truth class and does not establish (P-complete) for all
  $D=1$ R2-amb pairs. The $\Delta^*=0$ case remains open.
* The residual remainder is defined exactly but not shown empty or
  nonempty.
* Constants are explicit but crude ($C_0$ inherited); $L<2000$ is
  outside the branch; $h^*=16$ uses $16\le H_{\max}$ at equality of the
  rational bracket $\ln2000\le125/16$.
* No length selector, no $B>L$ statement, no milestone completion, no
  Lean, no manuscript change.

## 9. Ledger

* **Question.** On the near-periodic $B=L$ slice at exactly
  $\varepsilon=1/20$: (1) apply the corner audit's two one-line repairs
  (Theorem E's step through $\mathbf E\mu_{\rm sel}$; strict $\gamma$) and
  regenerate the recorded verifier output; (2) the `rem` high-fold
  remainder: a mixture-aware guard that declines it soundly at
  $N\le CN^*$, or a certified correct output, or a realisable wrong-output
  cell with an exact bound; (3) $D=1$ R2-amb existence and correct-output
  analysis; (4) restate Theorem D$''$ and exactly what remains of the
  near-periodic part of $X10'$ at $B=L$.
* **Result.** (1) Done: the repaired Theorem E chain is
  $\mathbf E g_{\rm sel}\le\mu_{u^*}+M/100+\sqrt{h^*M/4}$, Lemma M is
  used at $\gamma=10$ (strict), and the 41-line verifier transcript is
  recorded. (2) The `rem` cell is a sound decline by Lemma CI
  (class-invariant fold): (P-mean) exact, (P-var) $\le M/4$, good event
  $\ge1-\delta/C_0$, rounded total $200\ne1$, $V=(A,A)$ period $1\ne2$.
  (3) A realisable $D=1$ cell at $h^*=16$, $V=A^{15}C$, $S=V$ off one
  position, $T=V$: $\Delta^*=248$, R2-amb, Lemma M fails, and
  $E=188356/14605\ge64/5$ yields (P-mean)/(P-var); `out_q` outputs a
  rotation of $S$ with probability $\ge1-\delta/C_0$. (4) Theorem D$'''$
  has the six cases; the residual remainder is exactly
  R2-tie-amb-narrow$''\cup$R2-amb-narrow$''$; no (P-complete) truth class
  of $X10'$ is discharged.
* **Epistemic class.** Analytical research note with exact finite
  verification. Lemma CI, Lemma 4.1$''$, the cell analyses and the
  restated theorem are proved here; base branch, read law, gates,
  ceiling, Lemma R$'$, Lemmas 3.5/4.1$'$, Theorems A/C$'$/E/M (as
  repaired) and Theorem 3.1 are imported as marked; cell computations
  are verified finite.
* **Assumptions.** Exactly $\varepsilon=1/20$ symmetric substitution;
  primitive circular singleton-fibre truths; $h=B=L$ slice; $L\ge2000$;
  $u\ge3$; realised $h^*\in H_{\rm div}$; Definition P/V of composition3;
  sharp $B=L$ lower bound $10^{-8}L(u+\ln L)$ (imported); the standard
  toolbox of \S1.
* **Evidence.** Proofs in \S\S2-5; the exact cells `rem` and the $D=1$
  cell and all budgets in the verifier output (\S7); the regenerated
  corner transcript (\S2.3); the cited audited notes at their corrected
  statements.
* **Failed approaches.** Using Lemma N's stated max form for Theorem E
  (fails on the tie cell; repaired by applying its proof to
  $\mathbf E\mu_{\rm sel}$). Keeping $\gamma=65/6$ under Lemma M's strict
  hypothesis (equality). Hoping that a $D=1$ R2-amb cell is automatically
  correct (it is not: with $\Delta^*=0$ the mixture smears the defect and
  the rounded total is not $1$). Trying to find a wrong-output `rem` cell
  (the gates decline it; no wrong output exists there on the good event).
* **Recommended next packet.** (i) The residual remainder: a
  mixture-centre rounding argument for non-invariant folds with
  $\Delta^*$ small, or a certified wrong-output cell with a Cantelli
  lower bound at the audited $N$. (ii) $D=1$ with $\Delta^*=0$:
  existence and whether the branch can round to a wrong total $1$.
  (iii) Independent audit of this note (Lemma CI's use, the $D=1$ cell
  realisability, and the exact $E$/$P_0$ inequalities). (iv) (GUARD)/R4
  stays with the coupled-guard line; $X10'$ composition unchanged.
* **Branch and commit.** `research/506-s49-nprem-20261212`, based on
  `origin/optimal-noisy` at `e9922c3`; this note and
  `verify_506_near_periodic_remainder.py` are committed on it (see
  `git log` on the branch). Not merged.
