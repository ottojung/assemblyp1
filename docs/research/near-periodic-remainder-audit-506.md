# Independent audit of the near-periodic remainder note (#506 milestone 2, B = L slice, h = L)

Status: **independent audit**, session 49, 2026-12-12, branch
`research/506-s49-npraudit-20261212`, based on `origin/optimal-noisy`
(tip `d930849` at audit time; the worktree started at `e9922c3` and was
fast-forwarded to the newest tip before committing). The auditor wrote
neither the audited note nor its verifier. The audited packet is
`docs/research/near-periodic-remainder-506.md` together with
`docs/research/verify_506_near_periodic_remainder.py` at commit
`e82ed41` on `origin/research/506-s49-nprem-20261212`; the audited
branch was read only and not edited. This audit settles no milestone,
makes no Lean claim, supplies no estimator and proves no general lower
bound. Exactly $\varepsilon=1/20$; no manuscript change.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2; exactly $\varepsilon=1/20$ symmetric substitution;
primitive circular singleton own-length $L$-spectrum fibre truths of
unknown length $h\ge L\ge2$; branching allowed; $n$ iid uniform-start
oriented reads of common length $L$; the estimator gets neither $h$ nor
$B$; target $N_A\le C\,N^*(B,L,\delta)$ uniformly in $B\ge L$ and
$0<\delta\le1/8$; worst-case word-RAM $O(nL)$ for $n\ge1$, including
preprocessing and output). This audit stays on the $B=L$ branch
($h=L$) at exactly $\varepsilon=1/20$.

Sources read on `origin/optimal-noisy` before starting:
[near-periodic-marginal-506.md](near-periodic-marginal-506.md) with
[near-periodic-marginal-audit-506.md](near-periodic-marginal-audit-506.md);
[near-periodic-marginal-fix-506.md](near-periodic-marginal-fix-506.md)
with
[near-periodic-marginal-fix-audit-506.md](near-periodic-marginal-fix-audit-506.md)
($(\mathrm{P}\text{-}\Delta^*)$, $u^*$, Lemma R$'$, Lemma 4.1$'$,
Theorem C$'$, Theorem D$'$);
[near-periodic-decline-506.md](near-periodic-decline-506.md) with
[near-periodic-decline-audit-506.md](near-periodic-decline-audit-506.md)
(Theorem 3.1 under (H-GAP), $C_0=331\times10^8$);
[near-periodic-final-506.md](near-periodic-final-506.md) with
[near-periodic-final-audit-506.md](near-periodic-final-audit-506.md)
(`out_q` of \S4.1, Lemma 3.5, Theorem F front end);
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (Definitions
P/V, $X10'$, \S6.4);
[shared-verify-composition-506.md](shared-verify-composition-506.md)
with
[shared-verify-composition-audit-506.md](shared-verify-composition-audit-506.md)
($H_V$, Corollary 4.5);
[full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md)
($10^{-8}L(t+\ln L)\le N^*$).

The audited corner packet is not on `origin/optimal-noisy`; it was read
at `docs/research/near-periodic-corner-506.md` on
`origin/research/506-s49-npcorner-20261212` at `3369bd7`, and its audit
at `docs/research/near-periodic-corner-audit-506.md` on
`origin/research/506-s49-npcaudit-20261212` at `ba7ba4b`. They are cited
here by path and commit, not as local links.

Companion bounded verifier:
[`verify_506_near_periodic_remainder_audit.py`](verify_506_near_periodic_remainder_audit.py)
(standard library only; exact integer and `Fraction` arithmetic, no float
literals, no Monte Carlo). It was written from the definitions and the
audited note's displayed formulas; it imports neither the audited
verifier nor any other shipped verifier. Recorded output in \S6.

Labels: **proved** (written argument), **verified finite** (exact bounded
computation, evidence only), **recomputed** (independent exact
computation by this auditor), **imported** (proved in an accepted note),
**open**, **conjecture** (labelled, one-way).

## 0. Summary of verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Theorem E repaired through $\mathbf E\mu_{\rm sel}$ (Lemma N's Jensen/Cauchy-Schwarz); tie cell $3095/6<750$ | **PASS** (chain proved; arithmetic recomputed) |
| 2 | Lemma M at strict $\gamma=10$; Hoeffding budget re-closed | **PASS** (recomputed: $4435/6<740$; base $64$, slope $32/5$) |
| 3 | Regenerated corner verifier transcript ($41$ `[ok]` lines) | **PASS** (rerun at `3369bd7`, exact diff) |
| 4 | Lemma CI: class-invariant fold makes the selection mixture irrelevant; (P-mean) exact, (P-var) $\le M/4$ | **PASS** (proof checked; one implicit uniformity step supplied) |
| 5 | `rem` cell: sound decline at $N=\lceil16Ls\rceil\le3\cdot10^9N^*$ | **PASS** (recomputed) |
| 6 | $D=1$ R2-amb cell: realisable primitive singleton-fibre truth, $\Delta^*=248$ | **PASS** (recomputed) |
| 7 | Lemma 4.1$''$ with $E=188356/14605\ge64/5$ | **PASS** (recomputed) |
| 8 | Certified correct output with probability $\ge1-\delta/C_0$ | **PASS** (gates checked at their imported statements) |
| 9 | Theorem D$'''$: exhaustive split, exact residual remainder | **PASS** (partition checked) |
| 10 | No (P-complete) class claimed discharged | **PASS** (correct; interface unchanged) |
| 11 | Verifier exact; clean merge; no merge commits; trailers | **PASS** (one cosmetic float-literal note) |

Overall: **PASS; no FAIL of a claimed result.** The three minor
observations are (a) Lemma CI's proof asserts the conditional law given
the selected class without spelling out why the selection does not tilt
it (it does not: $u_i$ is uniform because the rotation is uniform on
$\mathbb Z_L$ and $h^*\mid L$); (b) the audited verifier's docstring says
"exact integer and `Fraction` arithmetic" but two Lemma-M comparisons use
the Python float literal `45/2` (both decisions are far from the
boundary); (c) the note's $D_{u^*}=0$ case is not mentioned in the
Theorem D$'''$ statement (it is impossible in (iii) and declines at the
total gate in (vi), so no incorrect claim results).

## 1. Corner-audit repairs

The corner audit at `ba7ba4b` reported three findings: an invalid
displayed step in Theorem E, a non-strict $\gamma=65/6$ in Lemma M, and a
recorded verifier block missing one line. The audited note applies the
two repairs and regenerates the transcript.

### 1.1 Theorem E through $\mathbf E\mu_{\rm sel}$: **PASS**

The repaired chain is
$$
\mathbf E g_{\rm sel}
=\mathbf E\mu_{\rm sel}+\mathbf E[g_{\rm sel}-\mu_{\rm sel}]
\le\mu_{u^*}+\frac{M}{100}
+\sqrt{\mathbf E(g_{\rm sel}-\mu_{\rm sel})^2}
\le\mu_{u^*}+\frac{M}{100}+\sqrt{\frac{h^*M}{4}} .
$$

Every step checks, with the audited note's imports at their audited
statements:

* $\mathbf E\mu_{\rm sel}\le\mu_{u^*}+M/100$: for every class
  $\mu_\kappa(c,a)=M/60+(14/15)n_{\kappa}\le M$, and Lemma 4.1$'$ gives
  $\Pr[\mathrm{sel}\ne u^*]\le(h^*-1)e^{-E}$ with
  $M(h^*-1)e^{-E}\le M/100$. (The premise $(\mathrm{P}\text{-}\Delta^*)$
  gives $\Delta^*>0$, hence a unique $u^*$, so $u^*$ is well defined.)
* $\mathbf E[g_{\rm sel}-\mu_{\rm sel}]
  \le\sqrt{\mathbf E(g_{\rm sel}-\mu_{\rm sel})^2}$ is
  Cauchy-Schwarz/Jensen; the expansion
  $(g_{\rm sel}-\mu_{\rm sel})^2
  =\sum_\kappa(g_\kappa-\mu_\kappa)^2\mathbf1_{\{\mathrm{sel}=\kappa\}}$
  gives the expectation $\le\sum_\kappa\mathrm{Var}(g_\kappa)$, and each
  fixed-class $g_\kappa$ is a sum of $M$ independent Bernoulli
  indicators, so the sum is $\le h^*M/4$.

This is precisely the first line of Lemma N's proof applied to
$\mu_{\rm sel}$ rather than $\max_\kappa\mu_\kappa$, so it repairs the
audited step without changing Theorem E's statement.

Tie cell ($L=2000$, $h^*=2$, $T=AC$, evens $A^{500}C^{500}$, odds all
$A$): recomputed $M_T=(500,1500)$, $u^*=1$, $\Delta^*=1000$ (and
$1000^2\ge25\cdot2000\cdot8/4$ using $\ln2000\le8$), bin $1$ tied
$A/C$. At $u^*=1$, $\mu_{u^*}(\mathrm{bin}\,1,A)=1450/3$, so the repaired
bound is $1450/3+10+45/2=3095/6<750$; under class $0$ the same bin is
unanimous $A$ with $\max_\kappa\mu_\kappa=950>750$. Both numbers are
recomputed in verifier [B]. The remaining Hoeffding arithmetic is
$\sqrt{h^*M/4}/M=\tfrac12\sqrt{h^{*2}/L}\le189/1000$,
$\gamma/M\ge203/3000$, and the budget base $659344/225\ge59/2$ with
$u$-slope $329672/1125\ge7/10$; it closes at $L=2000$ and is monotone in
$L$ (positive coefficient).

### 1.2 Lemma M at $\gamma=10$: **PASS**

At $h^*=2$, $M=1000$, the worst slot of `sym`/`tamb` has
$\max_\kappa\mu_\kappa=2150/3$, so
$\max_\kappa\mu_\kappa+\sqrt{h^*M/4}=2150/3+45/2=4435/6=750-65/6$:
the corner note's $\gamma=65/6$ is an equality, not a strict margin. At
$\gamma=10$ the gate needs $4435/6<740$, true ($4435<4440$), and the
Hoeffding exponent is
$2N\gamma^2/M^2\ge2\cdot16Ls\cdot100/10^6=Ls/312.5$, i.e. $6.4s$ at
$L=2000$. With $s\ge u+7$ the left side is at least $6.4(u+7)$, while
the right side $t\ln2+\ln C_0+\ln4\le(7/10)u+26+\ln4$ is below
$(7/10)u+27.4$; base $64\ge59/2$ at $u=3$ and slope $32/5\ge7/10$
close it. Recomputed in verifier [C]. The `sym`/`tamb` decline thus
stands at $N\le3\cdot10^9N^*$ (imported envelope).

### 1.3 Regenerated corner transcript: **PASS**

Running `python3 docs/research/verify_506_near_periodic_corner.py` in
the corner worktree at `3369bd7` exits $0$ and prints $41$ `[ok]` lines
plus `OK: all near-periodic corner checks passed`. An exact diff against
the transcript recorded in the audited note \S2.3 is empty: the block is
regenerated exactly, including the `[B] tamb f*=3/4, ...` line that the
corner note's own recorded block omitted. The two `[E]` lines at
$\gamma=65/6$ are numerically correct but non-strict, exactly as the
audited note says; \S1.2 above is the strict replacement.

## 2. Lemma CI and the `rem` cell

### 2.1 Lemma CI: **PASS**, with one implicit step supplied

The definition (fold profile class-invariant:
$n_{c,a}(\kappa)=n_{c,a}(0)$ for all $\kappa,c,a$) and the conclusions
((P-mean) exact, i.e. zero tilt; (P-var) $\mathrm{Var}(g_{c,a})\le M/4$;
then Lemma R$'$ with (P-M1)) are correct. The written proof's sentence
"by hypothesis this mean, and the whole conditional law, do not depend
on $\kappa$" needs one justification that is not displayed:

*For a consensus read, $u_i=r_i+s_i$ with $r_i$ uniform on
$\mathbb Z_L$ and $h^*\mid L$. For every noise realisation,
$\Pr[u_i=\kappa\mid\text{noise}]
=\#\{r:r+s_i\equiv\kappa\}/L=1/h^*$. Hence $u_i$ is uniform and
independent of the noise.*

Given $u_i=\kappa$, the read is therefore an unconditioned noisy copy of
$S$, and $g_{c,a}$ is the fixed-class sum of $M$ independent Bernoulli
variables with mean $M/60+(14/15)n_{c,a}(\kappa)$. Under class
invariance this mean is the same for all $\kappa$; the mixture mean is
$F_{c,a}/N$ exactly, and
$\mathrm{Var}(g)=\mathbf E[\mathrm{Var}(g\mid u)]
+\mathrm{Var}(\mathbf E[g\mid u])\le M/4+0$. With (P-M1), Lemma R$'$
applies. Verified finite on the `rem` fold in [D].

### 2.2 The `rem` cell: **PASS** (sound decline)

$L=2000$, $h^*=2$, $T=AC$, $S$ with even positions $A^{900}C^{100}$ and
odd positions $C^{100}A^{900}$. Recomputed in [D]: $S$ is primitive;
both classes have both bins $[900,100,0,0]$ (so the profile is
class-invariant); $M_T=(1000,1000)$, $u^*$ any, $\Delta^*=0$;
(P-M1) holds with margins $800$; $D_{u^*}=200\ge2$; $V^*=(A,A)$ has
minimal period $1\ne h^*=2$; and Lemma M is inapplicable
($2560/3+45/2>750$).

Lemma CI gives (P-mean) exact and (P-var) $\le250\le13M/50$. On Lemma
R$'$'s event $G$ (probability $\ge1-8h^*e^{-(192/59)sh^*}\ge
1-\delta/C_0$) the rounded total is $D_{u^*}=200$, so both the
$V$-period gate and the total gate fail; `out_q` declines. This is a
decline, not an output, so it is sound. At $N=\lceil16Ls\rceil$:
$N\le16Ls+1\le1.76\cdot10^9N^*+5000<3\cdot10^9N^*$ using
$s\le(11/10)(t+\ln L)$ ($t\ge3$, $\ln L\ge7$) and the imported
$N^*\ge10^{-8}L(t+\ln L)$; the $+5000$ term is
$1/(10^{-8}L(t+\ln L))\le5000$. The audited verifier checks only
$1.76\cdot10^9\le3\cdot10^9$, which is the same conclusion with a
margin of $1.24\cdot10^9$.

## 3. The $D=1$ R2-amb cell

### 3.1 The cell: **PASS** (recomputed)

$L=2000$, $h^*=16$, $M=125$, $V=A^{15}C$ (the $C$ in bin $7$), $T=V$,
$S=V^{125}$ with position $7$ changed $C\to A$. Verifier [E] recomputes:
$S$ has minimal period $L=2000$ (so it is primitive and in
$\mathcal C_{506}$); $V$ has minimal period $16$; the fold at $u^*=0$ is
bin $7=[1,124,0,0]$ and all other bins $[125,0,0,0]$; every margin is
$\ge1$ ((P-M1)); the exact total is $D_{u^*}=1$;
$M_T(0)=1999$, $M_T(\kappa)=1751$ for $\kappa\ne0$, so $u^*=0$ is unique
and $\Delta^*=248$; $248^2=61504<87500=(25/4)\cdot2000\cdot7
\le(25/4)L\ln L$ (R2-amb); $16\mid2000$, $16<L$, $16\le H_{\max}$
(via $\ln2000\le125/16$); $n_{\rm dis}(16)=2$ and $n_{\rm dis}(h)=248$
for $h\in\{1,2,4,5,8,10\}$; the seed word $V^{125}$ folds to $V$ at
$h^*=16$; the global top frequency is $1$ (case (i) fails); and Lemma M
is inapplicable ($125/60+14/15\cdot124+45/2>3M/4$).

The realisability is qualitative, in the accepted corner pattern: on
the all-clean selection tuple the single-lag inverse-channel value is
$Z_h=(900\,n_{\rm dis}(h)-87L)/784$, strictly increasing in
$n_{\rm dis}(h)$, so the front end selects $h^*=16$; all seed reads
equal $V^{125}$ (positive probability, one noisy rotation of $S$);
the medoid is $V$ with normalisation keeping $h^*=16$; the blocks are
independent, so the realised pair occurs with positive probability. I
checked the $Z_h$ formula from the single-lag definition
$Z_h(Y)=\sum_x\sum_{a\ne b}M_{\rm ch}(a,Y_x)M_{\rm ch}(b,Y_{x+h})$: on a
clean read the per-position contributions are $-87/784$ (agree) and
$813/784$ (disagree), and $\mathbf E Z_h=D_h=n_{\rm dis}(h)$. No constant
is claimed, and none is needed.

### 3.2 Lemma 4.1$''$ and the exact $E$: **PASS**

The lemma is Lemma 4.1$'$'s argument with the actual margin
$t_{\min}=(14/15)\Delta^*$ in one-sided Bernstein
$\Pr[\mathrm{diff}_s\le0]\le\exp(-t^2/(2(L+t/3)))$ (variance $\le L$,
exponent increasing in $t$). This is a valid derivation from the
imported score identity; it is a genuine strengthening of the audited
statement because no $(5/2)\sqrt{L\ln L}$ threshold is required.

At $\Delta^*=248$, $t_{\min}=3472/15$ and
$E=t_{\min}^2/(2(L+t_{\min}/3))=188356/14605\approx12.8968\ge64/5$
($188356\cdot5\ge64\cdot14605$, recomputed). With $e\ge27/10$ and
$(10/27)^{4/5}\le1/2$ (from $32\cdot10^4\le27^4$),
$e^{-E}\le(10/27)^{12}/2$. Hence
$M(h^*-1)e^{-E}\le125P_0\le1/100$ and
$M^2(h^*-1)e^{-E}\le125^2P_0\le125/100$ with
$P_0=\tfrac{15}{2}(10/27)^{12}$, giving (P-mean) and (P-var) with
$\mathrm{Var}\le M/4+M/100=13M/50$. Recomputed in [E].

### 3.3 Certified correct output: **PASS**

Lemma R$'$'s budget with $h^*=16$, $s\ge10$ is
$128(10/27)^{520}\le1/(8\cdot331\cdot10^8)$ (recomputed). On $G$:
$V=V^*=A^{15}C$ has minimal period $16=h^*$; every bin top is at least
$3/4$ (the $V$-letter means are $117.4067/125>3/4$ for bin $7$ and
higher elsewhere, after the $2/5$ deviation and $1/100$ tilt); the defect
cap is $1\le M/4$; and the rounded total is $D_{u^*}=1$ with the unique
nonzero entry $(7,A)$. Lemma 3.5 (imported) then identifies a rotation
of $S$. So `out_q` returns a rotation of $S$ with probability
$\ge1-\delta/C_0$ at $N=\lceil16Ls\rceil$ in $O(nL)$.

This is a statement about one realised pair, not a truth class. The
note says so; general $D=1$ R2-amb behaviour, in particular
$\Delta^*=0$, remains open. No (P-complete) claim is made.

## 4. Theorem D$'''$ and the exact residual remainder: **PASS**

The six cases are (i) imported Theorem 3.1 gap, (ii) $h^*=1$,
(iii) (P-M1) + QM, (iv) tie + $(\mathrm{P}\text{-}\Delta^*)$,
(v) Lemma M with strict $\gamma$, (vi) class-invariant + (P-M1). The
exhaustion argument is correct: for $h^*\ge2$ outside the union,
$(\mathrm{P}\text{-}\Delta^*)$ must fail, because if it held a tie would
give (iv) and (P-M1) would give (iii) (Lemma 4.1$'$ implies QM, as the
margin $t_{\min}=(7/3)\sqrt{L\ln L}$ gives $e^E\ge100L$). Then the
complement splits exactly into

* R2-tie-amb-narrow$''$: tied, $\neg$(i), $\neg(\mathrm{P}\text{-}\Delta^*)$,
  $\neg$(v) (here (P-M1), (iii), (iv) and (vi) all fail);
* R2-amb-narrow$''$: (P-M1), $\neg$(i),
  $\neg(\mathrm{P}\text{-}\Delta^*)$, $\neg$QM, $\neg$(v), not
  class-invariant (here (iii), (iv) and (vi) fail).

The finite boolean check [F] confirms the partition, disjointness, and
that the first class has (P-M1) failing while the second has it holding.
It is contained in the corner note's two narrow classes; the `rem` cell
is in (vi) and the $D=1$ cell in (iii), so neither named cell remains.
Whether the residual is empty is open. No $D_{u^*}=0$ clause is stated;
in (iii) $D=0$ is impossible (Theorem C$'$), and in (vi) the total gate
declines, so no unsound claim is hidden there.

No (P-complete) truth class of $X10'$ is discharged. This is correct:
all new results are decline-or-correct statements for realised pairs,
and (P-complete) is a per-truth statement. At $B=L$ the only composition
coverage remains $H_V\cup H^{\rm bal}_{ACAG}$ of
[shared-verify-composition-506.md](shared-verify-composition-506.md)
Corollary 4.5, and every other $X10'$ subclass is verified form OPEN in
[composition3-promise-506.md](composition3-promise-506.md) \S6.4.

## 5. Verifier, merge safety, attribution

* **Audited verifier: PASS.** `python3 verify_506_near_periodic_remainder.py`
  (from `e82ed41`) exits $0$ with $54$ `[ok]` lines plus `OK:`. An exact
  diff against the recorded block in the note \S7 is empty.
* **Corner transcript: PASS.** See \S1.3 ($41$ `[ok]` lines, exact).
* **Merge safety: PASS.** `git merge-tree --write-tree d930849 e82ed41`
  exits $0$ (tree `6a5d77f3`); `git log --merges d930849..e82ed41` is
  empty and the range is exactly the one commit `e82ed41` (parent
  `e9922c3`), touching only the two new `docs/research` files.
* **Attribution: PASS.** `e82ed41` has author and committer
  `Otto Jung <otto.jung@vauplace.com>`, a good EdDSA GPG signature from
  the configured key, and the trailer
  `Co-authored-by: SubQ Savant <subq@vauplace.com>`;
  `verify-otto-commit --repo ... e82ed41` returns
  `OK: SubQ Savant <subq@vauplace.com>`.
* **Minor:** the audited verifier's docstring claims exact
  integer/`Fraction` arithmetic, but `45 / 2` is a Python float in the
  two Lemma-M comparisons. Both margins are large
  ($856.67+22.5$ vs $750$; $117.8+22.5$ vs $93.75$), so no verdict
  changes; it is a documentation nit, not a mathematical defect.

## 6. Finite verifier

`python3 docs/research/verify_506_near_periodic_remainder_audit.py`
(standard library only; exact integer and `Fraction` arithmetic; no
Monte Carlo). Recorded output:

```
[A] toolbox
[ok] [A] ln2<=7/10
[ok] [A] ln2000<=125/16
[ok] [A] ln331<=6
[ok] [A] ln10<=12/5
[ok] [A] lnC0<=26 for C0=331*10^8
[ok] [A] ln7>=2
[ok] [A] 1/(2sqrt7)<189/1000
[ok] [A] eta_CS=45/2 covers sqrt(500)
[B] Theorem E tie cell
[ok] [B] tie primitive
[ok] [B] tie M_T=(500,1500), u*=1, Delta*=1000
[ok] [B] tie (P-Delta*) from ln2000<=8
[ok] [B] tie bin1 tied at u*=1
[ok] [B] repaired chain mu_sel+M/100+sqrt(h*M/4) <= 3095/6 < 750
[ok] [B] old max_kappa form fails on the tie cell: 950 > 750
[ok] [B] tie D(u*)=500 >= 2
[C] Lemma M strictness
[ok] [C] sym: worst max_kappa mu = 2150/3
[ok] [C] sym: 4435/6 < 750-10 (strict at gamma=10)
[ok] [C] sym: the old gamma=65/6 is equality
[ok] [C] tamb: worst max_kappa mu = 2150/3
[ok] [C] tamb: 4435/6 < 750-10 (strict at gamma=10)
[ok] [C] tamb: the old gamma=65/6 is equality
[ok] [C] strict budget base 64 >= 59/2
[ok] [C] strict budget slope 32/5 >= 7/10
[ok] [C] right side at u=3 is at most 59/2 (ln4<=2 ln2<=14/10)
[ok] [C] gamma/M = 203/3000
[D] rem cell
[ok] [D] rem primitive
[ok] [D] rem class0 both bins [900,100,0,0]
[ok] [D] rem fold profile class-invariant n_{c,a}(0)=n_{c,a}(1)
[ok] [D] rem M_T=(1000,1000), Delta*=0
[ok] [D] rem (P-M1), margins 800
[ok] [D] rem exact total at u* = 200 >= 2
[ok] [D] rem V=(A,A) has minimal period 1 != h*=2
[ok] [D] rem max-mean 2560/3 + 45/2 > 750: Lemma M inapplicable
[ok] [D] rem (P-var) M/4 <= 13M/50
[ok] [D] N/N* <= 1.76e9+5000 <= 3e9 at B=L
[E] D = 1 R2-amb cell
[ok] [E] S primitive (minimal period L)
[ok] [E] T=V minimal period h*=16
[ok] [E] fold at u*=0: bin7 [1,124,0,0], others [125,0,0,0]
[ok] [E] (P-M1): every margin >= 1
[ok] [E] exact total at u* = 1
[ok] [E] M_T(0)=1999, M_T(kappa!=0)=1751: u*=0 unique
[ok] [E] Delta* = 248
[ok] [E] R2-amb: 248^2=61504 < 87500=(25/4)L*7 <= (25/4)L lnL
[ok] [E] max-mean+eta > 3M/4: Lemma M inapplicable
[ok] [E] 16 | 2000, 16 < L, 16 <= H_max
[ok] [E] n_dis strictly minimal at h=16: {1: 248, 2: 248, 4: 248, 5: 248, 8: 248, 10: 248, 16: 2}
[ok] [E] seed word V^125 folds to V at h*=16
[ok] [E] global f*=1: case (i) fails
[ok] [E] E = 188356/14605
[ok] [E] E >= 64/5
[ok] [E] (10/27)^(4/5) <= 1/2
[ok] [E] M(h*-1)e^-E <= 125*P0 <= 1/100
[ok] [E] M/4 + M^2 P0 <= 13M/50 = 32.5
[ok] [E] Lemma R' budget 8h*e^{-(192/59)sh*} <= delta/C0
[ok] [E] rem Lemma R' budget
[F] Theorem D''' partition
[ok] [F] exhaustive split: complement = R2-tie-amb-narrow'' | R2-amb-narrow''
[ok] [F] the two residual classes are disjoint on every consistent assignment
[ok] [F] tie class has (P-M1) failing; amb class has (P-M1) holding
OK: all near-periodic remainder audit checks passed
```

The exact blocks are finite evidence for the displayed instances and
inequalities; the all-parameter statements are the arguments in the
audited note's \S\S2-5, as checked above.

## 7. Limitations

* This audit reads the audited note and verifier as text and recomputes
  the finite instances independently; it does not re-prove the imported
  notes (the $h=L$ read law, Lemma R$'$, Lemma 4.1$'$, Lemma 3.5,
  Theorem 3.1, the $N^*$ lower bound, the front end). Those are used at
  their audited statements.
* The finite checks are evidence for the displayed instances only; the
  all-parameter statements are the written arguments.
* The $B>L$ range, length selection, the residual remainder, general
  $D=1$ R2-amb behaviour with $\Delta^*=0$, and the (P-complete)/
  (P-sound) side of $X10'$ are outside or explicitly open in this
  packet. No milestone is completed.

## 8. Ledger

* **Question.** Independent audit of the near-periodic remainder note at
  `e82ed41`: the corner-audit repairs (Theorem E through
  $\mathbf E\mu_{\rm sel}$, Lemma M at strict $\gamma$, regenerated
  transcript); Lemma CI and the sound `rem` decline; the realisable
  $D=1$ R2-amb cell, Lemma 4.1$''$, the exact $E$ and the certified
  output; Theorem D$'''$, its exact residual remainder and the
  no-discharge claim; the verifier, merge safety and attribution.
* **Result.** Every claim-bearing item checked passes. Theorem E's
  repaired chain is valid and the tie-cell arithmetic is
  $3095/6<750$; Lemma M at $\gamma=10$ is strict with a closed budget;
  the corner transcript is exact ($41$ `[ok]`); Lemma CI is correct
  (with the uniformity of the selected class made explicit) and the
  `rem` cell declines soundly; the $D=1$ cell recomputes to
  $\Delta^*=248$, $E=188356/14605\ge64/5$ and a certified rotation;
  Theorem D$'''$'s split is exhaustive with exactly the two narrow
  residual classes; no (P-complete) class is claimed. The audited
  verifier matches its recorded output, the merge into the current tip
  is clean with one non-merge commit, and the commit follows AGENTS.md.
  Three minor non-mathematical observations are listed in \S0.
* **Epistemic class.** Independent audit: exact finite recomputation
  plus proof checking against imported audited statements. No new
  theorem, no estimator, no lower bound, no milestone completion.
* **Assumptions.** Exactly $\varepsilon=1/20$; $B=L$ ($h=L$); $L\ge2000$;
  $u\ge3$; realised $h^*\in H_{\rm div}$; the scope lock's read model
  and Definition P/V; the imported notes at their audited statements.
* **Evidence.** \S\S1-5 above; the exact verifier output in \S6; the
  reruns and diffs of the two audited verifiers; the merge-tree,
  `git log` and `verify-otto-commit` runs of \S5.
* **Failed approaches.** Trying to break Lemma CI by conditioning on the
  selected class: the tilt cancels because $u_i$ is uniform on
  $\mathbb Z_{h^*}$ when $r_i$ is uniform on $\mathbb Z_L$ and
  $h^*\mid L$. Trying to find a non-strict or non-closing budget at
  $\gamma=10$: the base and slope both close with room. Trying to make
  the corner transcript stale: it is exact at `3369bd7`. Looking for a
  gap in the $D=1$ cell's $E\ge64/5$: the exact fraction closes
  ($188356/14605$).
* **Recommended next packet.** (i) The residual remainder
  R2-amb-narrow$''$ with non-invariant folds: a mixture-centre rounding
  argument or a certified wrong-output exhibit. (ii) $D=1$ with
  $\Delta^*=0$: existence and whether rounding can produce a wrong
  total $1$. (iii) The (P-complete) clause for all primitive length-$L$
  truths and (P-sound) outside the near-periodic class, which remain the
  $X10'$ obligations. (iv) Integrate the repaired corner note and this
  audit into `optimal-noisy` once reviewed.
* **Branch and commit.** `research/506-s49-npraudit-20261212`, based on
  `origin/optimal-noisy` at `d930849`; this note and
  `verify_506_near_periodic_remainder_audit.py` are committed on it (see
  `git log -1` on the branch). Not merged.
