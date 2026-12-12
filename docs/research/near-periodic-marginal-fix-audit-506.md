# Independent audit of the near-periodic marginal fix note (#506, milestone 2, B = L slice, h = L)

Status: **independent audit**, session 49, 2026-12-12, branch
`research/506-s49-npfaudit-20261212`, based on `origin/optimal-noisy` at
`0921f1d`. The auditor wrote neither the audited note nor its verifiers.
The audited packet is `docs/research/near-periodic-marginal-fix-506.md`
together with `docs/research/verify_506_near_periodic_marginal_fix.py`
and the patched `docs/research/verify_506_near_periodic_marginal.py` at
commit `c95626a` of `origin/research/506-s49-npfix-20261212`; the audited
branch was not edited. This audit settles no milestone, makes no Lean
claim, supplies no estimator and proves no general lower bound. Exactly
$\varepsilon=1/20$; no manuscript change.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2; exactly $\varepsilon=1/20$ symmetric substitution;
primitive circular singleton own-length $L$-spectrum fibre truths of
unknown length $h\ge L\ge2$; branching allowed; $n$ iid uniform-start
oriented reads of common length $L$; the estimator gets neither $h$ nor
$B$; target $N_A\le C\,N^*(B,L,\delta)$ uniformly in $B\ge L$ and
$0<\delta\le1/8$; worst-case word-RAM $O(nL)$ for $n\ge1$, including
preprocessing and output). This audit stays on the $B=L$ branch ($h=L$)
at exactly $\varepsilon=1/20$.

Sources read on `origin/optimal-noisy` before starting:
[near-periodic-marginal-506.md](near-periodic-marginal-506.md) with
[near-periodic-marginal-audit-506.md](near-periodic-marginal-audit-506.md)
(the failures the fix note repairs: printed $(P\text{-}\Delta)$
unsatisfiable, Lemma 4.1's mean identity at the wrong class, Lemma R's
$G$ bound not available from (P-mean), Theorem D's tie hole and vacuous
(iii), the read-ceiling/$M\ge123$/MC1 repairs);
[near-periodic-decline-506.md](near-periodic-decline-506.md) with
[near-periodic-decline-audit-506.md](near-periodic-decline-audit-506.md)
(Theorem 3.1 under (H-GAP), $C_0=331\times10^8$, the open marginal band /
total $\ge2$ / R2 / R4 list);
[near-periodic-align-506.md](near-periodic-align-506.md) with
[near-periodic-align-audit-506.md](near-periodic-align-audit-506.md)
(Theorems 3.1, 4.1, Proposition 5.1, steps R1-R4, the pair-covariance
method, the read ceiling, the failed $V_c=V_c^*$ conditioning);
[near-periodic-open-pieces-506.md](near-periodic-open-pieces-506.md) with
[near-periodic-open-pieces-audit-506.md](near-periodic-open-pieces-audit-506.md)
(Lemma 3.1 expectation, repaired Lemma 3.2, exponent $49/450$);
[near-periodic-final-506.md](near-periodic-final-506.md) with
[near-periodic-final-audit-506.md](near-periodic-final-audit-506.md)
(the `out_q` specification of section 4.1 and Lemma 3.5);
[near-periodic-full-read-506.md](near-periodic-full-read-506.md) and
[near-periodic-repair-506.md](near-periodic-repair-506.md) with their
audits (the $h=L$ read law and the near-periodic class);
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (Definitions P/V,
$X10'$, Remark 3.3'').

Companion bounded verifier:
[`verify_506_near_periodic_marginal_fix_audit.py`](verify_506_near_periodic_marginal_fix_audit.py)
(standard library only; exact integer and `Fraction` arithmetic
throughout, no Monte Carlo). It was written from the definitions and the
audited note's displayed formulas; it imports neither the audited
verifier nor any other shipped verifier. Recorded output is in
section 7.

Labels: **proved** (written argument), **verified finite** (exact bounded
computation, evidence only), **recomputed** (independent exact
computation by this auditor), **imported** (proved in an accepted note),
**open**, **conjecture** (labelled, one-way).

## 0. Summary of verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | $(\mathrm{P}\text{-}\Delta^*)$ at $u^*=\arg\max M_T$; printed form; $M_1$; Lemma 4.1$'$; Theorem C$'$ | **PASS** (no repair needed; every constant re-derived) |
| 2 | Lemma R$'$ $G$-event via (P-var); variance chain; Bernstein exponent $(192/59)sh^*$; budget; $V$-slot; Theorem A | **PASS** (the displayed $12/59$ is the $M=1$ value; it is a valid lower bound for $M\ge1$) |
| 3 | Theorem D$'$ tie hole; (iii) non-vacuous; exact remainder R2-tie $\cup$ R2-amb | **PASS with a clarification** (the case split is now exhaustive; R2-tie itself stays open, as the note says) |
| 4 | (P-mean) refutation cell: realisability, Paley-Zygmund, pair covariances, point mass, LOO, tilt; branch declines | **PASS with a scope repair** (the refutation is valid; the cell is a flat-score **tie** cell that is globally gapped, so it is **not** in R2-amb as defined) |
| 5 | Minor repairs: ceiling, $M\ge118$, MC1; the verifiers | **PASS with one cosmetic repair** (the stated ceiling is valid; the claim "not $+2$" is not: $331Ls+2\sqrt L+2$ already holds) |
| 6 | Merge safety into the current `origin/optimal-noisy` tip; no merge commits | **PASS** |

Overall: **PASS with minor repairs; no FAIL.** The four findings of the
marginal audit (unsatisfiable printed margin, wrong selection class,
unproved $G$ exponent, incomplete Theorem D split) are all addressed;
the residual findings below are scope, tie-handling wording, and one
unnecessary loosening, not failures of the repaired claims.

## 1. Item 1: the realised-class margin and Theorem C$'$

### 1.1 The printed margin is unsatisfiable (proved)

The audited note's Proposition 2.1 is correct. For fixed $s\ne0$ the map
$\kappa\mapsto\kappa+s$ permutes $\mathbb Z_{h^*}$, so
$\sum_\kappa(M_T(\kappa)-M_T(\kappa+s))=0$; the minimum over $\kappa$ is
$\le0$, hence so is the minimum over $s$. Therefore
$\tilde\Delta\le0$ for every $h^*\ge2$, every $S$, every $T$, and the
printed $(P\text{-}\Delta)$ with RHS $(5/2)\sqrt{L\ln L}>0$ can never
hold. My verifier [1] checks the finite shadow exhaustively on
$h=2,\dots,5$, entries in $\{-2,\dots,2\}$ (maximum $0$).

On $M_1$ ($L=2000$, $h^*=2$, $S=(AC)^{1000}$ with $G$ at the $400$ even
positions $0,\dots,798$, $T=AC$) I recomputed: folds
$\mathrm{bin}_0=[600,0,400,0]$, $\mathrm{bin}_1=[0,1000,0,0]$ and their
swap at class $1$; $M_T=(1600,0)$; hence
$\tilde\Delta=\min(1600, -1600)=-1600$. **Both directions are checked**
($M_T(0)-M_T(1)=1600$ and $M_T(1)-M_T(0)=-1600$), so $M_1$ indeed does
**not** satisfy the printed premise. The repaired
$\Delta^*=\min_{s\ne0}(M_T(u^*)-M_T(u^*+s))=1600$ at $u^*=0$, and
$25\cdot2000\cdot8/4=100000\le2560000=1600^2$ with the imported
$\ln2000\le8$. $S$ is primitive (brute force over proper divisors), the
realised fold has $f^*=3/5$ ($1/2<3/5<3/4$), exact total $400\ge2$ and bin
margins $200,1000\ge1$.

### 1.2 $(\mathrm{P}\text{-}\Delta^*)$: data-checkable and P-sound-compatible

$\Delta^*(S,T,h^*)$ is defined from the exact words: all $M_T(\kappa)$
cost $O(h^*L)$ integer operations, and since $h^*\le H_{\max}$ this is
$O(L^{3/2})$ in the analysis. The comparison is
$\Delta^{*2}\ge(25/4)L\ln L$; the note says "using a rigorous rational
upper bracket for $\ln L$ (sufficient direction)". This is the correct
direction: to certify the premise it suffices to check
$\Delta^{*2}\ge(25/4)L\,U$ for some $U\ge\ln L$.

The premise is a property of the realised pair $(S,T)$ only, and assumes
no interface and no identity beyond the imported score expectation; it is
P-sound-compatible in the decline note's sense. Like (H-GAP), it is
checked by the analysis from the truth/reference, not by the estimator
from the reads. The definition is well posed: if the argmax is not unique
then some $s$ moves to another maximiser, so the minimum is exactly $0$
(and $\ge0$ because $u^*$ maximises); thus $\Delta^*>0$ implies a unique
$u^*$, and $(\mathrm{P}\text{-}\Delta^*)$ fires only in that case.

### 1.3 Lemma 4.1$'$ at the correct class, exact constants

The proof's mean identity is now at the realised class: in $r$-aligned
coordinates $\tilde Y_y=Y_{y+r}$,
$\mathbf E[\mathrm{diff}_s]=(14/15)(M_T(u^*)-M_T(u^*+s))$ for
$D_y=\mathbf 1[\tilde Y_y=T_{y+u^*}]-\mathbf 1[\tilde Y_y=T_{y+u^*+s}]$.
This matches the class convention $u=r+s$ and the imported score identity
$g_K(u)=L/60+(14/15)M_T(u)$, and it is independent of $r$. The step is
correct: per position
$K(S_y,T_{y+u^*})-K(S_y,T_{y+u^*+s})
=(14/15)(\mathbf 1[S_y=T_{y+u^*}]-\mathbf 1[S_y=T_{y+u^*+s}])$.

The union bound is right: $\{u_i\ne u^*\}\subseteq
\bigcup_{s\ne0}\{\mathrm{diff}_s\le0\}$ (a maximiser $u_i\ne u^*$ has
$\mathrm{Score}(u_i)\ge\mathrm{Score}(u^*)$ and the weak inequality covers
every tie-break). The $D_y$ are independent because the noise is
coordinatewise and $u^*$ is fixed, not data-selected; $|D_y|\le1$ gives
$V\le L$. The Bernstein exponent
$E=\frac{49}{9}\ln L/(2+\frac{14}{9}r_0)$ with
$r_0=\sqrt{\ln L/L}\le1/15$ (from $225\ln L\le L$; base $225\cdot8\le2000$)
is $\ge(6615/2556)\ln L$ exactly. The tilt chain
$e^E\ge100L\ge100M_{h^*}(h^*-1)$ uses
$(6615/2556-1)\cdot7\ge24/5$ ($4059\cdot35\ge24\cdot2556$), and
$M_{h^*}(h^*-1)=L(1-1/h^*)<L$. The variance chain is item 2. All constants
are re-derived in [1] and [2] of my verifier.

### 1.4 Theorem C$'$

The two-sided rounding is correct given Lemma R$'$: on $G$ the empirical
majority is strict, the rounded profile equals the fold counts (including
the $V$-slot), so the rounded total is $D_{u^*}$. $D_{u^*}=0$ is
impossible for primitive $S$ (it would make $S$ $h^*$-periodic with
$h^*<L$, or constant at $h^*=1$). If $D_{u^*}\ge2$ the total gate fails
(decline); if $D_{u^*}=1$ the top and cap gates pass and the $V$-period
gate either passes (correct output by Lemma 3.5) or declines. The budget
is item 2.

**Verdict: PASS.**

## 2. Item 2: Lemma R$'$, the variance repair, and Theorem A

### 2.1 The $G$ event from (P-var)

This is exactly the missing step identified by the marginal audit. The
note now states (P-var) explicitly and proves, in Lemma 4.1$'$, that it
holds under $(\mathrm{P}\text{-}\Delta^*)$:
$$
\mathrm{Var}(g)=\mathbf E\mathrm{Var}(g\mid r,u_i)+\mathrm{Var}(\mu(u_i))
\le M/4+M^2\Pr[u_i\ne u^*]
\le M/4+M/100=13M/50 .
$$
The first inequality is correct (given $(r,u_i)$ the $M$ bin indicators
are independent, so the conditional variance is $\le M/4$; $|\mu(u)-\mu(u^*)|\le M$).
The last step is correct: $M^2(h^*-1)e^{-E}=M\,[M(h^*-1)e^{-E}]\le M/100$
because $M(h^*-1)<L$ and $e^E\ge100L$.

### 2.2 Bernstein exponent and budget

With (P-var), the one-sided Bernstein exponent at $t=2N/5$ is
$$
\frac{(2N/5)^2}{2(N\cdot13M/50+(2N/5)/3)}
=\frac{12N}{39M+20}\ge\frac{12}{59}\frac NM=\frac{192}{59}sh^*
$$
(the last inequality is $39M+20\le59M$, true for $M\ge1$; here
$M\ge118$). The note displays $12/59$ as
$(4/25)/(2(13/50+2/15))$, which is the $M=1$ evaluation; as a lower bound
it is valid, and the true exponent is larger. The union is over $4h^*$
pairs and two tails, giving $8h^*e^{-(192/59)sh^*}$.

The budget $(192/59)sh^*\ge(7/10)u+26+\ln(8h^*)$ is re-closed with
$s\ge u+7$ and $\ln(8h^*)\le3+\ln h^*$: for $2\le h^*\le16$ the base is
$(3840/59)\ge339/10$ with slope $384/59\ge7/10$; for $h^*>16$,
$L\ge7{h^*}^2$ gives $s\ge u+2+2w$ ($w=\ln h^*\ge3$) and the base
$(192/59)\cdot17\cdot11=35904/59\ge341/10$ has slopes
$(192/59)h^*\ge7/10$ and $(384/59)h^*\ge1$. All are exact in [2].

### 2.3 The $V$-slot

On $G$, with $V_c=V_c^*$,
$X_{c,V^*}\le N[-(14/15)r_c+1/100+2/5]\le41N/100$, and
$\max(0,X_{c,V^*})/((14/15)N)\le(41/100)(15/14)=123/280<1/2$, so the
$V$-slot rounds to $0$ (which is the convention $r_{c,V_c}=0$). The
one-defect gap $14/15-41/50=17/150>0$ is exact. This is the audit's
Finding 1.1, now written in the statement, and it is correct.

### 2.4 Theorem A

At $h^*=1$ there is a single class, so (P-mean) holds exactly and
(P-var) holds with $\mathrm{Var}(g)\le M/4\le13M/50$ (independent
Bernoulli indicators). The tied-bin case is imported Theorem 3.1
((H-GAP-$1/4$) with the global/realised distinction vanishing at
$h^*=1$); the non-tied case is Lemma R$'$ with the $V$-slot line. The
Hoeffding budget $(128/25)s$ for the independent-indicator case is
$(128/25)\cdot10=51.2\ge31.1$ at $u=3$ with slope $5.12\ge0.7$. The
statement stands as audited.

**Verdict: PASS.**

## 3. Item 3: Theorem D$'$, the tie hole, non-vacuity, exact remainder

### 3.1 The tie cell is correct

$L=2000$, $h^*=2$, $T=AC$, evens $A^{500}C^{500}$, odds all $A$ (primitive,
recomputed). Folds: class $0$ gives $[[500,500,0,0],[1000,0,0,0]]$, class
$1$ swaps them; $M_T=(500,1500)$, $u^*=1$. At $u^*=1$ bin $1$ is tied
$500/500$; the global maximum over both classes is $M=1000$ in both bins.
Hence (P-M1) fails at $u^*$ and (H-GAP) fails for every bin (the gap term
$M(3/4-f^*-1/60)$ is negative at $f^*=1$), so neither (i) nor (iii$'$)
applies. The cell really is the previously unnamed corner.

### 3.2 (iii$'$) is non-vacuous

$M_1$ satisfies $(\mathrm{P}\text{-}\Delta^*)$ with $\Delta^*=1600$ and
(P-M1) with margins $200,1000$, but fails (H-GAP) since the global maximum
is $M$ (bin $0$ at class $1$ is unanimous $C$). So case (iii$'$) covers a
pair that case (i) does not: non-vacuous. Correct.

### 3.3 The remainder is exactly R2-tie $\cup$ R2-amb

For $h^*\ge2$ outside (i) and (iii$'$): if (P-M1) fails then some bin is
tied at $u^*$ (integer counts: $m_c<1$ means $n_{V^*}=\max_{a\ne V^*}n_a$),
which is R2-tie; if (P-M1) holds then $(\mathrm{P}\text{-}\Delta^*)$ must
fail, which is R2-amb. The two are disjoint and exhaustive. My verifier
checks the integer equivalence on all small folds ([3]).

Two clarifications:

* "Tie hole closed" means the **case split** is now exhaustive, not that
  rounding under a tied $V$ is solved. R2-tie remains open, and the note
  says so ("rounding under an empirical tied $V$ is not analysed"). That
  is an honest statement, not an overclaim.
* In Theorem D$'$, the clause "returns a rotation when $D_{u^*}=1$" is
  vacuous in case (i): $D_{u^*}=1$ forces some bin to have a letter count
  $M-1$ at $u^*$, so the global $f^*\ge(M-1)/M\ge3/4$ at $M\ge4$, while
  the imported gap condition $g>0$ needs $f^*<3/4-1/60=41/60$. Hence case
  (i) and $D_{u^*}=1$ cannot coexist, and the imported decline theorem
  (which only proves decline) is never asked to produce a correct output.
  This is worth stating in the note.

**Verdict: PASS with the clarification.**

## 4. Item 4: the (P-mean) refutation cell

### 4.1 The cell and its realisability

$L=2000$, $h^*=2$, $T=AC$, $S_{\rm amb}$ with evens $A^{500}C^{500}$ and
odds $A^{400}C^{400}G^{200}$. I recomputed: $S_{\rm amb}$ is primitive
(brute force over divisors); at $h=L$ primitivity gives the singleton
own-length $L$-spectrum fibre, so $S_{\rm amb}\in\mathcal C_{506}$;
$M_T=(900,900)$ is flat, $\Delta^*=0$; the folds are
$[[500,500,0,0],[400,400,200,0]]$ and its swap. The pair $(h^*,T)=(2,AC)$
is realisable with positive probability by an explicit tuple: all
selection reads equal $S_{\rm amb}$ (front-end statistic
$Z_h$ strictly minimal at $h=2$: $Z_2=-42375/196<-20625/98$ is the next
value; I recomputed all $Z_h$ for $h\in\{1,2,4,5,8,10,16\}$ from the final
note's formula), and all seed reads equal $(AC)^{1000}$ (fold $(A,C)$,
minimal period $2$). The claim is qualitative (positive probability), as
the note itself says; no constant lower bound is claimed or needed.

### 4.2 Paley-Zygmund, covariances, point mass, LOO, tilt

* Paley-Zygmund: $\sigma^2=900\cdot43/225+100/15=536/3$;
  $\mathbf E\Delta^4\le4\sigma^2+3\sigma^4=96480$; hence
  $\Pr[\Delta<-\sigma/2]\ge(9/32)\sigma^4/96480=67/720>9/100$.
  Correct ($\Delta$ is symmetric).
* Class term: $P(\mathrm{sel}_1)\ge\Pr[\Delta<0]\ge67/720$ and
  $\mu_1-\mu_0=(14/15)(400-500)=-280/3$, so the class term is
  $\le-469/54$. (Actually $\Pr[\Delta<0]=(1-\Pr[\Delta=0])/2\ge47/100$,
  so the note's constant is weaker than necessary, hence valid.)
* Pair covariances: my independent enumeration reproduces
  $0,551/36000,5017/108000,1883/108000,589/36000$ for the even pairs (sum
  $43/450$) and the negatives for the odd pairs. The expansion
  $\mathrm{Cov}(B_k,\mathbf 1[\Delta>0])
  =\sum_j\mathrm{Cov}_j\Pr[W_k=1-j]$ is correct, and the sign pattern
  gives the absolute bound $p_{\max}\sum_j|\mathrm{Cov}_j|$ for both
  events.
* Point mass: $\varphi_Z=p_0+2p_1\cos t+2p_2\cos2t\ge
  p_0-2p_1-2p_2=727/900>0$; $1-\varphi_Z\ge(58/900)(1-\cos t)$;
  $K_{999}=27571/450\ge61$, $K_\Delta=184/3\ge61$,
  $K_{\Delta_{-y}}=184/3\ge60$. The integral bound and the
  $\pi$ bracket give $p_{\max}\le181/3150\le3/50$. For the
  $\Delta_{-y}$ case ($K\ge60$, not $61$) the same conclusion holds:
  $\int_0^\infty e^{-24t^2}dt/\pi=1/(2\sqrt{24\pi})\le3/50$ because
  $625\le216\pi$ (with $\pi\ge25/8$); the audited verifier checks only
  the $K\ge61$ ingredients, so this case is a (harmless) verifier gap.
* Within-read LOO: for both events $\sum_d|\mathrm{inner}(d)|=60/3600$,
  so each G position contributes $\le(3/50)(60/3600)=1/1000$ and the
  $200$ positions contribute $\le1/5$. The identity
  $\mathrm{Cov}(\mathbf 1[Y_y=A],\mathbf 1\{\mathrm{sel}\})
  =\mathbf E_{\Delta_{-y}}[\mathrm{inner}(\Delta_{-y})]$ is exact
  **off $\{\Delta=0\}$**; on the tie event the tie-break may differ from
  the strict indicator, but that event is separately bounded by the
  Cauchy-Schwarz tie pieces, so the sum of bounds remains valid. The text
  should say "off the tie event".
* Tie pieces: $\mathrm{Var}(g_0)=575/18$, $\mathrm{Var}(g_1)=173/6$, and
  each times $3/50$ is $<9/4$, so each piece is $<3/2$. Correct.
* Total: $43/15+172/75+3/2+3/2+1/5=209/25$; tilt about centre $0$ is
  $\le-469/54+209/25=-439/1350$, and about centre $1$ is
  $\ge+439/1350$. Since $439/1350>1/100$, (P-mean) fails at $u^*$ for
  every tie-breaking rule and for both possible centres.

### 4.3 The branch declines on the cell

The top gate requires every bin top frequency $\ge3/4$. For bin $0$,
letter $A$: $\mathbf EC/N\le\mu_0+209/25=1450/3+209/25<492<750$; for
$G,T$: the mean is at most $\max(50/3,610/3)+\sqrt{173/6}<235<750$ by
Cauchy-Schwarz. The note's §8.4 states this with "$\exp(-2N(0.25)^2)$-order"
and "$\ll\delta/C_0$"; that is a sketch, not a union bound. I supply the
exact arithmetic: at $N\ge16\cdot2000\cdot10=320000$ and $M=1000$, the
Hoeffding exponent for the worst mean $492$ is
$2(258)^2\cdot320000/10^6=42599.04$ nats, and $e^{-42599}\le2^{-38}<\delta/C_0$
for $u=3$ (since $C_0<2^{35}$). So the top gate fails, hence the branch
declines, with probability at least $1-\delta/C_0$. Conclusion confirmed,
presentation repaired.

### 4.4 Scope: a refutation of the route, not of the branch; but not R2-amb

The note states the refutation is of the (P-mean) **premise** (the Lemma
R$'$ route), not of the branch, and that no wrong output is exhibited;
"branch behaviour in R2-amb stays open". That is the right scope.

However, the cell is **not in R2-amb as defined in §7**. At both
maximisers ($u^*=0$ and $u^*=1$) some bin is tied $500/500$, so (P-M1)
fails; and the global top frequency is $f^*=1/2$,
so the decline gap condition holds ($g=M(3/4-1/2-1/60)-O(\sqrt{M\ln h^*})
\approx233-49>0$): the cell is covered by case (i) of Theorem D$'$
(globally gapped), not by the R2-amb remainder. Indeed the decline note's
Theorem 3.1 already handles it. So the result-summary row "(P-mean) in
R2-amb: REFUTED" is inaccurate: what is refuted is (P-mean) as a general
premise, on a flat-score tie cell that lies outside the open remainder.
The refutation itself is unaffected, and the open status of R2-amb is
unaffected.

An independent Monte Carlo sanity check (not in the shipped verifier and
not used in any proof) gave $\Pr[\mathrm{class}\,1]\approx0.54$ and
per-read deviations $\approx-45.6$ about centre $0$ and $+47.7$ about
centre $1$, consistent with the exact signs and the (very lossy) proved
lower bound $439/1350$.

**Verdict: PASS with a scope repair** (the cell refutes (P-mean); it is a
flat-score tie cell covered by case (i), not an R2-amb cell).

## 5. Item 5: minor repairs and the verifiers

### 5.1 Read ceiling

Selection is $D'\lceil7000s\rceil\le314Ls+2\sqrt L$ for $L\ge2000$
($14000\sqrt L\le314L$ iff $L\ge(14000/314)^2\approx1988.4$), seeds
$\lceil s\rceil\le s+1$, consensus $\lceil16Ls\rceil\le16Ls+1$, so the
total is at most $330Ls+2\sqrt L+s+2$, which is $\le331Ls+2\sqrt L+s+2$.
The stated ceiling is therefore valid. But the parenthetical "(not $+2$)"
is not established: since $s\le Ls$, one also has
$330Ls+s+2\le331Ls+2$, i.e. the older $331Ls+2\sqrt L+2$ is already a valid
bound. The new form is a valid but unnecessary loosening; the guard
$331Ls+2\sqrt L+s+2\le350Ls$ holds ($2\sqrt L+s+2\le19Ls$ at $L=2000,s=10$
is $102\le380000$, and $19Ls-s-2$ increases in $s$).

### 5.2 $M\ge118$ and MC1

$M=L/h^*\ge\sqrt{L\ln L}\ge\sqrt{14000}>118$ ($118^2=13924<14000$;
$\ln L\ge7$), and $118\cdot60>403$ covers the top gate and $1\le M/4$ the
caps. Correct; the old $M\ge123$ was unproved and is now dropped.

MC1 now tests the folding class: $u=r+s$ and the event $u\ne0$, i.e.
`(r + score_best(...)) % h != 0`. At $h=2$, $s\equiv-r\equiv r$, so the old
event $s\ne r$ was automatic; the new event is the meaningful one. Correct.

### 5.3 The verifiers

`verify_506_near_periodic_marginal_fix.py` and the patched
`verify_506_near_periodic_marginal.py` both run and pass (I replayed both
from the audited commit, and again on the merged tree). Both now compute
**both directions** of the printed minimum: the inner value
$M_T(u^*)-M_T(u^*+s)=1600$ and the opposite direction $-1600$, and the
minimum $-1600$; the repaired premise is checked against $1600^2$ with the
ln bracket. The exact blocks are exact (`Fraction`/integer); the MC blocks
are labelled corroboration only and are unused in the proofs.

**Verdict: PASS with the cosmetic ceiling repair.**

## 6. Item 6: merge safety

`c95626a` is a single signed commit (key `1BEDDF96D7B1BA2B`, matching
`user.signingkey`; trust uncertified locally) whose parent is `acea661`,
an ancestor of the current `origin/optimal-noisy` tip `0921f1d`.
`git log --merges --oneline origin/optimal-noisy..c95626a` is empty (no
merge commits), and the commit touches only
`docs/research/near-periodic-marginal-fix-506.md`,
`docs/research/verify_506_near_periodic_marginal_fix.py` and
`docs/research/verify_506_near_periodic_marginal.py`.
`git merge-tree --write-tree origin/optimal-noisy c95626a` exits $0$ with
no conflicts. On the merged tree, `python3 scripts/check-research-docs.py`
passes and both audited verifiers pass.

**Verdict: PASS.**

## 7. Finite verifier

`python3 docs/research/verify_506_near_periodic_marginal_fix_audit.py`
(standard library only; exact `Fraction`/integer arithmetic, no Monte
Carlo; imports nothing from the audited scripts). Recorded output:

```
[ok] [A] e >= 27/10 (5-term partial sum): 163/60 >= 27/10
[ok] [A] ln2 <= 7/10: 27^7 >= 2^10 10^7
[ok] [A] ln7 >= 2: 7.29 >= 7
[ok] [A] ln17 >= 3: 19.683 >= 17
[ok] [A] ln8 <= 3: 19.683 >= 8
[ok] [A] ln136 <= 5: 143.4 >= 136
[ok] [A] ln331 <= 6: 387.4 >= 331
[ok] [A] ln10 <= 12/5: e^12 >= 10^5
[ok] [A] ln2000 <= 8: e^8 >= 2000
[ok] [A] ln C0 <= 26 for C0=331*10^8: 6 + 96/5 = 25.2 <= 26
[ok] [A] C0 < 2^35: 3.31e10 < 3.44e10
[ok] [A] pi brackets consistent: 25/8 < 63/20
[ok] [A] ln2000 <= 77/10 (sharper, used only for H_div membership): (27/10)^7.7 >= 2000
[ok] [1] permutation obstruction h=2: max over arrays (entries -2..2) = 0 <= 0
[ok] [1] permutation obstruction h=3: max over arrays (entries -2..2) = 0 <= 0
[ok] [1] permutation obstruction h=4: max over arrays (entries -2..2) = 0 <= 0
[ok] [1] permutation obstruction h=5: max over arrays (entries -2..2) = 0 <= 0
[ok] [1] hence printed (P-Delta) never holds for h*>=2: (5/2)sqrt(L lnL) > 0 >= printed tilde-Delta
[ok] [1] M1 primitive: brute force over proper divisors
[ok] [1] M1 folds both classes: class0=[[600, 0, 400, 0], [0, 1000, 0, 0]] class1=[[0, 1000, 0, 0], [600, 0, 400, 0]]
[ok] [1] M1 M_T=(1600,0): [1600, 0]
[ok] [1] M1 printed margin -1600, BOTH directions: min(1600-0,0-1600)=-1600
[ok] [1] M1 repaired Delta*=1600 at u*=0, premise holds: 25*2000*8/4=100000 <= 2560000
[ok] [1] M1 realised fold f*=3/5, total 400, margins >= 1: f*=3/5 marginal, D_u*=400 >= 2, bin margins 200/1000
[ok] [1] M1 fails (H-GAP): global max = M: bin0 at class1 unanimous C
[ok] [1] t_min=(14/15)(5/2)=7/3: exact
[ok] [1] E/lnL = (49/9)/(2+14/135) = 6615/2556: exact
[ok] [1] r0<=1/15 from 225 lnL <= L: base; L/225-lnL increasing
[ok] [1] e^E >= 100L: (6615/2556-1)*7 >= ln100: 4059/2556*7 >= 24/5
[ok] [2] Bernstein coefficient (4/25)/(2(13/50+2/15)) = 12/59: exact
[ok] [2] 12/59 * 16 = 192/59: N/M >= 16sh*
[ok] [2] exponent lower bound at M>=118: 12N/(39M+20) >= (12/59)(N/M): M>=118 gives 39M+20 <= 59M
[ok] [2] V-slot: 41/100 < 7/15 and 123/280 < 1/2: 615 < 700
[ok] [2] majority gap 14/15-41/50 = 17/150 > 0: 140-123=17
[ok] [2] variance chain M^2(h*-1)e^-E <= M/100 under e^E>=100L: M^2(h-1)/(100L) = M(h-1)/(100h) <= M/100
[ok] [2] ThmC' budget, h* in [2,16]: base and slope: 3840/59 >= 339/10; slope 384/59 >= 7/10
[ok] [2] ThmC' budget, h*>16: base and slopes: 35904/59 >= 341/10
[ok] [2] ThmA independent-indicator budget (128/25): 51.2 >= 31.1; slope 5.12 >= 0.7
[ok] [2] ThmA h*=1 (P-var) from independent Bernoulli: Var<=M/4<=13M/50
[ok] [3] tie cell primitive: even A^500C^500, odd A
[ok] [3] tie cell folds and M_T=(500,1500), u*=1: M_T=[500, 1500]
[ok] [3] bin1 tied at u*=1; global max = M in both bins: (P-M1) fails at u*, (H-GAP) fails for every bin
[ok] [3] tie cell not covered by (i): global f*=1, gap term negative: M(3/4-f*-1/60) < 0, so g < 0
[ok] [3] M1 makes (iii') non-vacuous: (P-Delta*)+(P-M1) but not (H-GAP): M1 as above
[ok] [3] remainder split R2-tie / R2-amb is exhaustive and disjoint: m_c<1 <=> n_{V*}=max_{a!=V*} n_a (exhaustive small folds); else P-M1
[ok] [3] (H-GAP gap) and D_u*=1 incompatible at M>=118: a total-1 bin has a letter count M-1, so f* >= (M-1)/M >= 3/4 > 41/60, but g>0 needs f* < 3/4-1/60
[ok] [4] amb cell primitive: even A^500C^500, odd A^400C^400G^200
[ok] [4] amb cell M_T=(900,900), Delta*=0; mu(0)-mu(1)=280/3: M_T=[900, 900]
[ok] [4] amb cell is tied at both maximisers: not R2-amb as defined: (P-M1) fails at u*=0 and u*=1
[ok] [4] amb cell is globally gapped: f*=1/2, g>0 (case (i) applies): M(3/4-f*-1/60)=550/3; (3/2)sqrt(1000*ln8/2) < 59 since 3375 < 3481
[ok] [4] even pair law exact: Cov_j>=0, sum|Cov_j|=43/450
[ok] [4] odd pair law exact: Cov_j<=0, sum|Cov_j|=43/450
[ok] [4] Paley-Zygmund: sigma^2=536/3, E4<=96480, Pr[Delta<-sigma/2]>=67/720: (9/32)sigma^4/E4=67/720 > 9/100
[ok] [4] class term (280/3)(67/720)=469/54 > 17/2: 469/54 = 8.685 > 8.5
[ok] [4] P(sel_1) >= 67/720 is implied by the trivial bound 47/100: 67/720 < 47/100
[ok] [4] phi_Z >= 0 exactly: p0-2p1-2p2 = 727/900 > 0
[ok] [4] 1-phi_Z >= (58/900)(1-cos t): 2p1=58/900
[ok] [4] K999 = 27571/450 >= 61: 899 Z-pairs + 100 neutral pairs
[ok] [4] K_Delta = 184/3 >= 61: 1000 pairs
[ok] [4] K_{Delta-y} = 184/3 >= 60: 999 pairs + single
[ok] [4] cos1 <= 13/24 and 11/24 >= 2/5: alternating series; 55 >= 48
[ok] [4] integral bound sqrt: 63*625 <= 81*488: 63/488 <= 81/625
[ok] [4] tail (10/27)^24 < 1/1000: e>=27/10
[ok] [4] pmax <= 3/50: (20/63)(9/50+1/1000) = 181/3150 <= 3/50: 9050 <= 9450
[ok] [4] hence Pr[Delta=0] <= 3/50: point mass at 0
[ok] [4] the K>=60 case also gives pmax<=3/50: 625 <= 216*pi: with pi>=25/8
[ok] [4] LOO inner values (lt): sum|inner| = 60/3600: values={-1: '1/3600', 0: '59/3600'}
[ok] [4] LOO inner values (gt): sum|inner| = 60/3600: values={0: '-1/3600', 1: '-59/3600'}
[ok] [4] neutral part per position (3/50)(60/3600)=1/1000; total 200/1000=1/5: exact
[ok] [4] Var0=575/18, Var1=173/6; CS tie bounds sqrt(Var*pmax) < 3/2: 575*3*4=6900<8100; 173*12=2076<2700
[ok] [4] total noise 43/15+172/75+3/2+3/2+1/5 = 209/25: exact
[ok] [4] per-read |tilt| >= 469/54-209/25 = 439/1350 > 1/100 at both centres: both centres by A<->C symmetry
[ok] [5] H_div exactly {1,2,4,5,8,10,16} in range: h<=sqrt(L/lnL) for the list; 20 > H_max from lnL>=7
[ok] [4] realisability: clean-read Z_h strictly minimal at h=2: Z_2=-42375/196; next=-20625/98
[ok] [4] realisability: seed (AC)^1000 folds to (A,C) of minimal period 2: template (A,C), minimal period 2
[ok] [4] E C[0][A]/N <= mu0+209/25 < 492 < 750: 491.69 < 492
[ok] [4] G-count mean bound max(muG)+2sqrt(Var1) < 235: 203.33+2sqrt(28.83) < 235 (Cauchy-Schwarz per selected class)
[ok] [4] top-gate Hoeffding exponent >= 42599 nats at N>=320000: 1065024/25
[ok] [4] exp(-42599) <= 2^-38 < delta/C0 (u=3, C0<2^35): e^5 >= 2^7 and 42599 >= 5*6, so e^42599 >= 2^38
[ok] [5] M >= 118: 118^2 <= 14000 <= 2000*7: 13924 <= 14000
[ok] [5] top gate at M=118: 118*60 > 403: M/5-14/15 > 41/100
[ok] [5] caps at M=118: 1 <= M/4: exact
[ok] [5] selection 14000 sqrt(L) <= 314 L at L=2000: 314Ls+2sqrtL
[ok] [5] ceiling 330Ls+2sqrtL+s+2 <= 331Ls+2sqrtL+s+2: s <= Ls at L=2000,s=10; hence 331Ls+2sqrtL+2 also holds
[ok] [5] guard: 2sqrtL+s+2 <= 19Ls at L=2000,s=10: 102 <= 380000; 19Ls-s-2 increasing in s
[ok] [5] MC1 folding class u=r+s: at h=2, s=-r=r is automatic, u=r+s=2r=0: old event s!=r carried no information
OK: all near-periodic marginal fix audit checks passed
```

The exact blocks are finite evidence for the displayed identities and
inequalities; the all-parameter statements are the arguments in
sections 1-4.

## 8. Limitations

* I did not re-prove the imported base branch, the `out_q` gates, the
  read law, the sharp lower bound or the composition interface; I checked
  their uses and the constants that the fix note touches.
* The §8 refutation is a conditional statement about the realised pair
  $(h^*,T)=(2,AC)$; its realisability is qualitative (positive
  probability), not a constant lower bound, and the note says so.
* The top-gate decline on the §8 cell is supplied here by an exact
  Hoeffding bound; the note's §8.4 is a sketch.
* Theorem D$'$ inherits the known extreme-confidence range
  $s\le16L-3$ of Theorem B (final note remainder item 4). The fix note
  does not restate it; it is unchanged by this packet and remains part of
  the branch's open range.
* I did not attempt to resolve R2-tie, R2-amb, $(\mathrm{GUARD})$/R4 or
  $X10'$; none of them is claimed solved by the fix note.

## 9. Ledger

* **Question.** Adversarially audit the near-periodic marginal fix note
  (#506 milestone 2, $B=L$ slice, $h=L$) at `c95626a`: the realised-class
  margin $(\mathrm{P}\text{-}\Delta^*)$, the printed $(P\text{-}\Delta)$
  obstruction and $M_1$; Lemma 4.1$'$ and Theorem C$'$; Lemma R$'$'s
  $G$-event under (P-var), the $(192/59)$ Bernstein exponent, the budget
  and the $V$-slot; Theorem A; the tie hole, non-vacuity and exact
  remainder of Theorem D$'$; the (P-mean) refutation cell; the minor
  repairs and the verifiers; and merge safety.
* **Result.** All six items pass. No mathematical failure was found in
  the repaired claims. Findings: (i) the §8 cell refutes (P-mean) but is a
  flat-score **tie** cell that is globally gapped, hence not in R2-amb as
  defined (the "R2-amb refuted" row is a scope overstatement); (ii) the
  ceiling repair is valid but the claim "not $+2$" is not, since
  $331Ls+2\sqrt L+2$ already follows from $s\le Ls$; (iii) §8.4's decline
  is a sketch (repaired here by an exact Hoeffding exponent $\ge42599$);
  (iv) the LOO identity is exact off the tie event, and the
  $\Delta_{-y}$ point-mass case only has $K\ge60$ (the $3/50$ bound still
  holds); (v) Theorem D$'$'s $D_{u^*}=1$ clause is vacuous in case (i),
  which should be stated.
* **Epistemic class.** Independent audit of an analytical research note:
  re-derived proofs, exact finite arithmetic, quantifier and constant
  reconciliation. No Lean, no estimator, no lower bound, no milestone.
* **Assumptions.** The #506 benchmark and scope lock; exactly
  $\varepsilon=1/20$; primitive circular truth; $h=B=L$ for the audited
  claims; $L\ge2000$; $u\ge3$; realised $h^*\in H_{\rm div}$;
  Definition P with Definition V; the audited sources at their corrected
  statements, including the sharp $B=L$ lower bound.
* **Evidence.** The audited note and its two verifiers at `c95626a`; the
  context notes and audits listed in the header; the re-derivations in
  sections 1-5; the independent verifier output in section 7; the merge
  test in section 6.
* **Failed approaches.** Reading the printed
  $(P\text{-}\Delta)$ as a realised-class condition (it is permutation
  obstructed); treating the $NM$ indicators as independent under
  data-selected shifts (they are coupled within a read; (P-var) is the
  honest repair); checking only one direction of the printed minimum (the
  other direction is negative on $M_1$); the old MC1 event $s\ne r$ (it is
  automatic at $h=2$; the folding class $u=r+s$ is the meaningful event);
  placing the flat-score refutation cell in R2-amb (it is covered by case
  (i)).
* **Recommended next packet.** (i) R2-tie: rounding under an empirical
  tied $V$ (the explicit tie cell is the base instance). (ii) R2-amb at a
  cell with a unique majority at $u^*$ and $(i)$ failing, where (P-mean)
  is still open. (iii) The branch-level quotient/$\mathrm{GUARD}$ and
  $X10'$ remain with their own lines. (iv) If desired, tighten the read
  ceiling back to $331Ls+2\sqrt L+2$ and add the $K\ge60$ point-mass
  instance to the audited verifier.
* **Branch and commit.** `research/506-s49-npfaudit-20261212`, based on
  `origin/optimal-noisy` at `0921f1d`; this note and
  `verify_506_near_periodic_marginal_fix_audit.py` are committed on it
  (see `git log -1` on the branch). Not merged.
