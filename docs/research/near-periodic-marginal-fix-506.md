# Near-periodic marginal note, repaired: realised-class score margin, variance-corrected rounding concentration, closed tie hole, and a certified (P-mean) refutation cell in the ambiguous corner (#506, milestone 2, B = L slice, h = L)

Status: **audited PASS (near-periodic-marginal-fix-audit-506.md, 7e34ab6): the section 8 cell refutes (P-mean) but is a tie cell covered by case (i), not in R2-amb; R2-tie and R2-amb stay open. Repair note, supersedes the statements of
`near-periodic-marginal-506.md` (which is not edited; its status line
already records the audit verdict).** Session 49, 2026-12-12, branch
`research/506-s49-npfix-20261212`, base `origin/optimal-noisy` at
`acea661`. No Lean, no merge, no manuscript or slide change. This note
works only on the $B=L$ branch ($h=L$) at exactly $\varepsilon=1/20$.
It does not solve milestone 2, does not discharge $X10'$, and claims no
general lower bound.

**Headline results.** (1) **Theorem A stands** (the audit's PASS), with
the one-line $V$-slot repair in Lemma R(iii) now written out.
(2) **The printed $(P\text{-}\Delta)$ is replaced by the realised-class
margin $(\mathrm{P}\text{-}\Delta^*)$** at $u^*=\arg\max_\kappa M_T(\kappa)$;
Lemma 4.1 is re-proved at the correct class, and **Theorem C is
re-proved** (decline-or-correct under $(\mathrm{P}\text{-}\Delta^*)$ +
(P-M1) at $u^*$). On $M_1$ the printed margin is $-1600$ (both
directions checked) and the repaired margin is $1600$: the premise now
holds exactly where the original verifier was silently checking it.
(3) **Lemma R's $G$ event is re-proved under concentration**: (P-mean)
alone gives only the $N/M^2$ exponent; with the variance premise
(P-var) $\mathrm{Var}(g)\le 13M/50$ (supplied by
$(\mathrm{P}\text{-}\Delta^*)$ via
$\mathrm{Var}(g)\le M/4+M^2\Pr[u\ne u^*]$) Bernstein gives the exponent
$(192/59)sh^*$, which still closes the $\delta/C_0$ budget.
(4) **Theorem D's tie hole is closed**: an explicit primitive tie cell
(tied at the realised class, unanimous at another) is verified, case
(iii) is restated non-vacuously, and the exact remaining corner is
named R2-tie $\cup$ R2-amb. (5) **The ambiguous corner is attacked and
the LOO/martingale route is refuted as a proof of (P-mean)**: an
explicit realisable cell ($L=2000$, $h^*=2$, $T=AC$, $\Delta^*=0$) has
per-read mean tilt $\ge439/1350$ in absolute value (both centres),
proved by exact pair covariances, a Paley–Zygmund lower bound on the
selection sign, a Fourier point-mass bound, and leave-one-out inside
the read; hence **no proof of (P-mean) for small score margins at
$h^*\ge2$ exists in general** — the premise itself is false there. On
that cell the branch still declines (top gate), so the branch-level
question in R2-amb remains open; no wrong output is exhibited.
(6) Minor repairs: read ceiling $331Ls+2\sqrt L+s+2$; $M\ge118$
suffices; MC1 tests the folding class $u=r+s$ (the old event was
automatic at $h=2$). The original verifier is patched accordingly
(both directions of every printed minimum); a new verifier accompanies
this note.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2; exactly $\varepsilon=1/20$ symmetric substitution;
primitive circular singleton own-length $L$-spectrum fibre truths of
unknown length $h\ge L\ge2$; branching allowed; $n$ iid uniform-start
oriented reads of common length $L$; the estimator gets neither $h$ nor
$B$; target $N_A\le C N^\*(B,L,\delta)$ uniformly in $B\ge L$,
$0<\delta\le1/8$; worst-case word-RAM $O(nL)$ for $n\ge1$ including
preprocessing and output).

Sources read and used, at their audited statements:
[near-periodic-marginal-506.md](near-periodic-marginal-506.md) with
[near-periodic-marginal-audit-506.md](near-periodic-marginal-audit-506.md)
(the audited packet under repair; Theorem A PASS, Theorem C / Lemma R /
Lemma 4.1 FAIL as printed, Theorem D PASS with repairs);
[near-periodic-decline-506.md](near-periodic-decline-506.md) with
[near-periodic-decline-audit-506.md](near-periodic-decline-audit-506.md)
(Theorem 3.1 under (H-GAP); $C_0=331\times10^8$);
[near-periodic-align-506.md](near-periodic-align-506.md) with
[near-periodic-align-audit-506.md](near-periodic-align-audit-506.md)
(Theorems 3.1, 4.1 — the pair-covariance method reused in \S8;
Proposition 5.1; steps R1–R4);
[near-periodic-open-pieces-506.md](near-periodic-open-pieces-506.md) with
[near-periodic-open-pieces-audit-506.md](near-periodic-open-pieces-audit-506.md)
(Lemma 3.1 expectation $g_K$, repaired Lemma 3.2, exponent $49/450$);
[near-periodic-final-506.md](near-periodic-final-506.md) with
[near-periodic-final-audit-506.md](near-periodic-final-audit-506.md)
(the `out_q` specification of \S4.1 and Lemma 3.5);
[near-periodic-full-read-506.md](near-periodic-full-read-506.md)
($h=L$ full-rotation read law);
[near-periodic-repair-506.md](near-periodic-repair-506.md);
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (Definitions P/V,
$X10'$, Remark 3.3'');
[full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md)
($10^{-8}L(t+\ln L)\le N^\*(L,L,\delta)\le15000L(t+\ln L)$).

Companion bounded verifiers:
[`verify_506_near_periodic_marginal_fix.py`](verify_506_near_periodic_marginal_fix.py)
(new; standard library only; exact integer and `Fraction` arithmetic
except the block labelled MC) and the patched
[`verify_506_near_periodic_marginal.py`](verify_506_near_periodic_marginal.py)
(both-directions, $M\ge118$, $(192/59)$ budget, MC1 folding class).
Recorded outputs in \S9.

Labels: **proved** (written argument), **verified finite** (exact bounded
computation, evidence only), **MC** (fixed-seed Monte Carlo, labelled
corroboration only), **imported** (proved in an accepted note),
**open**, **conjecture** (labelled, one-way).

## 0. Result summary

| Item | Verdict |
|---|---|
| Printed $(P\text{-}\Delta)$ unsatisfiable for $h^*\ge2$; on $M_1$ value $-1600$ | **proved** (\S2.1, verifier [B][C]) |
| Repaired $(\mathrm{P}\text{-}\Delta^*)$ at $u^*$: data-checkable, P-sound-compatible | **proved** (\S2.2) |
| Lemma R$'$: (P-mean)+(P-var) $\Rightarrow$ rounding on $G$, $\Pr[G^c]\le8h^*e^{-(192/59)sh^*}$ | **proved** (\S3) |
| Lemma 4.1$'$: correct-class identity; $(\mathrm{P}\text{-}\Delta^*)$ discharges (P-mean) and (P-var) | **proved** (\S4) |
| Theorem A ($h^*=1$ unconditional) | **stands** (audit PASS + $V$-slot line, \S5) |
| Theorem C$'$: $(\mathrm{P}\text{-}\Delta^*)$+(P-M1) $\Rightarrow$ decline-or-correct; $M_1$ rechecked | **proved** (\S6) |
| Theorem D$'$ without (H-GAP); tie hole closed; exact R2 = R2-tie $\cup$ R2-amb | **proved conditional + honest open list** (\S7) |
| (P-mean) in R2-amb: LOO/martingale proof | **REFUTED on an explicit realisable cell** (\S8; branch still declines there) |
| Minor: ceiling $331Ls+2\sqrt L+s+2$; $M\ge118$; MC1 folding class | **applied** (\S1.3, \S9) |

## 1. Setting and imports

Throughout $\varepsilon=1/20$, $K(a,a)=19/20$, $K(a,b)=1/60$ ($a\ne b$),
letters ordered $A<C<G<T$ for tie-breaking, $t=\log_2(1/\delta)$,
$u=\lceil\max(3,t)\rceil$, $s=u+\ln L$,
$H_{\max}=\sqrt{L/\ln L}$, $H_{\rm div}=\{h:h\mid L,\ h<L,\
h\le H_{\max}\}$ with $D'=|H_{\rm div}|\le2\sqrt L$, $M_h=L/h$.
The truth slice is $h=B=L$: $S$ primitive circular of length $L$, so
every read is a full noisy rotation of $S$: $Y_x=S_{x-R}$, $R$ uniform
latent, then the channel $K$ coordinatewise (imported read law). In
$r$-aligned coordinates $\tilde Y_y=Y_{y+r}$ the law given $r$ is
$r$-independent with clean word $S$ (imported). A read aligned to a
reference $T\in\Sigma^{h^*}$ by shift $s$ has class $u=r+s\in\mathbb Z_{h^*}$;
for shift class $\kappa$ the folded counts are
$n_{c,a}(\kappa)=\#\{j:S_{c-\kappa+jh^*}=a\}$, and
$\mathbf E\,\mathrm{score}(\kappa)=g_K(\kappa)=\frac{L}{60}+\frac{14}{15}M_T(\kappa)$
with $M_T(\kappa)=\#\{y:S_y=T_{y+\kappa}\}$ (imported open-pieces
Lemma 3.1). For a fixed class $\kappa$ and pair $(c,a)$ the per-read
aligned count $g$ satisfies
$\mathbf E[g\mid\kappa]=M_{h^*}/60+(14/15)n_{c,a}(\kappa)$, since
$K(S_y,a)=19/20$ if $S_y=a$ and $1/60$ otherwise.

Standard toolbox (imported, used without re-proof): $1-x\le e^{-x}$;
Hoeffding for sums of independent bounded variables; one-sided
Bernstein $\Pr[\sum D-\mathbf E\le-t]\le\exp(-t^2/(2(V+t/3)))$;
$e^x\ge1+x$; $e\ge163/60$ (5-term partial sum, exact), hence
$e\ge27/10$; $\ln2\le7/10$; $\ln L\ge7$ for $L\ge2000$ (imported);
$\ln2000\le8$ ($e^8\ge2000$ via $(27/10)^8$, exact);
$\ln7\ge2$, $\ln17\ge3$, $\ln8\le3$, $\ln136\le5$,
$\ln331\le6$, $\ln10\le12/5$ (all exact via $e\ge27/10$);
hence $\ln C_0\le26$ for $C_0=331\times10^8$. Also used in \S8 only:
Paley–Zygmund, Cauchy–Schwarz, Fourier inversion on $\mathbf Z$ for
the point-mass bound (standard; cf. the align note \S4), the Gaussian
integral $\int_0^\infty e^{-ct^2}dt=\sqrt{\pi/c}/2$ (standard
calculus), and the standard brackets $25/8\le\pi\le63/20$. All
numerical instances are checked exactly in the verifier.

### 1.1 (H-GAP) (imported definition, global form)

**Definition (H-GAP-$\gamma$) (imported decline note \S1.3).** At
realised $h^*$ with a distinguished bin $c$,
$\max_{\kappa\in\mathbb Z_{h^*}}\max_{a}n_{c,a}(\kappa)\le(3/4-\gamma)M_{h^*}$.
The maximum is over **all** shift classes $\kappa$, not only the
realised one; the decline note's $f^*$ is this global maximum
frequency. Imported decline Theorem 3.1 applies when, for some bin
$c$, with $f^*_c$ the global top frequency,
$g:=M(3/4-f^*_c-1/60)-\frac32\sqrt{M\ln(4h^*)/2}>0$ (in particular
whenever $f^*_c\le1/2$, via the uniform bracket
$\ln(4h)/(2M)\le423/23800$ there).

### 1.2 The `out_q` decline gates (imported spec) and tie-breaks

`out_q` (final note \S4.1, audited PASS): if $L<2000$ or
$n<\lceil CLs\rceil$ decline. Else Theorem-F block (selection reads),
then disjoint seed and consensus blocks ($K=\lceil s\rceil$ seeds,
$N=\lceil16Ls\rceil$ consensus) folded at the realised $h^*$;
decline (fixed word, no certificate) unless **all** hold: $h^*$
defined; $V$ of minimal period exactly $h^*$; every bin top frequency
$\ge3/4$; every class defect cap $\le M_{h^*}/4$; rounded total $==1$.
Per-letter rounded estimates (final note \S3.1):
$\hat r_{c,a}=\mathrm{round}(\max(0,X_{c,a})/((14/15)N))$ with
$X_{c,a}=C[c][a]-NM_{h^*}K(V_c,a)$.
All blocks are disjoint (imported). Work is worst-case $O(nL)$
(imported, audited). **Tie-breaks.** Every statement below holds
**for every tie-breaking rule** (the misalignment bound uses weak
score inequalities; the majority conclusion is strict on the good
event; rounding never lands on a half-integer on the good event; the
medoid is quantified over).

### 1.3 Minor repairs applied throughout (audit \S6)

* **Read ceiling.** Selection $D'\lceil7000s\rceil\le314Ls+2\sqrt L$,
  seeds $\lceil s\rceil\le s+1$, consensus $\lceil16Ls\rceil\le16Ls+1$:
  total $\le331Ls+2\sqrt L+s+2$ (not $+2$). The guard range
  $n\ge350Ls$ covers it ($2\sqrt L+s+2\le19Ls$ for $L\ge2000$,
  $s\ge10$: $2\sqrt L\le90$ at $L=2000$ with $\sqrt{2000}<45$, and
  $19Ls$ grows; verifier [E]).
* **$M\ge118$.** $M_{h^*}=L/h^*\ge\sqrt{L\ln L}\ge\sqrt{14000}>118$
  ($118^2=13924\le14000$). This suffices for the top gate
  ($M/5-14/15>41/100\iff M>403/60$; $118\cdot60=7080>403$) and caps
  ($1\le M/4$). The old "$M\ge123$" is dropped.
* **MC1** tests the folding class $u=r+s$ (corrected event; \S9).

### 1.4 Realised parameters, the (DECLINE) target, and the exact total

Fix the outcome of the selection and seed blocks; write $h^*$ for the
realised divisor and $T$ for the realised reference. Say a realised
$q=(h^*,T)$ is *wrong* if the exact fold of $S$ at $h^*$ in the
realised class $u^*$ (defined in \S2.2) has folded total
$D_{u^*}:=\sum_{c}(M_{h^*}-\max_an_{c,a}(u^*))\ge2$ (any output with
total $1$ would then not be a rotation of $S$; total $1$ determines
$[S]$ by imported Lemma 3.5). $D_\kappa=0$ is impossible for primitive
$S$ for every $\kappa$ ($D_\kappa=0$ means $S$ is $h^*$-periodic with
$h^*<L$, hence imprimitive; at $h^*=1$ it means $S$ constant, also
imprimitive since $L\ge2$).

**Target (DECLINE-or-correct).** For every wrong realised $q$ in the
proved range, $\Pr[\text{`out\_q` declines}\mid h^\*,T]\ge1-\delta/C_0$;
for $D_{u^*}=1$ in the proved range, `out_q` returns a rotation of $S$
with probability $\ge1-\delta/C_0$ (else declines). Consensus size $N$
inside the corrected ceiling $331Ls+2\sqrt L+s+2$ (imported), in
$O(nL)$ word-RAM time (imported; nothing added).

The extra hypotheses beyond the scope lock are exact-word properties
of $(S,h^\*,T)$ ($(\mathrm{P}\text{-}\Delta^*)$ of \S2.2, (P-M1) of \S3)
plus block-disjointness (architectural, true by the imported spec).
Both are **P-sound-compatible** in the decline note's sense: they
assume no unproved interface and (after the repair of \S2) no false
identity. They are checkable in the analysis from the exact words
$(S,T)$ in $O(h^*L)$ exact integer operations (with a rational bracket
for $\ln L$ when comparing against $(5/2)\sqrt{L\ln L}$); the estimator
does not check them from the reads — as with (H-GAP), they are
premises on the realised pair, which is exactly the conditional form
of Theorem D$'$.

## 2. The repaired score margin

### 2.1 The printed definition is unsatisfiable (proved)

The audited note defined
$\tilde\Delta(S,T,h^*):=\min_\kappa\min_{s\ne0}(M_T(\kappa)-M_T(\kappa+s))$
and $(P\text{-}\Delta)$: $\tilde\Delta\ge(5/2)\sqrt{L\ln L}$.

**Proposition 2.1 (proved).** For every $h^*\ge2$, every $S$ and every
$T$, $\tilde\Delta(S,T,h^*)\le0$. Hence $(P\text{-}\Delta)$ never holds
for $h^*\ge2$.

*Proof.* Fix $s\ne0$. The map $\kappa\mapsto\kappa+s$ permutes
$\mathbb Z_{h^*}$, so
$\sum_\kappa(M_T(\kappa)-M_T(\kappa+s))=0$; the minimum over $\kappa$
is $\le0$, and the minimum over $s$ is $\le0$. $\square$

On $M_1$ (\S6) the printed value is $\min(1600-0,\,0-1600)=-1600$
(verifier [C], both directions). The fix is to take the margin at the
realised alignment class only.

### 2.2 The realised-class margin $(\mathrm{P}\text{-}\Delta^*)$ (new, exact-word)

**Definition ($\Delta^*$, $u^*$).** For realised $(h^*,T)$ let
$M_T(\kappa)=\#\{y:S_y=T_{y+\kappa}\}$, $\kappa\in\mathbb Z_{h^*}$, and
$u^*:=\arg\max_\kappa M_T(\kappa)$ (any maximiser if tied). Set
$$
\Delta^*(S,T,h^*):=\min_{s\ne0}\bigl(M_T(u^*)-M_T(u^*+s)\bigr).
$$
If the argmax is not unique then $\Delta^*=0$ (some $s$ moves to a
second maximiser), so $\Delta^*>0$ implies a unique $u^*$ and the
definition is unambiguous exactly when the premise below fires.
$u^*$ is the class the score maximisation concentrates on: for every
read, $\mathbf E[\mathrm{score}(s)]=g_K(r+s)=L/60+(14/15)M_T(r+s)$
(imported Lemma 3.1), independent of $r$; the selected class
$u_i=r_i+s_i$ is the empirical maximiser of these $h^*$ scores.

**Premise $(\mathrm{P}\text{-}\Delta^*)$:**
$\Delta^*(S,T,h^*)\ge(5/2)\sqrt{L\ln L}$.

*Data-checkable.* From the exact words $(S,T)$: compute all $M_T(\kappa)$
in $O(h^*L)$ integer operations, read off $u^*$ and $\Delta^*$ (integers),
and compare $\Delta^{*2}\ge(25/4)L\ln L$ using a rigorous rational
upper bracket for $\ln L$ (sufficient direction) — decidable in the
analysis. *P-sound-compatible.* It is a property of the realised pair
$(S,T)$ only; it assumes no interface and no identity beyond the
imported score expectation. Unlike the printed form it is not
permutation-obstructed: $u^*$ is fixed before the minimum over $s$.

## 3. Rounding core lemma, repaired (proved)

**Lemma R$'$ (proved).** Fix realised $(h^*,T)$, $h^*\in H_{\rm div}$.
Let $u^*$ be as in \S2.2, $F_{c,a}=N\bigl(M_{h^*}/60+(14/15)n_{c,a}(u^*)\bigr)$
the fixed-class-$u^*$ means, $V^*$ the true folded majority at $u^*$
(A-first), $n_{c,a}=n_{c,a}(u^*)$, $m_c$ the bin-$c$ majority margin at
$u^*$. Suppose

* (P-mean) $\max_{c,a}|\mathbf E[C[c][a]]-F_{c,a}|\le N/100$;
* (P-var) $\max_{c,a}\mathrm{Var}(g_{c,a})\le13M_{h^*}/50$, where
  $g_{c,a}$ is one read's aligned bin-$c$ count of $a$ under its
  selected shift;
* (P-M1) $m_c\ge1$ for every bin $c$ (unique majority at $u^*$).

Let $G=\{\max_{c,a}|C[c][a]-\mathbf E[C[c][a]]|\le2N/5\}$. Then
$$
\Pr[G]\ge1-8h^*\exp\!\left(-\tfrac{192}{59}sh^*\right),
$$
and on $G$: (i) the empirical majority $V=V^*$ in every bin (unique,
so every tie-break agrees); (ii) with $X$ centred at $V$,
$\hat r_{c,a}=n_{c,a}$ for all $(c,a\ne V_c)$ **and**
$\hat r_{c,V_c}=0$; (iii) the rounded total equals $D_{u^*}$.

*Proof.* Leave-block-out (imported decline-note skeleton): given the
selection/seed blocks, the $N$ consensus reads are iid, $T$ is fixed,
and $C[c][a]=\sum_{i=1}^Ng_{c,a}(Y_i)$ with $Y_i$ independent and
$g_{c,a}\in[0,M_{h^*}]$. **The $NM_{h^*}$ indicators are not
independent under data-selected shifts** (within a read they are
coupled by the selected shift); the honest concentration is Bernstein
per pair under (P-var):
$\Pr[|C-\mathbf EC|\ge2N/5]\le2\exp\bigl(-(2N/5)^2/(2(N\cdot13M/50+M(2N/5)/3))\bigr)
=2\exp(-(12/59)(N/M_{h^*}))$ (exact: $(4/25)/(2(13/50+2/15))=12/59$,
verifier [D]), and $N/M_{h^*}=16sh^*$ since $M_{h^*}=L/h^*$; union over
$4h^*$ pairs and two tails gives the displayed bound. For (i):
$F_{V^*_c}-F_a=(14/15)N\,m_c$ exactly (per-position $K$-difference
$\pm14/15$; $a\ne V^*_c$ settles the case distinction of the repaired
Lemma 3.2 — here it is just
$\mathbf E[g\mid u^*]=M/60+(14/15)n_{c,a}(u^*)$ for **all** $a$, so the
difference is $(14/15)(n_{V^*}-n_a)$), so on $G$ the empirical gap is
$\ge N(14/15-1/50-4/5)=17N/150>0$ (exact: $140-3-120=17>0$), strict in
every bin. For (ii): on $G$, $V=V^*$ so $X=X^*$, and
$|X_{c,a}-(14/15)Nn_{c,a}|\le N/100+2N/5=41N/100<(7/15)N$
(exact: $41\cdot15=615<700=7\cdot100$), strictly less than half the
one-defect signal; hence
$|X_{c,a}/((14/15)N)-n_{c,a}|<1/2$ strictly, never on a rounding
boundary, so $\hat r_{c,a}=n_{c,a}$ for $a\ne V_c$. For the $V$-slot
(the audit's one-line repair, now explicit):
$X_{c,V^*}=C_{c,V^*}-NMK(V^*,V^*)$ and
$F_{c,V^*}-NMK(V^*,V^*)=N[M/60+(14/15)(M-r_c)-19M/20]=-(14/15)Nr_c$ with
$r_c=M-n_{c,V^*}$, so on $G$,
$X_{c,V^*}\le N[-(14/15)r_c+41/100]\le41N/100<7N/15$ and
$\max(0,X_{c,V^*})/((14/15)N)\le(41/100)/(14/15)=123/280<1/2$;
hence $\hat r_{c,V_c}=0$. (iii) sums (ii) including the $V$-slot. $\square$

Remark. (P-mean) alone does **not** imply the $G$ bound (it constrains
only $\mathbf E\mu(u_i)$, not its spread; the elementary bound from
(P-mean) alone is the $N/M^2$ Hoeffding exponent). (P-var) is the
missing premise, supplied in \S4 under $(\mathrm{P}\text{-}\Delta^*)$ and
at $h^*=1$ here: at $h^*=1$, $g$ is a sum of $M$ independent Bernoulli
variables, $\mathrm{Var}(g)\le M/4\le13M/50$.

## 4. Selection concentration at the correct class (proved)

**Lemma 4.1$'$ (proved).** Fix realised $(h^*,T)$ satisfying
$(\mathrm{P}\text{-}\Delta^*)$ with margin $\Delta^*$, and let $u^*$ be
its (then unique) maximising class. For each consensus read let $u_i$
be its selected class (any tie-break). Then
$\Pr[u_i\ne u^*]\le(h^*-1)e^{-E}$ with $E\ge(6615/2556)\ln L$, and
consequently (P-mean) holds with tilt $\le N/100$ **and** (P-var) holds
with $\mathrm{Var}(g_{c,a})\le13M_{h^*}/50$ for every $(c,a)$.

*Proof.* Work in $r$-aligned coordinates $\tilde Y_y=Y_{y+r}$ (law given
$r$ is $r$-independent, clean word $S$). The class-$u$ score is
$\mathrm{Score}(u)=\sum_y\mathbf1[\tilde Y_y=T_{y+u}]$, and the selected
class $u_i$ is its empirical maximiser (any tie-break). For $s\ne0$ let
$\mathrm{diff}_s=\mathrm{Score}(u^*)-\mathrm{Score}(u^*+s)
=\sum_yD_y^{(s)}$ with $D_y^{(s)}\in\{-1,0,1\}$ independent. By the
imported score identity (the mean is independent of $r$ in these
coordinates),
$\mathbf E[\mathrm{diff}_s]=(14/15)\bigl(M_T(u^*)-M_T(u^*+s)\bigr)
\ge(14/15)\Delta^*=:t_{\min}$.
(This is the corrected class: the audited text wrote the identity at
$\kappa=-r$ instead of at the alignment class $u^*$; in $r$-aligned
coordinates $\mathbf E[\mathrm{score}(s)-\mathrm{score}(0)]
=(14/15)(M_T(s)-M_T(0))$ with $s$ a class displacement, independent
of $r$.) Now $\{u_i\ne u^*\}\subseteq\bigcup_{s\ne0}\{\mathrm{diff}_s\le0\}$
(weak inequality covers every tie-break), each
$\mathrm{Var}(D_y^{(s)})\le1$ so $V\le L$, and one-sided Bernstein gives
$\Pr[\mathrm{diff}_s\le0]\le\exp(-t^2/(2(L+t/3)))$ with
$t\ge t_{\min}$; the exponent increases in $t$, so the minimum is at
$t_{\min}=(7/3)\sqrt{L\ln L}$. With $r_0=\sqrt{\ln L/L}\le1/15$ (from
$225\ln L\le L$: base $225\cdot8\le2000$ with $\ln2000\le8$; $L/225-\ln L$
increases for $L>225$; verifier [D]),
$E=t_{\min}^2/(2(L+t_{\min}/3))=(49/9)\ln L/(2+(14/9)r_0)
\ge(6615/2556)\ln L$ (exact fraction). Constants are unchanged from the
audited note and exact (verifier [D]).

*Tilt.* Couple the selected count $g_{u_i}(Y)$ to the fixed-class count
$g_{u^*}(Y)$: $|g_{u_i}(Y)-g_{u^*}(Y)|\le M_{h^*}$ pointwise and
$\mathbf E g_{u^*}(Y)=\mu(u^*)$, so per read
$|\mathbf E g_{\rm sel}-\mu(u^*)|\le M_{h^*}\Pr[u_i\ne u^*]$, and over
$N$ reads the tilt is $\le NM_{h^*}(h^*-1)e^{-E}\le N/100$, since
$e^E\ge100L\ge100M_{h^*}(h^*-1)$ ($(6615/2556-1)\ln L\ge\ln100$ as
$4059\cdot35\ge24\cdot2556$, exact, with $\ln L\ge7$ imported and
$\ln100\le24/5$; verifier [D]) and $M_{h^*}(h^*-1)=L(1-1/h^*)<L$.

*Variance.* Condition on $(r,s)$ (equivalently $(r,u_i)$): given
$(r,u_i)$ the $M_{h^*}$ bin indicators are independent, so
$\mathrm{Var}(g\mid r,u_i)\le M_{h^*}/4$, and
$\mathbf E[g\mid r,u_i]=\mu(u_i)\in[0,M_{h^*}]$. Total variance:
$\mathrm{Var}(g)=\mathbf E[\mathrm{Var}(g\mid r,u_i)]
+\mathrm{Var}(\mu(u_i))\le M_{h^*}/4+\mathbf E[(\mu(u_i)-\mu(u^*))^2]
\le M_{h^*}/4+M_{h^*}^2\Pr[u_i\ne u^*]
\le M_{h^*}/4+M_{h^*}^2(h^*-1)e^{-E}\le M_{h^*}/4+M_{h^*}/100
=13M_{h^*}/50$, using $M_{h^*}^2(h^*-1)e^{-E}
=M_{h^*}\cdot[M_{h^*}(h^*-1)e^{-E}]\le M_{h^*}/100$. $\square$

## 5. Theorem A: single-shift closure (stands, with the $V$-slot line)

**Theorem A (proved; audit PASS, unchanged in substance).** At realised
$h^*=1$, for every primitive $S$ and every realised $T$ (any fold:
tied, marginal, or high-frequency; $D\in\{0,1,\ge2\}$ with $D=0$
impossible), `out_q` declines if $D\ge2$ and returns a rotation of $S$
if $D=1$, with probability at least $1-\delta/C_0$ at consensus size
$N=\lceil16Ls\rceil$ (inside the corrected ceiling
$331Ls+2\sqrt L+s+2$) in the inherited $O(nL)$ work.

*Proof.* As audited: single shift, tilt identically $0$, tied bin
$\Rightarrow$ imported decline Theorem 3.1 (global $f^*=M/2$ at
$h^*=1$ satisfies (H-GAP-$1/4$) — at $h^*=1$ there is only one class,
so the global/realised distinction vanishes); else Lemma R$'$ applies
((P-var) holds with $\le M/4$; the sharper independent-indicator
Hoeffding exponent $(128/25)s$ is available and gives the audited
budget $(128/25)(u+7)\ge(7/10)u+26+3$, verifier [D]). The $V$-slot line
of Lemma R$'$ (iii) is now part of the statement. Gate analysis as
audited, with $M\ge118$ (\S1.3) in place of the old $M\ge123$. $\square$

Theorem A closes the marginal band and the high-frequency total $\ge2$
case completely at $h^*=1$, with no gap hypothesis and no selection
analysis.

## 6. Theorem C$'$: score-margin two-sided rounding (proved) and $M_1$ rechecked

**Theorem C$'$ (proved).** Fix realised $(h^*,T)$ with $h^*\ge2$ ($h^*=1$
is Theorem A) satisfying $(\mathrm{P}\text{-}\Delta^*)$ and (P-M1) at
$u^*$. Then Lemma R$'$ applies (Lemma 4.1$'$ discharges (P-mean) and
(P-var)), and with
$8h^*\exp(-(192/59)sh^*)\le\delta/C_0$:
if $D_{u^*}\ge2$ `out_q` declines; if $D_{u^*}=1$ it returns a rotation
of $S$ (unless the $V$-period gate declines, which is still decline);
$D_{u^*}=0$ is impossible. All at consensus size $N=\lceil16Ls\rceil$
in the inherited $O(nL)$ work, inside the corrected ceiling.

*Proof.* Lemma 4.1$'$ gives (P-mean)+(P-var); (P-M1) is assumed. Lemma
R$'$ yields $V=V^*$ strictly and $\hat r=n$ exactly (including the
$V$-slot) on the good event. Gate analysis as in Theorem A ($M\ge118$
suffices). Budget: need $(192/59)sh^*\ge(7/10)u+26+\ln(8h^*)$ with
$s\ge u+7$ ($\ln L\ge7$) and $\ln(8h^*)\le3+\ln h^*$.
Small $h^*\in[2,16]$: $\ln h^*\le4\ln2\le14/5$, so RHS
$\le(7/10)u+26+29/5$; LHS $\ge(192/59)\cdot2(u+7)$: base $u=3$:
$(3840/59)\ge339/10$ (exact: $38400\ge20001$), slope $384/59\ge7/10$
(exact: $3840\ge413$; verifier [D]).
Large $h^*>16$: $h^*\le\sqrt{L/\ln L}$ and $\ln L\ge7$ give
$L\ge7{h^*}^2$, hence $\ln L\ge\ln7+2\ln h^*\ge2+2\ln h^*$ and
$s\ge u+2+2w$ with $w=\ln h^*\ge\ln17\ge3$; LHS$-$RHS increases in $u$
(slope $(192/59)h^*\ge7/10$) and in $w$ (slope $(384/59)h^*\ge1$), and
at the base $(u,h^*,w)=(3,17,3)$:
$(192/59)\cdot17\cdot11=35904/59\ge341/10$ (exact; verifier [D]). $\square$

### 6.1 Exact marginal instance $M_1$ under the repaired premise (verified finite)

$M_1$: $L=2000$, $h^*=2$, $V^*=AC$, $S=(AC)^{1000}$ with $G$ defects at
the $400$ even positions $0,2,\dots,798$, $T=AC$. Exact recomputation
(verifier [C], both classes): $S$ primitive; fold at class $0$:
$\mathrm{bin}_0=[600,0,400,0]$, $\mathrm{bin}_1=[0,1000,0,0]$;
fold at class $1$: bins swapped by letter ($[0,1000,0,0]$, $[600,0,400,0]$);
realised-class top frequency $f^*=3/5$ (strictly marginal:
$1/2<3/5<3/4$); exact total at $u^*=0$ is $400\ge2$ (wrong $q$);
$M_T(0)=1600$, $M_T(1)=0$, so $u^*=0$ is the unique argmax and
$\Delta^*=1600-0=1600\ge(5/2)\sqrt{2000\ln2000}$
($25\cdot2000\cdot8/4=100000\le2560000=1600^2$ with $\ln2000\le8$);
bin margins at $u^*$ are $200,1000\ge1$ ((P-M1)).
The **printed** margin is
$\tilde\Delta=\min(1600-0,\,0-1600)=-1600$: $M_1$ does **not** satisfy
the printed $(P\text{-}\Delta)$; it satisfies the repaired
$(\mathrm{P}\text{-}\Delta^*)$. Also (H-GAP) fails on $M_1$ (global
maximum frequency $1$: bin $0$ at class $1$ is unanimous $C$), so case
(i) of Theorem D$'$ does not apply and case (iii) is what closes
$M_1$ — genuinely non-vacuous. Hence Theorem C$'$ applies: `out_q`
declines with probability $\ge1-\delta/C_0$. (The per-read misalign
rate on $M_1$ is $\le e^{-E}$ with $E$ as in Lemma 4.1$'$ at margin
$1600$; MC corroboration in \S9 tests the folding class $u=r+s$.)

## 7. Theorem D$'$ without (H-GAP), closed tie hole, exact remainder

**Theorem D$'$ (proved; near-periodic decline-or-correct without
(H-GAP), with the tie hole closed).** On the $B=L$ slice at
$\varepsilon=1/20$, let $(h^*,T)$ be realised with $h^*\in H_{\rm div}$
and $u^*$ as in \S2.2. If any one of

* (i) some bin $c$ satisfies imported decline Theorem 3.1's gap
  condition with the **global** $f^*_c=\max_{\kappa,a}n_{c,a}(\kappa)/M$
  ($g>0$ there; in particular $f^*_c\le1/2$);
* (ii) $h^*=1$ (Theorem A; every fold, no premise);
* (iii$'$) $(\mathrm{P}\text{-}\Delta^*)$ and (P-M1) at $u^*$
  (Theorem C$'$; non-vacuous by $M_1$, \S6.1),

then `out_q` declines when the realised exact total $D_{u^*}\ge2$ and
returns a rotation of $S$ when $D_{u^*}=1$, with probability at least
$1-\delta/C_0$ at consensus size $N=\lceil16Ls\rceil$ (inside
$331Ls+2\sqrt L+s+2$) in the inherited worst-case $O(nL)$ word-RAM
work, for every tie-breaking rule.

*Proof.* (i) imported; (ii) Theorem A; (iii$'$) Theorem C$'$. The read
budget is the same consensus block in all three; selection and seed
blocks untouched and disjoint (imported); no new computation. $\square$

**The tie hole, closed.** A bin tied at the realised class $u^*$ does
**not** satisfy (H-GAP): (H-GAP) ranges over all classes. Explicit
primitive cell (verifier [F]): $L=2000$, $h^*=2$, $T=AC$, even
positions $A^{500}C^{500}$, odd positions all $A$. Then
$M_T=(500,1500)$, $u^*=1$; the fold at $u^*=1$ has bin $1$ tied
$[500,500,0,0]$; the fold at class $0$ has bin $0$ tied and bin $1$
unanimous; the global maximum frequency is $1$ in **both** bins, so
(i) fails for every bin, (P-M1) fails at $u^*$, and (iii$'$) does not
apply. This cell is exactly the previously unnamed corner.

**Exact remaining dependencies.** For realised $(h^*,T)$ with
$h^*\ge2$ outside (i) $\cup$ (iii$'$), the remainder is:

* **R2-tie.** Some bin tied at $u^*$ (no unique majority; (P-M1)
  fails) **and** no bin globally gapped (case (i) fails). The cell
  above is a member. Rounding under an empirical tied $V$ is not
  analysed; decline is expected (tied bin forces
  $D_{u^*}\ge M/2$) but unproved. This is R3 of the align note, now
  named inside R2.
* **R2-amb.** Unique majority at $u^*$ but
  $\Delta^*<(5/2)\sqrt{L\ln L}$ (selection not concentrated). This
  includes the flat-score case $\Delta^*=0$. \S8 proves (P-mean) is
  **false** in general here (explicit cell), so the Lemma R$'$ route
  cannot be discharged by LOO/martingale arguments; branch-level
  decline-or-correct in R2-amb is **open**. Note also that even where
  (P-mean) might hold by accident, Lemma R$'$ needs (P-var) too;
  (P-mean) alone is insufficient (\S3 remark).
* **R4 / (GUARD) with the coupled-guard line.** Lengths $|S|>L$ are
  untouched; (GUARD) stays with the coupled-guard line (composition3
  \S7.2 order item 6; the coupled-guard audit leaves (GUARD) open).
* **$X10'$.** The full-read promise branch stays open (composition3
  \S6.4: $h$-correct on subclasses only, verified form OPEN,
  (P-sound) OPEN). Theorems A, C$'$, D$'$ prove decline-or-correct for
  the near-periodic `out_q` on the stated realised-parameter classes;
  they do not supply (P-complete) on $H_{10}$ or (P-sound), and no
  milestone completion is claimed.
* **(P-sound)/$X10'$ composition.** Unchanged: Theorem 3.1$''$ of
  composition3 remains conditional; Remark 3.3$''$ (silent
  mis-decoding) is unaffected by this note.

## 8. Attack on R2-amb: (P-mean) is false (certified refutation cell)

Goal: either a leave-one-out/martingale proof of (P-mean) for small
score margins at $h^*\ge2$, or a certified explicit refutation cell.
**Result: the second.** (P-mean) — per-pair tilt $\le N/100$, i.e.
per-read tilt $\le1/100$ — fails provably on a realisable cell with
$\Delta^*=0$. Hence no such proof exists in general; the obstruction
is the class-mixture term $P(\mathrm{sel}\ne u^*)\cdot(\mu(u)-\mu(u^*))$,
which leave-one-out across reads cannot remove (selection is
per-read, within-read) and which is $\Theta(1)$ per read when the
score margin is $O(\sqrt L)$ or less and the class folds differ.
This refutes the **premise**, not the branch: on the cell the branch
still declines (top gate, \S8.4). Branch behaviour in R2-amb stays
open.

### 8.1 The cell (verified finite)

$L=2000$, $h^*=2$, $T=AC$ (minimal period $2$):
$S_{\rm amb}$ has even positions $A^{500}C^{500}$ (positions
$0,\dots,998$ are $A$; $1000,\dots,1998$ are $C$) and odd positions
$A^{400}C^{400}G^{200}$ (odd positions $1,\dots,799$ are $A$;
$801,\dots,1599$ are $C$; $1601,\dots,1999$ are $G$).
Counts: $e_A=e_C=500$; $o_A=o_C=400$, $o_G=200$.
$S_{\rm amb}$ is primitive (brute force over proper divisors;
verifier [G]). $M_T(0)=e_A+o_C=900=M_T(1)=e_C+o_A$: flat,
$\Delta^*=0$ (both classes are argmax). Folds: class $0$:
$\mathrm{bin}_0=[500,500,0,0]$, $\mathrm{bin}_1=[400,400,200,0]$;
class $1$ swaps the bins. For $(c,a)=(0,A)$:
$n_{0,A}(0)=500$, $n_{0,A}(1)=400$, so
$\mu(0)-\mu(1)=(14/15)(500-400)=280/3$ per read, where
$\mu(\kappa)=M/60+(14/15)n_{0,A}(\kappa)$, $M=1000$.

*Realisability* ($\Pr[h^*=2\ \wedge\ T=AC]>0$). Every read word has
probability $\ge(1/L)(1/60)^L>0$ (uniform rotation; channel entries
$\ge1/60$). (a) Selection reads all equal to the clean word $S_{\rm amb}$
(probability $((1/L)(19/20)^L)^{n_{\rm sel}}>0$) give front-end
statistics $Z_h$ with strict minimum at $h=2$:
$Z_2=-42375/196<Z_h$ for $h\in\{1,4,5,8,10,16\}$ (exact `Fraction`
computation, verifier [G]; e.g. $Z_4=-20625/98=-41250/196$), so
$h^*=2$ on that tuple. (b) Seed reads all equal to $(AC)^{1000}$ fold
to template $(A,C)$; if all $K=\lceil s\rceil$ seed templates agree,
the medoid is $(A,C)$ (unique total-best-match maximiser), of minimal
period $2$, so normalisation keeps $h^*=2$. Both tuples have positive
probability and the blocks are independent, so the realised pair
$(2,AC)$ occurs with positive probability. The conditional statement
below is therefore about a genuinely realisable realised pair.

### 8.2 Tilt decomposition

Work in $r$-aligned coordinates; $\Delta=\mathrm{Score}(0)-\mathrm{Score}(1)
=\sum_yD_y$, $D_y=\mathbf1[\tilde Y_y=T_y]-\mathbf1[\tilde Y_y=T_{y+1}]
\in\{-1,0,1\}$ independent. The $900$ matched positions ($e_A+o_C$)
have $D\sim X$ ($1$ w.p. $19/20$, $0$ w.p. $1/30$, $-1$ w.p. $1/60$);
the $900$ mirrored positions ($e_C+o_A$) have $D\sim-X$; the $200$
neutral odd-$G$ positions ($T_y=C$, $T_{y+1}=A$, clean $G$) have
$D=\mathbf1[Y=C]-\mathbf1[Y=A]$, symmetric ($\pm1$ w.p. $1/60$).
Pairing matched with mirrored positions ($900$ pairs) and neutrals
pairwise ($100$ pairs) writes $\Delta=\sum_{k=1}^{1000}Z_k$ with $Z_k$
independent, symmetric, $|Z_k|\le2$; $Z$-pairs have
$\mathbf EZ^2=43/225$, neutral pairs $\mathbf EZ^2=1/15$. Hence
$\Delta$ is symmetric and
$\sigma^2:=\mathrm{Var}(\Delta)=900\cdot43/225+100/15=536/3$.

Let $\mathrm{sel}_0,\mathrm{sel}_1$ be the (tie-break-dependent)
selection events for classes $0,1$; $\mathrm{sel}_1\supseteq\{\Delta<0\}$,
$\mathrm{sel}_0\supseteq\{\Delta>0\}$, $\mathrm{sel}_0\sqcup\mathrm{sel}_1=\Omega$.
For $(0,A)$ let $g_\kappa$ be the bin-$0$ $A$-count under fixed class
$\kappa$ ($g_0$ = even-position $A$-count; $g_1$ = odd-position
$A$-count), $\mu_\kappa=\mathbf Eg_\kappa$. The per-read tilt about
centre $0$ decomposes as
$$
\mathbf E g_{\rm sel}-\mu_0
=P(\mathrm{sel}_1)(\mu_1-\mu_0)
+\mathbf E[(g_0-\mu_0)\mathbf1_{\mathrm{sel}_0}]
+\mathbf E[(g_1-\mu_1)\mathbf1_{\mathrm{sel}_1}]
=: \text{(class)}+N_0+N_1 .
$$

### 8.3 Lower bound on the class term; upper bounds on the noise terms

*Class term (Paley–Zygmund).* $\mathbf E\Delta^4
=\sum_k\mathbf EZ_k^4+3\sum_{k\ne\ell}\mathbf EZ_k^2\mathbf EZ_\ell^2
\le\sum_k\mathbf EZ_k^4+3\sigma^4$ (independent, mean $0$), and
$\mathbf EZ_k^4\le4\mathbf EZ_k^2$ since $|Z_k|\le2$. Hence
$\mathbf E\Delta^4\le900\cdot(172/225)+100\cdot(4/15)+3(536/3)^2=96480$
(exact). Paley–Zygmund for $\Delta^2$ at $\theta=1/4$:
$\Pr[\Delta^2>\sigma^2/4]\ge(9/16)\sigma^4/\mathbf E\Delta^4$; by
symmetry
$\Pr[\Delta<-\sigma/2]\ge(9/32)\sigma^4/96480=67/720>9/100$
(exact: $(9/32)(287296/9)/96480=67/720$; verifier [G]).
Therefore $P(\mathrm{sel}_1)\ge67/720$ and
$\text{(class)}=P(\mathrm{sel}_1)(\mu_1-\mu_0)\le-(280/3)(67/720)=-469/54\approx-8.69$.

*Pair covariances (exact).* $g_0$ is the sum over $500$ even pairs
(clean $A$, clean $C$; $B_k$ = pair $A$-count, $Z_k$ = pair $D$-sum,
law as in the align note \S1.1/decline \S1.1). Exact enumeration
(verifier [G]):
$\mathrm{Cov}(B_k,\mathbf1[Z_k\ge j])$ for $j=-2,\dots,2$ equals
$0,\ 551/36000,\ 5017/108000,\ 1883/108000,\ 589/36000$ (all $\ge0$,
sum of absolutes $43/450$). $g_1$'s $A/C$ part is the sum over $400$
odd pairs (clean $A$, clean $C$ at odd positions), with covariances
$0,\ -589/36000,\ -1883/108000,\ -5017/108000,\ -551/36000$ (all
$\le0$, absolutes sum $43/450$). Writing
$\Delta=Z_k+W_k$ with $W_k$ independent of $(B_k,Z_k)$,
$\mathbf1\{\Delta>0\}=\sum_j\mathbf1\{Z_k\ge j\}\mathbf1\{W_k=1-j\}$
and $\mathrm{Cov}(B_k,\mathbf1\{\Delta<0\})
=-\mathrm{Cov}(B_k,\mathbf1\{\Delta\ge0\})
=-\sum_j\mathrm{Cov}_j\Pr[W_k=-j]$, so with
$p_{\max}:=\max_v\Pr[W_k=v]$ (any $999$-pair sum; bounded in \S8.3
below by $3/50$),
$|\mathrm{Cov}(B_k,\mathbf1_{\{\Delta\gtrless0\}})|
\le p_{\max}\sum_j|\mathrm{Cov}_j|=(3/50)(43/450)$ per pair.
Hence the even-pair part of $N_0$ is $\le500\cdot(3/50)(43/450)=43/15$
in absolute value, and the odd-pair part of $N_1$ is
$\le400\cdot(3/50)(43/450)=172/75$.

*Point-mass bound $p_{\max}\le3/50$.* Let $W$ be any sum of $999$ of
the pairs (or $\Delta$, $1000$ pairs; or $\Delta_{-y}$, $999$ pairs
plus one single $D$). Each pair characteristic function is
$\varphi_Z(t)=p_0+2p_1\cos t+2p_2\cos2t\ge0$ with
$p_0=1627/1800$, $p_1=29/900$, $p_2=19/1200$ (from the exact pair law),
and $\varphi_{Z'}(t)\ge0$ for neutral pairs; singles have
$\varphi_D(t)=1-(1/30)(1-\cos t)\in[29/30,1]$. Moreover
$1-\varphi_Z(t)\ge(58/900)(1-\cos t)$ (drop the $p_2$ term
$\ge0$) and $1-\varphi_{Z'}(t)\ge(1/30)(1-\cos t)$
($1-\varphi_D^2=(1-\varphi_D)(1+\varphi_D)\ge1-\varphi_D$).
Thus $\varphi_W(t)\le\exp(-K(1-\cos t))$ with
$K\ge899\cdot58/900+100/30=27571/450\ge61$ (exact; verifier [G]; the
$\Delta_{-y}$ case has $K\ge60$ by the same count).
Fourier inversion on $\mathbf Z$:
$p_v(W)\le(1/\pi)\int_0^\pi\varphi_W(t)\,dt$.
Split at $t=1$: $(1-\cos t)/t^2$ is decreasing on $(0,\pi]$, so
$1-\cos t\ge(2/5)t^2$ on $[0,1]$ and $1-\cos t\ge1-\cos1\ge11/24\ge2/5$
on $[1,\pi]$ (using $\cos1\le1-1/2+1/24=13/24$, alternating series).
Hence
$\int_0^\pi\varphi_W\le\int_0^\infty e^{-(122/5)t^2}dt
+\pi e^{-24}=\tfrac12\sqrt{\pi/(122/5)}+\pi e^{-24}
\le9/50+1/1000$ (exact rational checks:
$\sqrt{63/488}\le9/25\iff63\cdot625=39375\le39528=81\cdot488$ with
$\pi\le63/20$; $(10/27)^{24}<1/1000$ via $(10/27)^2<1/7$; verifier [G]),
and $p_v(W)\le(20/63)(181/1000)=181/3150\le3/50$ (using $\pi\ge25/8$:
$181\cdot50=9050\le9450=3\cdot3150$). In particular
$\Pr[\Delta=0]\le3/50$.

*Tie pieces (Cauchy–Schwarz).* The selections agree with
$\{\Delta>0\}/\allowbreak\{\Delta<0\}$ off $\{\Delta=0\}$; the tie
contributions satisfy
$|\mathbf E[(g_\kappa-\mu_\kappa)\mathbf1_{\{\Delta=0\}}]|
\le\sqrt{\mathrm{Var}(g_\kappa)\Pr[\Delta=0]}$.
$\mathrm{Var}(g_0)=500\cdot(19/20)(1/20)+500\cdot(1/60)(59/60)=575/18$,
$\mathrm{Var}(g_1)=400\cdot(19/20)(1/20)+400\cdot(1/60)(59/60)
+200\cdot(1/60)(59/60)=173/6$ (exact). With $\Pr[\Delta=0]\le3/50$:
$\mathrm{Var}(g_0)\cdot3/50=575/600<9/4$ and
$\mathrm{Var}(g_1)\cdot3/50=173/100<9/4$, so each tie piece is
$\le3/2$ in absolute value (verifier [G]).

*Neutral ($G$) positions (leave-one-out inside the read).* $g_1$
also counts $A$'s at the $200$ odd-$G$ positions. For such a position
$y$, condition on $\Delta_{-y}$ (independent of $Y_y$):
$\mathrm{Cov}(\mathbf1[Y_y=A],\mathbf1\{\mathrm{sel}\})
=\mathbf E_{\Delta_{-y}}[\mathrm{inner}(\Delta_{-y})]$ where
$\mathrm{inner}(d)=\sum_\ell K(G,\ell)(\mathbf1[\ell=A]-1/60)
\mathbf1\{d_\ell+d\gtrless0\}$ is nonzero only for $d\in\{-1,0,1\}$
(both events) with values in $\{0,\pm1/3600,\pm59/3600\}$ (exact
enumeration, verifier [G]). Hence per position
$|\mathrm{Cov}|\le(60/3600)(3/50)=1/1000$, total $\le1/5$.

*Total.* $|N_0+N_1|\le43/15+172/75+3/2+3/2+1/5=209/25=8.36$
(exact fraction sum). The per-read tilt about centre $0$ is therefore
$$
\mathbf E g_{\rm sel}-\mu_0\le-469/54+209/25=-439/1350\approx-0.325,
$$
and about centre $1$ (same argument with $0\leftrightarrow1$,
$\Pr[\mathrm{sel}_0]\ge67/720$ by symmetry, identical noise bounds):
$\mathbf E g_{\rm sel}-\mu_1\ge+439/1350$. In particular
$|\mathbf E C[0][A]-F_{0,A}|\ge439N/1350\gg N/100$ for **both**
centres: **(P-mean) fails on this cell, for every tie-breaking rule**
(the bounds used only $\mathrm{sel}_1\supseteq\{\Delta<0\}$,
$\mathrm{sel}_0\supseteq\{\Delta>0\}$). This refutes (P-mean) in
R2-amb in general: no leave-one-out or martingale argument can prove
a false premise. The MC block (verifier [G]/[MC]) corroborates:
$\approx50\%$ of reads select class $1$ and the empirical
$(0,A)$ deviation is $\approx-44$ per read (labelled corroboration
only).

### 8.4 The branch still declines on the cell (no wrong output claimed)

$\mathbf EC[0][A]/N\le\mu_0+209/25=1450/3+209/25<492$; for $(0,C)$ the
same bound holds by the $A\leftrightarrow C$ symmetry of the pair law
($\mu$ equal, class term equal, covariance absolutes equal). For
$G,T$ counts $\mathbf EC/N\le203+2\sqrt{250}<235$ (Cauchy–Schwarz per
class). So every bin-$0$ letter has expected frequency $<0.5$, and
Hoeffding over the $N$ independent $[0,M]$ read counts gives
$\Pr[\text{bin }0\text{ top}\ge3/4]\le\exp(-2N(0.25)^2)$-order,
$\ll\delta/C_0$ at $N=\lceil16Ls\rceil$: the top gate declines with
probability $\ge1-\delta/C_0$ on this cell. The refutation is of the
(P-mean) **premise** (the Lemma R$'$ proof route), not of `out_q` on
this instance. Whether some other argument proves decline-or-correct
throughout R2-amb (e.g. a mixture-centre rounding with the
$A\leftrightarrow C$ tilt signs tracked pair by pair) is **open**;
\S8 shows any such argument must not route through (P-mean) at $u^*$.

## 9. Finite verifiers

New: `python3 docs/research/verify_506_near_periodic_marginal_fix.py`
(standard library only; exact integer/`Fraction` arithmetic except the
[MC] block). Recorded output:

```
[ok] [A] e-partial-sum >= 27/10: 163/60 >= 27/10
[ok] [A] ln2<=7/10: 27^7=10460353203 >= 2^10*10^7
[ok] [A] ln2000<=8: 27^8=282429536481 >= 2000*10^8
[ok] [A] ln7>=2: 27^2/100=7.29>=7
[ok] [A] ln17>=3: 27^3/1000=19.683>=17
[ok] [A] ln8<=3: 19683>=8000
[ok] [A] ln136<=5: 143.4>=136
[ok] [A] ln331<=6: 27^6/10^6=387.4>=331
[ok] [A] ln10<=12/5: 27^12>=10^17
[ok] [A] lnC0<=26: 6+96/5=25.2<=26
[ok] [A] pi brackets consistent (standard, imported): 25/8=3.125 <= pi <= 63/20=3.15 (standard)
[ok] [B] permutation obstruction h=2: max over arrays (entries -2..2) of min_kappa min_s = 0 <= 0
[ok] [B] permutation obstruction h=3: max over arrays (entries -2..2) of min_kappa min_s = 0 <= 0
[ok] [B] permutation obstruction h=4: max over arrays (entries -2..2) of min_kappa min_s = 0 <= 0
[ok] [B] permutation obstruction h=5: max over arrays (entries -2..2) of min_kappa min_s = 0 <= 0
[ok] [B] hence printed (P-Delta) can never hold for h*>=2: (5/2)sqrt(L lnL) > 0 >= printed tilde-Delta
[ok] [C] M1 primitive: L=2000
[ok] [C] M1 folds both classes: class0=[[600, 0, 400, 0], [0, 1000, 0, 0]] class1=[[0, 1000, 0, 0], [600, 0, 400, 0]]
[ok] [C] M1 MT=(1600,0): [1600, 0]
[ok] [C] M1 printed tilde-Delta=-1600 (BOTH directions): min(1600-0, 0-1600)=-1600: printed (P-Delta) FAILS on M1
[ok] [C] M1 repaired Delta*=1600 at u*=0, premise holds: 25*2000*8/4=100000 <= 2560000=1600^2 (ln2000<=8)
[ok] [C] M1 realised fold: f*=3/5 marginal, total 400, margins>=1: 1/2<3/5<3/4, total=400, bin margins 200,1000 (P-M1 at u*=0)
[ok] [C] M1 (H-GAP) fails (global max=1000=M): case (i) inapplicable: bin0 at class1 unanimous C; decline-note f* (global) = 1, not 3/5
[ok] [D] E/lnL=6615/2556: (49/9)/(284/135)=6615/2556
[ok] [D] denom factor: 2+14/135=284/135
[ok] [D] r-bound base 225*8<=2000: 1800<=2000
[ok] [D] tilt chain 4059*35>=24*2556: 142065>=61344: e^E>=100L
[ok] [D] rounding: 41/100<7/15, 123/280<1/2, gap 17/150>0: 615<700; 140-123=17>0 (incl. V-slot rounds to 0)
[ok] [D] Bernstein coeff 12/59 (Var<=13M/50): 12/59 * (N/M) = (192/59) s h*
[ok] [D] Var repair: M(h*-1)<L=h*M: (h-1)/h<1: M^2(h-1)e^-E <= M * L/(100L) = M/100
[ok] [D] ThmA budget base+slope (128/25): 256/5=51.2>=31.1; 5.12>=0.7
[ok] [D] ThmC' small-h budget base+slope (192/59): 3840/59>=339/10; slope 384/59>=0.7
[ok] [D] ThmC' large-h budget base (192/59): 35904/59>=341/10=34.1; slopes (192/59)h*>=0.7, (384/59)h*>=1
[ok] [E] M>=118 suffices: 118^2<=14000<=2000*7: 13924<=14000: M>=sqrt(L lnL)>=sqrt(14000)>118 (123 unproved, unneeded)
[ok] [E] top gate at M=118: 118>403/60: 7080>403: M/5-14/15>41/100
[ok] [E] read ceiling 331Ls+2sqrtL+s+2 <= 350Ls (base L=2000,s=10): sqrt2000<45; 102<=380000; selection 314Ls+2sqrtL, seeds s+1, consensus 16Ls+1
[ok] [F] tie cell primitive: evens A^500C^500, odds all A
[ok] [F] tie cell folds + MT=(500,1500), u*=1: fold0=[[500, 500, 0, 0], [1000, 0, 0, 0]] fold1=[[1000, 0, 0, 0], [500, 500, 0, 0]]
[ok] [F] bin1 tied at realised class u*=1; (H-GAP) fails for every bin: max over kappa = M=1000 in both bins: no case applies (R2-tie)
[ok] [G] amb cell primitive: evens A^500C^500, odds A^400C^400G^200
[ok] [G] amb cell MT=(900,900) flat, Delta*=0; mu diff (0,A)=-280/3: MT=[900, 900]; (14/15)(oA-eA)=(14/15)(-100)
[ok] [G] even pair law exact (B=A-count): Cov_j>=0, sum|Cov_j|=43/450
[ok] [G] odd pair law exact (B=A-count): Cov_j<=0, sum|Cov_j|=43/450
[ok] [G] Paley-Zygmund: sigma^2=536/3, E4<=96480, Pr[Delta<-sigma/2]>=67/720: (9/32)sigma^4/E4=67/720>9/100 (Delta symmetric)
[ok] [G] class term (280/3)*(67/720)=469/54>17/2: 469/54=8.685>8.5
[ok] [G] G-position LOO inner values <= 59/3600 (both events): max|inner|=59/3600 over D=-2..2
[ok] [G] pmax<=3/50 ingredients: K>=61, cos1<=13/24, sqrt, tail: 27571/450>=61; 63*625=39375<=39528=81*488; tail<1/1000
[ok] [G] Var0=575/18, Var1=173/6; CS tie bounds sqrt(Var*pmax)<=3/2: 575*3*4=6900<8100; 173*12=2076<2700
[ok] [G] tilt margin: 469/54 - 209/25 = 439/1350 > 1/100: 209/25=8.36<8.685=469/54; per-read |tilt|>=439/1350>>1/100 both centres
[ok] [G] realisable: clean-read Z_h strict min at h=2: Z_2=-42375/196 < others -20625/98...: P(h*=2 and T=AC)>0
[ok] [MC] amb cell corroboration (fixed seed; misclass + negative tilt): both classes selected; empirical tilt negative (corroboration only)
OK: all near-periodic marginal fix checks passed
```

Patched original verifier
(`python3 docs/research/verify_506_near_periodic_marginal.py`): [C]
now derives $M\ge118$ from the imports ($118^2\le14000$); [D] uses the
repaired $(192/59)$ budget; [E] checks both directions of the
printed minimum ($-1600$ fails, repaired $1600$ holds); MC1 tests the
folding class $u=(r+s)\bmod h\ne0$. It passes (`OK: all near-periodic
marginal checks passed`, MC lines corroboration only).

The exact blocks are finite evidence for the displayed instances and
inequalities; the all-parameter statements are the arguments in
\S\S2–8. The MC lines are corroboration only and are not used in any
proof.

## 10. Limitations and honest open list

* Theorem C$'$ needs $(\mathrm{P}\text{-}\Delta^*)$ plus unique
  majorities at $u^*$; ties are covered by imported decline Theorem 3.1
  only when globally gapped (case (i)); the R2-tie corner (tied at
  $u^*$, not globally gapped) is open.
* R2-amb: (P-mean) is refuted (\S8); branch-level decline-or-correct
  via a mixture-centre argument is open. No wrong output of `out_q`
  is exhibited anywhere in this note.
* Theorem A is unconditional but only at $h^*=1$.
* Constants are explicit but crude ($C_0$ inherited; Bernstein
  constants unoptimised); $L<2000$ is outside the branch.
* The \S8 realisability positivity is qualitative (positive
  probability via explicit tuples); no constant lower bound on
  $\Pr[h^*=2\wedge T=AC]$ is claimed or needed for the conditional
  premise refutation.
* No length selector, no $B>L$ statement, no milestone completion,
  no Lean.

## 11. Ledger

* **Question.** Repair the near-periodic marginal note (#506
  milestone 2, $B=L$ slice, $h=L$, near-periodic branch) per its
  audit: (1) repair (P-$\Delta$) to a data-checkable, P-sound-compatible
  realised-class form, restate/re-prove Theorem C, recheck $M_1$;
  (2) fix Lemma 4.1's class, re-prove Lemma R's $G$ event under
  concentration; (3) close Theorem D's tie hole, restate (iii)
  non-vacuously, state the exact R2 corner, and attack it (LOO/
  martingale proof of (P-mean) at small margins, or certified
  refutation cell); (4) minor repairs + verifier both-directions fix.
* **Result.** (1) $(\mathrm{P}\text{-}\Delta^*)$ at
  $u^*=\arg\max M_T$; Lemma 4.1$'$ re-proved at the correct class;
  Theorem C$'$ proved; $M_1$: printed $-1600$ (fails), repaired $1600$
  (holds, non-vacuous). (2) Lemma 4.1$'$ class fixed (constants exact,
  unchanged); Lemma R$'$ $G$ event re-proved via (P-var)
  $\mathrm{Var}\le M/4+M^2\Pr[u\ne u^*]\le13M/50$ and Bernstein
  exponent $(192/59)sh^*$ (budget re-closed). (3) Tie hole closed
  (explicit cell); (iii$'$) non-vacuous; exact remainder
  R2-tie $\cup$ R2-amb (+ R4/(GUARD), $X10'$, (P-sound) unchanged).
  Attack: **(P-mean) refuted** on a realisable cell
  ($|\text{tilt}|\ge439/1350$ per read, both centres, Paley–Zygmund +
  exact pair covariances + Fourier point-mass + within-read LOO);
  branch declines there via top gate, so R2-amb branch behaviour
  stays open. (4) Ceiling $331Ls+2\sqrt L+s+2$, $M\ge118$, MC1
  folding-class event; both verifiers updated/pass.
* **Epistemic class.** Analytical research note with exact finite
  verification and labelled Monte Carlo corroboration. Proposition
  2.1, Lemmas R$'$, 4.1$'$, Theorems A (stands), C$'$, D$'$ and the
  \S8 refutation are proved here; base branch, read law, gates,
  ceiling, sharp lower bound, Lemma 3.5, decline Theorem 3.1 are
  imported as marked; \S8.1/\S8.4 instance checks are verified finite.
* **Assumptions.** Exactly $\varepsilon=1/20$ symmetric substitution;
  primitive circular singleton-fibre truths; $h=B=L$ slice;
  $L\ge2000$; $u\ge3$; realised $h^*\in H_{\rm div}$; Definition P/V of
  composition3; sharp $B=L$ lower bound $10^{-8}L(u+\ln L)$ (imported);
  standard toolbox of \S1 (incl. Paley–Zygmund, Fourier inversion on
  $\mathbf Z$, Gaussian integral, $\pi$ brackets).
* **Evidence.** Proofs in \S\S2–8; exact instances $M_1$, tie cell,
  amb cell; verifier outputs in \S9 (new verifier [A]–[G] exact, [MC]
  corroboration only; patched original verifier passes).
* **Failed approaches.** Printed all-class margin (permutation
  obstruction, Proposition 2.1 — unsatisfiable, not merely unproved);
  independent-indicator Hoeffding for $G$ under selection (false;
  Bernstein under (P-var) instead); (P-mean) from (P-mean) alone for
  $G$ (variance uncontrolled; $N/M^2$ only); LOO/martingale proof of
  (P-mean) in R2-amb (premise false, \S8 — the class-mixture term is
  within-read and $\Theta(1)$); $V_c=V_c^*$ conditioning (refuted by
  the align audit, not reused); sample splitting (branch change,
  unnecessary).
* **Recommended next packet.** (i) Independent audit of this note
  (especially Lemma 4.1$'$ exponent, the $(192/59)$ budget slopes, the
  \S8 pair-covariance/Paley–Zygmund/point-mass chain, and the $M_1$
  both-directions recomputation). (ii) R2-amb branch-level: either a
  mixture-centre rounding proof that tracks the within-read tilts
  pair-by-pair (the \S8 machinery bounds them; the question is
  whether the rounded mixture total can ever be $1$ wrongly with all
  gates passing — search there, with realisability as in \S8.1), or a
  certified wrong-output cell extending \S8.1 with a Cantelli/
  Paley–Zygmund lower bound at audited $N$. (iii) R2-tie: rounding
  under an empirical tied $V$. (iv) (GUARD) (R4) stays with the
  coupled-guard line; $X10'$ composition unchanged.
* **Branch and commit.** `research/506-s49-npfix-20261212`; this note,
  `verify_506_near_periodic_marginal_fix.py`, and the patched
  `verify_506_near_periodic_marginal.py` are committed on it (see
  `git log -1` on the branch). Not merged.
