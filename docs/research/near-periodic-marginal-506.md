# Near-periodic marginal band and high-frequency total >= 2: single-shift closure, score-margin two-sided rounding, and the exact remainder (#506, milestone 2, B = L slice, h = L)

Status: **research note; independently audited in
`near-periodic-marginal-audit-506.md` (`eba95cf`): Theorem A PASS; Theorem C,
Lemma R and Lemma 4.1 FAIL as printed (the printed `(P-Delta)` is
unsatisfiable for every `h* >= 2`, and on `M1` its value is `-1600`; Lemma
4.1's mean identity is at the wrong class; Lemma R's `G` bound assumes
independent indicators); Theorem D PASS with repairs (tie hole, vacuous
(iii), larger R2); imports, verifier and merge safety PASS with minor
repairs. A repair packet is under way. Read Theorems C and D and Lemma R
as not established.** Session 49,
2026-12-12, branch `research/506-s49-npmarg-20261211`, base
`origin/optimal-noisy` at `dd03972`. No Lean, no merge, no manuscript or
slide change. This note works only on the $B=L$ branch ($h=L$) at exactly
$\varepsilon=1/20$. It does not solve milestone 2, does not discharge
$X10'$, and claims no general lower bound.

**Headline results.** (1) **Theorem A (proved): the whole marginal band
and the high-frequency total >= 2 case close unconditionally at realised
$h^\*=1$.** There is no cross-shift selection at $h^\*=1$, so the
leave-block-out means are exact, per-read tilt is identically zero, and
the two-sided rounding below is oracle-grade; decline-or-correct holds
with probability $\ge1-\delta/C_0$ at the audited read ceiling in the
inherited $O(nL)$ work. (2) **Lemma R + Theorem C (proved): the
two-sided rounding argument under an explicit tilt premise, discharged
by a checkable exact-word score-margin condition.** If the realised
$(S,h^\*,T)$ satisfies $\tilde\Delta\ge(5/2)\sqrt{L\ln L}$ (all-rotation
score separation) and the true fold has unique per-bin majorities, then
selection concentrates so hard (per-read misalign $\le hL^{-2.59}$) that
the total mean tilt is $\le N/100$, and decline-or-correct follows with
probability $\ge1-\delta/C_0$ at the same ceiling and work, for marginal
and high-frequency folds alike. An exact instance at $L=2000$, $h^\*=2$,
$f^\*=3/5$ (marginal), true total $400\ge2$, $\tilde\Delta=1600$ is
verified in the companion script. (3) **No refutation was found; the
ambiguous-selection corner stays honestly open** (it is the R2 core:
small score margins at $h^\*\ge2$). (4) The resulting near-periodic
theorem without (H-GAP), and the exact remaining dependencies (R2, R4 /
(GUARD) with the coupled-guard line, $X10'$).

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
[near-periodic-decline-506.md](near-periodic-decline-506.md) with
[near-periodic-decline-audit-506.md](near-periodic-decline-audit-506.md)
(Theorem 3.1 decline under (H-GAP) via leave-block-out; Corollary 3.2;
the marginal band, total $\ge2$, R2, R4 open list; $C_0=331\times10^{8}$;
the corrected read ceiling $331Ls+2\sqrt L+2$);
[near-periodic-align-506.md](near-periodic-align-506.md) with
[near-periodic-align-audit-506.md](near-periodic-align-audit-506.md)
(Theorems 3.1, 4.1; Proposition 5.1; steps R1-R4; the $V_c=V_c^\*$
conditioning failure);
[near-periodic-open-pieces-506.md](near-periodic-open-pieces-506.md)
with
[near-periodic-open-pieces-audit-506.md](near-periodic-open-pieces-audit-506.md)
(Lemma 3.1 expectation, repaired Lemma 3.2, exponent $49/450$);
[near-periodic-final-506.md](near-periodic-final-506.md) with
[near-periodic-final-audit-506.md](near-periodic-final-audit-506.md)
(the `out_q` specification of \S4.1 and Lemma 3.5, imported here in
\S1.2; Theorem B with the alignment-fraction event and $K_\*=7hs$);
[near-periodic-full-read-506.md](near-periodic-full-read-506.md)
($h=L$ full-rotation read law);
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (Definitions P/V,
$X10'$, Remark 3.3'').

Companion bounded verifier:
[`verify_506_near_periodic_marginal.py`](verify_506_near_periodic_marginal.py)
(standard library only; exact integer and `Fraction` arithmetic except
the lines labelled MC). Recorded output in \S7.

Labels: **proved** (written argument), **verified finite** (exact bounded
computation, evidence only), **MC** (fixed-seed Monte Carlo, labelled
corroboration only), **imported** (proved in an accepted note),
**open**, **conjecture** (labelled, one-way).

## 0. Result summary

| Item | Verdict |
|---|---|
| Rounding core Lemma R (tilt premise + margin premise $\Rightarrow$ exact rounded profile) | **proved** (\S2) |
| Theorem A: $h^\*=1$ closes marginal band + total $\ge2$ + high-frequency, no extra premise | **proved** (\S3) |
| Theorem C: score-margin $(\tilde\Delta)$ + unique majorities $\Rightarrow$ decline-or-correct at any $h^\*\ge2$ | **proved** (\S4) |
| Exact marginal instance $L=2000$, $h^\*=2$, $f^\*=3/5$, total $400$, $\tilde\Delta=1600$ | **verified finite** (verifier [E]) |
| Refutation of the branch in the marginal band | **not found** (honest search report, \S5) |
| Near-periodic theorem without (H-GAP); remainder R2/R4/(GUARD)/$X10'$ | **proved conditional + honest open list** (\S6) |

## 1. Setting and exact statements

Throughout $\varepsilon=1/20$, $K(a,a)=19/20$, $K(a,b)=1/60$ ($a\ne b$),
letters ordered $A<C<G<T$ for tie-breaking, $t=\log_2(1/\delta)$,
$u=\lceil\max(3,t)\rceil$, $s=u+\ln L$,
$H_{\max}=\sqrt{L/\ln L}$, $H_{\rm div}=\{h:h\mid L,\ h<L,\
h\le H_{\max}\}$ with $D'=|H_{\rm div}|\le2\sqrt L$, $M_h=L/h$.
The truth slice is $h=B=L$: $S$ primitive circular of length $L$, so
every read is a full noisy rotation of $S$: $Y_x=S_{x-R}$, $R$ uniform
latent, then the channel $K$ coordinatewise (imported read law). A read
aligned to a reference $T\in\Sigma^h$ by shift $s$ has class
$u=r+s\in\mathbb Z_h$; for shift class $\kappa$ the folded counts are
$n_{c,a}(\kappa)=\#\{j:S_{c-\kappa+jh}=a\}$.

Standard toolbox (imported, used without re-proof): $1-x\le e^{-x}$;
Hoeffding's inequality for sums of independent bounded variables (range
width $1$); one-sided Bernstein
$\Pr[\sum D-\mathbf E\le-t]\le\exp(-t^2/(2(V+t/3)))$;
$e^x\ge1+x$; $e\ge163/60=2.716\ldots$ (5-term partial sum, exact),
hence $e\ge27/10$ and $\ln(27/10)\le1$ (verifier [A]);
$\ln2\le7/10$ (imported decline note \S1: $e^7\ge2^{10}$);
$\ln L\ge7$ for $L\ge2000$ (imported open-pieces note \S2.3);
$\ln2000\le8$ ($e^8\ge2000$ via $(27/10)^8\ge2000$, verifier [A]);
$\ln7\ge2$, $\ln17\ge3$, $\ln6\le2$, $\ln5\le2$
($(27/10)^2=7.29\ge7$, $(27/10)^3=19.683\ge17$; verifier [A]);
$\ln10\le12/5$ ($e^{12}\ge10^5$ via $27^{12}\ge10^{17}$, verifier [A]);
$\ln331\le6$ ($e^6\ge331$ via $27^6/10^6=387.4\ldots\ge331$,
verifier [A]); hence $\ln C_0\le26$ for $C_0=331\times10^8$ (imported
decline note \S1.2). All numerical instances are checked exactly in the
verifier.

### 1.1 (H-GAP) and the marginal band (imported definitions)

**Definition (H-GAP-$\gamma$) (imported decline note \S1.3).** At
realised $h^\*$ with a distinguished bin $c$,
$\max_{\kappa\in\mathbb Z_{h^\*}}\max_{a}n_{c,a}(\kappa)\le(3/4-\gamma)M_{h^\*}$.
A tied bin ($f^\*\le1/2$) satisfies (H-GAP-$1/4$).

**Marginal band (imported decline note \S4).** Exact max-frequency in
$(1/2,\,3/4-1/60+\mathrm{tilt})$, i.e. top frequencies that the
per-read selection tilt could plausibly bridge; (H-GAP) fails there and
Theorem 3.1 of the decline note gives nothing.

### 1.2 The `out_q` decline gates (imported spec) and tie-breaks

`out_q` (final note \S4.1, decline note \S1.2, audited PASS): if $L<2000$
or $n<\lceil CLs\rceil$ decline. Else Theorem-F block (selection
reads), then disjoint seed and consensus blocks ($K=\lceil s\rceil$
seeds, $N=\lceil16Ls\rceil$ consensus) folded at the realised $h^\*$;
decline (fixed word, no certificate) unless **all** hold: $h^\*$
defined; $V$ of minimal period exactly $h^\*$; every bin top frequency
$\ge3/4$; every class defect cap $\le M_{h^\*}/4$; rounded total $==1$.
Per-letter rounded estimates (final note \S3.1):
$\hat r_{c,a}=\mathrm{round}(\max(0,X_{c,a})/((14/15)N))$ with
$X_{c,a}=C[c][a]-NM_hK(V_c,a)$.
All blocks are disjoint (imported). Work is worst-case $O(nL)$
(imported, audited). This note adds no work: it analyses the same
`out_q` at the same read ceiling.

**Tie-breaks.** The audited spec does not fix tie-breaks for the
per-read score argmax, the seed medoid, or the per-bin majority. Every
statement below holds **for every tie-breaking rule**: the misalignment
bound uses a union over weak score inequalities (any maximiser rule is
covered); the majority conclusion is strict on the good event (a unique
maximiser, so every rule agrees); rounding never lands on a
half-integer on the good event (strict interior, so `round`
conventions are moot); the medoid is quantified over (every realised
$T$ is covered).

### 1.3 Realised parameters, the (DECLINE) target, and the exact total

Fix the outcome of the selection and seed blocks; write $h^\*$ for the
realised divisor and $T$ for the realised reference. Say a realised
$q=(h^\*,T)$ is *wrong* if the exact fold of $S$ at $h^\*$ in the
realised class $\kappa$ has folded total
$D_\kappa:=\sum_{c}(M_{h^\*}-\max_an_{c,a}(\kappa))\ge2$ (any output
with total $1$ would then not be a rotation of $S$; total $1$
determines $[S]$ by imported Lemma 3.5).
$D_\kappa=0$ is impossible for primitive $S$ ($D_\kappa=0$ means $S$ is
$h^\*$-periodic with $h^\*<L$, hence imprimitive; at $h^\*=1$ it means
$S$ constant, also imprimitive since $L\ge2$).

**Target (DECLINE-or-correct).** For every wrong realised $q$ in the
proved range, $\Pr[\text{`out\_q` declines}\mid h^\*,T]\ge1-\delta/C_0$;
for $D_\kappa=1$ in the proved range, `out_q` returns a rotation of $S$
with probability $\ge1-\delta/C_0$ (else declines). Consensus size $N$
inside the corrected ceiling $331Ls+2\sqrt L+2$ (imported), in $O(nL)$
word-RAM time (imported; nothing added).

The extra hypotheses beyond the scope lock are exact-word properties of
$(S,h^\*,T)$ (the score margin $\tilde\Delta$ of \S4.1, the unique
majority of Lemma R) plus block-disjointness (architectural, true by
the imported spec). Both are **P-sound-compatible** in the decline
note's sense (\S1.3 there): they assume no unproved interface and no
false identity.

### 1.4 The score margin (new, exact-word)

For realised $(h^\*,T)$ and classes $\kappa$, let
$M_T(\kappa)=\#\{y:S_y=T_{y+\kappa}\}$ be the expected-score match
count (imported Lemma 3.1 of the open-pieces note:
$\mathbf E\,\mathrm{score}=\sum_yK(S_y,T_{y+\kappa})
=L/60+(14/15)M_T(\kappa)$ for a read of class $\kappa$).

**Definition ($\tilde\Delta$).**
$$
\tilde\Delta(S,T,h^\*)
:=\min_{\kappa}\min_{s\ne0}\bigl(M_T(\kappa)-M_T(\kappa+s)\bigr).
$$
(P-$\Delta$): $\tilde\Delta\ge(5/2)\sqrt{L\ln L}$.
This is checkable from $(S,T)$ alone; it says the realised reference
separates every rotation class from every shifted competitor by a
uniform margin. (P-M1): the true fold at the realised class has a
unique per-bin majority (margin $\ge1$ in counts).

## 2. Rounding core lemma (proved)

**Lemma R (proved; two-sided rounding under an explicit mean premise).**
Fix realised $(h^\*,T)$, $h^\*\in H_{\rm div}$. Let
$F_{c,a}=N\sum_{y\in\mathrm{bin}_c}K(S_y,a)$ be the fixed-shift means at
the realised class, $V^\*$ the true folded majority (A-first), and
$n_{c,a}$ the true fold counts. Suppose

* (P-mean) $\max_{c,a}|\mathbf E[C[c][a]]-F_{c,a}|\le N/100$;
* (P-M1) $m_c:=(M_{h^\*}-r_c)- \max_{a\ne V^\*_c}n_{c,a}\ge1$ for every
  bin $c$ (unique majority; $r_c$ = bin defect total).

Let $G=\{\max_{c,a}|C[c][a]-\mathbf E[C[c][a]]|\le2N/5\}$. Then
$$
\Pr[G]\ge1-8h^\*\exp\!\left(-\tfrac{128}{25}sh^\*\right),
$$
and on $G$: (i) the empirical majority $V=V^\*$ in every bin (unique,
so every tie-break agrees); (ii) with $X$ centred at $V$,
$\hat r_{c,a}=n_{c,a}$ for all $(c,a\ne V_c)$; (iii) the rounded total
equals the exact total $D$.

*Proof.* Leave-block-out (imported decline-note skeleton, Lemma 3.1
there): given the selection/seed blocks, the $N$ consensus reads are
iid, $T$ is fixed, and each $C[c][a]$ is a sum of $NM_{h^\*}$
independent width-$1$ summands ($1[Y=a]$ shifted by a constant).
Hoeffding per pair plus union over the $4h^\*$ pairs gives
$\Pr[G^c]\le8h^\*\exp(-2(2N/5)^2/(NM_{h^\*}))
=8h^\*\exp(-(8/25)(N/M_{h^\*}))$,
and $N/M_{h^\*}=16Ls/M_{h^\*}=16sh^\*$ since $M_{h^\*}=L/h^\*$.
For (i): $F_{V^\*_c}-F_a=(14/15)N\,m_c$ exactly (per-position
$K$-difference $\pm14/15$; imported identity, valid for $a\ne V^\*$
by the repaired Lemma 3.2), so the empirical gap is at least
$(14/15)Nm_c-2(N/100)-2(2N/5)
\ge N(14/15-1/50-4/5)=17N/150>0$ (exact: $140-3-120=17>0$),
strict in every bin. For (ii): on $G$, $V=V^\*$ so $X=X^\*$,
and $|X_{c,a}-(14/15)Nn_{c,a}|\le N/100+2N/5=41N/100<(7/15)N$
(exact: $41\cdot15=615<700=7\cdot100$), i.e. strictly less than half
the one-defect signal; hence
$|X_{c,a}/((14/15)N)-n_{c,a}|<1/2$ strictly, never on a rounding
boundary, and the $\max(0,\cdot)$ only touches slots with $n=0$.
So $\hat r_{c,a}=n_{c,a}$. (iii) sums (ii). ∎

The lemma isolates exactly what selection must supply: the mean
premise (P-mean). Concentration around the (tilted) mean is free by
leave-block-out independence; no leave-one-out, martingale, or sample
splitting inside the consensus block is needed, and sample splitting
across reads would not remove the within-read selection tilt anyway
(it would be a branch change, out of scope). The tilt itself is bounded
in \S3 (identically zero) and \S4 (via concentration of selection).

## 3. Theorem A: single-shift closure (proved)

**Theorem A (proved).** At realised $h^\*=1$, for every primitive $S$
and every realised $T$ (any fold: tied, marginal, or high-frequency;
$D\in\{0,1,\ge2\}$ with $D=0$ impossible), `out_q` declines if $D\ge2$
and returns a rotation of $S$ if $D=1$, with probability at least
$1-\delta/C_0$ at consensus size $N=\lceil16Ls\rceil$ (inside the
audited ceiling) in the inherited $O(nL)$ work.

*Proof.* At $h^\*=1$ there is a single shift, so every selection rule
selects it surely: the consensus counts are exactly fixed-shift sums
and (P-mean) holds with $0\le N/100$. If the (single) bin is tied
($f^\*\le1/2$), imported Theorem 3.1 (decline note; H-GAP-$1/4$) gives
decline with probability $\ge1-\delta/C_0$. Else (P-M1) holds and Lemma
R applies. On the good event, $V=V^\*$ strictly and $\hat r=n$ exactly.
Gate analysis: if $D\ge2$ the rounded total is $D\ne1$ so the total
gate declines (other gates failing also declines). If $D=1$: the top
gate passes since
$\mathbf E[\mathrm{top}]/N=(M-1)(19/20)+1/60\ge3M/4+41/100$
($M/5-14/15>41/100$ as $M\ge L\ge2000>403/60$; verifier [C]);
caps pass ($1\le M/4$); the $V$-period gate is automatic ($|V|=1$);
total $==1$ passes; the output is a rotation of $S$ by imported Lemma
3.5. $D=0$ is impossible (\S1.3). The Hoeffding budget is
$8\exp(-(128/25)s)\le\delta/C_0$: indeed
$(128/25)(u+7)\ge(7/10)u+26+3$ ($8$ events: $4$ pairs $\times2$;
$\ln8\le3$ from $27^3/1000\ge17>8$), since $256/5\ge311/10$ (exact:
$512\ge311$) at $u=3$ and slope $128/25\ge7/10$ (exact; verifier [C]),
using $s\ge u+7$ (imported $\ln L\ge7$), $\ln2\le7/10$ (imported),
$\ln C_0\le26$ (verifier [A]). ∎

Theorem A closes the marginal band and the high-frequency total
$\ge2$ case completely at $h^\*=1$, with no gap hypothesis and no
selection analysis. The $h^\*=1$ slice is small ($H_{\rm div}\ni1$
always) but the closure is unconditional, and it is the base the
audits asked for.

## 4. Theorem C: score-margin two-sided rounding (proved)

### 4.1 Mean tilt under (P-$\Delta$) (proved)

**Lemma 4.1 (proved).** Fix realised $(h^\*,T)$ satisfying (P-$\Delta$).
For each consensus read, let $\kappa$ be its true class and
$\mathrm{sel}$ its selected shift (any tie-break). Then
$\Pr[\mathrm{sel}\ne\kappa]\le(h^\*-1)e^{-E}$ with
$E\ge(6615/2556)\ln L$, hence the per-pair mean tilt satisfies
$|\mathbf E[C[c][a]]-F_{c,a}|\le NM_{h^\*}(h^\*-1)e^{-E}\le N/100$.

*Proof.* Given latent rotation $r$ (true class $\kappa=-r$),
score-difference summands $D_y=1[Y_y=T_y]-1[Y_y=T_{y+s}]$ are
independent across $y$ with values in $\{-1,0,1\}$ (variance $\le1$
each, so $V\le L$) and mean
$\mathbf E[\mathrm{diff}_s]=(14/15)(M_T(\kappa)-M_T(\kappa+s))
\ge(14/15)\tilde\Delta=:t_{\min}$ (imported score identity).
$\{\mathrm{sel}\ne\kappa\}\subseteq\bigcup_{s\ne0}
\{\mathrm{diff}_s\le0\}$, and one-sided Bernstein gives
$\Pr[\mathrm{diff}_s\le0]\le\exp(-t^2/(2(L+t/3)))$ with
$t\ge t_{\min}$; the exponent increases in $t$ (derivative
$(4tL+(2/3)t^2)/\mathrm{den}^2>0$), so the minimum is at $t_{\min}$.
With $t_{\min}=(7/3)\sqrt{L\ln L}$:
$E=t_{\min}^2/(2(L+t_{\min}/3))
=(49/9)\ln L/(2+(14/9)r)\ge(6615/2556)\ln L$ (exact fraction),
where $r=\sqrt{\ln L/L}\le1/15$ since $225\ln L\le L$
(base $225\cdot8\le2000$ with imported $\ln2000\le8$; $L/225-\ln L$
increases for $L>225$; verifier [B]).
Coupling: $|\mathbf E[C_{\mathrm{sel}}]-\mathbf E[C_{\mathrm{true}}]|
\le M_{h^\*}\Pr[\mathrm{sel}\ne\kappa]$ per read
($|C_{\mathrm{sel}}-C_{\mathrm{true}}|\le M_{h^\*}$ pointwise), so over
$N$ reads the tilt is $\le NM_{h^\*}(h^\*-1)e^{-E}$.
Since $e^E\ge100L\ge100M_{h^\*}(h^\*-1)$
($(6615/2556-1)\ln L\ge\ln100$ as
$4059\cdot35\ge24\cdot2556$ (exact: $142065\ge61344$) with
$\ln L\ge7$ imported and $\ln100\le24/5$ (verifier [A])),
the tilt is $\le N/100$. ∎

### 4.2 The theorem (proved)

**Theorem C (proved).** Fix realised $(h^\*,T)$ with $h^\*\ge2$
($h^\*=1$ is Theorem A) satisfying (P-$\Delta$) and (P-M1) ($h^\*\ge2$
is only to match the packet's marginal-band scope; the proof works
for $h^\*=1$ with $\rho=0$). Then Lemma R applies (Lemma 4.1
discharges (P-mean)), and with
$8h^\*\exp(-(128/25)sh^\*)\le\delta/C_0$:
if $D\ge2$ `out_q` declines; if $D=1$ it returns a rotation of $S$
(unless the $V$-period gate declines, which is still decline);
$D=0$ is impossible. All at consensus size $N=\lceil16Ls\rceil$ in the
inherited $O(nL)$ work.

*Proof.* Lemma 4.1 gives (P-mean); (P-M1) is assumed. Lemma R yields
$V=V^\*$ strictly and $\hat r=n$ exactly on the good event. Gate
analysis as in Theorem A: $D\ge2$ fails the total gate (other failures
also decline); $D=1$ passes top
($M/5-14/15>41/100$ since $M\ge123>403/60$; verifier [C]), caps
($1\le M/4$), and total, with the $V$-period gate either passing
(output correct by imported Lemma 3.5) or declining. The Hoeffding
budget: $(128/25)sh^\*\ge(7/10)u+26+\ln(8h^\*)$ holds for
$2\le h^\*\le16$, $u\ge3$ (exact grid with rigorous $\ln(8h)$
brackets, verifier [D], plus slope $(128/25)h^\*\ge7/10$ in $u$);
for $h^\*>16$ use $L\ge7{h^\*}^2$ (from $h^\*\le\sqrt{L/\ln L}$ and
$\ln L\ge7$) hence $s\ge u+2+2\ln h^\*$ ($\ln7\ge2$, verifier [A]),
and the exact base $(u,h^\*,\ln h^\*)=(3,17,3)$ ($\ln17\ge3$,
verifier [A]):
$(128/25)\cdot17\cdot11\ge(7/10)\cdot3+26+5$ (verifier [D];
LHS partial slopes $87.04$ in $u$ and $174.08$ in $\ln h^\*$
dominate the RHS slopes $0.7$ and $1$). ∎

### 4.3 Exact marginal instance (verified finite)

$M_1$: $L=2000$, $h^\*=2$, $V^\*=AC$ (minimal period $2$),
$S=(AC)^{1000}$ with $G$ defects at the $400$ even positions
$0,2,\dots,798$. Verifier [E] checks exactly: $S$ primitive (brute
force over all proper divisors); fold bin counts $600/400$
($f^\*=3/5$, strictly marginal: $1/2<3/5<3/4$);
exact total $400\ge2$ (wrong $q$); $M_T(0)=1600$, $M_T(1)=0$ for
$T=AC$, so $\tilde\Delta=1600\ge(5/2)\sqrt{2000\ln2000}$
($12500\cdot8\le1600^2$ with $\ln2000\le8$);
bin margins $200\ge1$. Hence Theorem C applies: `out_q` declines with
probability $\ge1-\delta/C_0$. This is a marginal-band decline
strictly outside (H-GAP) ($f^\*=3/5$ defeats every uniform gap) with a
high-frequency-style total, closed by the two-sided rounding
argument. The per-read misalign rate on $M_1$ is $\le e^{-446}$
($t=(14/15)\cdot1600$, $V\le2000$), i.e. zero in $400$ reads ([MC]).

## 5. Refutation search: what was tried, what stays open

Goal 1 allowed refutation by an explicit primitive truth in
$\mathcal C_{506}$ on which every variant of the branch fails. No such
truth was found; the search is reported honestly so a next packet can
resume it.

* End-to-end emulation at $L=200$, $h^\*=4$ ($N=2000$, fixed seeds):
  marginal folds ($f^\*=0.6,0.7,0.8$), marginal-plus-singles, and
  shift-helping high-frequency totals all declined (top gate for
  marginal, total gate for total $\ge2$); the one-defect truth
  $CA^{199}$ verified correctly at $N$ up to $20000$. Corroboration
  only ([MC] in the verifier replays two robust decline cases).
* Approximate screening ($\approx$293k $(S,T)$ configurations at
  $h=2$, $M=1000$, Gaussian selection-tilt formulas): zero
  configurations with cap pass, rounded total $1$, and a wrong
  certificate. Heuristic only (normal approximation, not a proof);
  SCREENING IS NOT EVIDENCE FOR THE THEOREM and is not in the
  shipped verifier.
* Exact mixed-selection search (binary alphabet, all defect sets up
  to the bound, all mixture weights on a denominator grid): did not
  complete (resource-killed); **no claim is made from it**.

What a refutation would require (recommended next packet \S9): an
explicit $(S,h^\*,T)$ whose class-average profile
$\bar n_{c,a}=\sum_\kappa\nu_\kappa n_{c,a}(\kappa)$ (some mixture
$\nu$ realisable by score-max selection) rounds to total exactly $1$
with all gates passing while the exact total is $\ge2$, plus
realisability of $T$ as a medoid output and a concentration lower
bound (Paley-Zygmund/Cantelli) at the audited $N$. The ambiguous
corner --- $h^\*\ge2$, unique majorities, $\tilde\Delta$ below
$(5/2)\sqrt{L\ln L}$ (so Lemma 4.1 does not fire), marginal or
high-frequency --- is exactly where such a cell could in principle
exist, and it is **open** (R2 core). Absence of a found counterexample
is not a proof of absence.

## 6. Resulting near-periodic theorem without (H-GAP), and exact remaining dependencies

**Theorem D (proved; near-periodic decline-or-correct without
(H-GAP)).** On the $B=L$ slice at $\varepsilon=1/20$, let
$(h^\*,T)$ be realised with $h^\*\in H_{\rm div}$. If any one of

* (i) the realised fold satisfies (H-GAP-$\gamma$) with $\gamma$ in
  the proved range (imported Theorem 3.1 of the decline note; covers
  all tied bins and the far field, $V$ discharged);
* (ii) $h^\*=1$ (Theorem A; every fold, no premise);
* (iii) (P-$\Delta$) and (P-M1) (Theorem C; marginal and
  high-frequency folds with separated reference),

then `out_q` declines when the realised exact total $D\ge2$ and
returns a rotation of $S$ when $D=1$, with probability at least
$1-\delta/C_0$ at consensus size $N=\lceil16Ls\rceil$ (inside
$331Ls+2\sqrt L+2$) in the inherited worst-case $O(nL)$ word-RAM work,
for every tie-breaking rule.

*Proof.* (i) is imported; (ii) is Theorem A; (iii) is Theorem C. The
read budget is the same consensus block in all three; the selection
and seed blocks are untouched and disjoint (imported); no new
computation is added. ∎

**Exact remaining dependencies** (unchanged lines, with pointers):

* **R2 (concentration/bias under selection in general).** Lemma R
  isolates the need: the mean premise (P-mean). It is discharged at
  $h^\*=1$ (zero tilt) and under (P-$\Delta$) (Lemma 4.1), but not for
  ambiguous selection ($h^\*\ge2$,
  $\tilde\Delta<(5/2)\sqrt{L\ln L}$) with marginal or high-frequency
  folds. The marginal band without score margin, and the
  high-frequency total $\ge2$ case without score margin, stay open
  here. This is the same R2 as align note \S5.3 / decline note \S4.
* **R4 / (GUARD) with the coupled-guard line.** Lengths $|S|>L$ are
  untouched by this packet; (GUARD) stays with the coupled-guard
  line (composition3 \S7.2 order item 6; the coupled-guard audit
  leaves (GUARD) open).
* **$X10'$.** The full-read promise branch stays open (composition3
  \S6.4: $h$-correct on subclasses only, verified form OPEN,
  (P-sound) OPEN; composition3-audit: dispatch audited but does not
  discharge $X10'$). Theorems A--D prove decline-or-correct for the
  near-periodic `out_q` on the stated realised-parameter classes;
  they do not supply (P-complete) on $H_{10}$ or (P-sound), and no
  milestone completion is claimed.
* **(P-sound)/$X10'$ composition.** Unchanged: Theorem 3.1'' of
  composition3 remains conditional; Remark 3.3'' (silent
  mis-decoding) is unaffected by this note.

## 7. Finite verifier

`python3 docs/research/verify_506_near_periodic_marginal.py` (standard
library only; exact integer and `Fraction` arithmetic except the two
lines labelled MC). Recorded output:

```
[ok] [A] e-partial-sum >= 27/10: 163/60 >= 27/10
[ok] [A] e>=27/10: 1630>=1620
[ok] [A] ln2<=7/10: 27^7=10460353203 >= 2^10*10^7
[ok] [A] ln2000<=8: 27^8=282429536481 >= 2000*10^8
[ok] [A] ln7>=2: 27^2/100=7.29>=7
[ok] [A] ln17>=3: 27^3/1000=19.683>=17
[ok] [A] ln331<=6: 27^6/10^6=387.4>=331
[ok] [A] ln10<=12/5: 27^12>=10^17
[ok] [A] ln6<=2,ln5<=2: 7.29>=6,5
[ok] [A] lnC0<=26: 6+96/5=25.2<=26
[ok] [B] E/lnL>=6615/2556: (49/9)/(284/135)=6615/2556
[ok] [B] denom factor: 2+14/135=284/135
[ok] [B] r-bound base 225*8<=2000: 1800<=2000
[ok] [B] tilt chain 142065>=61344: 4059*35=142065>=61344=24*2556
[ok] [B] dev<half-signal: 615<700
[ok] [B] E-gap 17/150>0: 140-123=17>0
[ok] [B] rounding interior: 123/280<1/2
[ok] [C] ThmA base 512>=311: 256/5=51.2>=31.1
[ok] [C] ThmA slope: 5.12>=0.7
[ok] [C] top-gate M>403/60: 7380>403
[ok] [C] caps M>=4: M>=123 in range
[ok] [C] h1-rounding 3/7<1/2: 3/7<1/2
[ok] [D] ThmC small-h grid: u=3..8,h=2..16 exact
[ok] [D] large-h e^5>=136: 143.4>=136
[ok] [D] ThmC large-h base: 23936/25>=33.1
[ok] [E] M1 primitive: L=2000
[ok] [E] M1 fold 600/400: bin0=[600, 0, 400, 0] bin1=[0, 1000, 0, 0]
[ok] [E] M1 f*=3/5 marginal: 1/2<3/5<3/4
[ok] [E] M1 total 400>=2: total=400
[ok] [E] M1 V*=AC period 2: min-period 2
[ok] [E] M1 margins>=1: 200, 1000
[ok] [E] M1 MT 1600/0: 1600/0
[ok] [E] M1 Delta-tilde premise: 100000<=2560000
[ok] [E] h1 correct-case primitive: A^1999C
[ok] [E] h1 correct-case fold: 1999/1, total 1
[ok] [E] h1 decline-case primitive: A^1200C^800
[ok] [E] h1 decline-case f*=3/5: total 800>=2
    [MC] misalign count on M1: 0/400 reads (corroboration only)
    [MC] end-to-end decline at L=200 marginal: 2/2 reps (corroboration only)
[ok] [MC] misalign 0/400 on M1 (fixed seed; corroboration only)
[ok] [MC] decline observed 2/2 (fixed seeds; corroboration only)
OK: all near-periodic marginal checks passed
```

The exact blocks are finite evidence for the displayed instances and
inequalities; the all-parameter statements are the arguments in
\S\S2--4. The MC lines are corroboration only and are not used in any
proof.

## 8. Limitations

* Theorem C needs the checkable margin (P-$\Delta$) plus unique
  majorities; ties are covered by imported Theorem 3.1 instead, and
  the ambiguous-selection corner ($\tilde\Delta$ small, $h^\*\ge2$)
  is open (R2).
* Theorem A is unconditional but only at $h^\*=1$.
* Constants are explicit but crude ($C_0$ inherited; Hoeffding
  constants unoptimised); $L<2000$ is outside the branch.
* No refutation is exhibited; \S5's screens are heuristics or
  incomplete and claimed as such.
* No length selector, no $B>L$ statement, no milestone completion,
  no Lean.

## 9. Ledger

* **Question.** On the near-periodic $B=L$ branch at exactly
  $\varepsilon=1/20$: (1) prove decline (or correct output) with
  probability $\ge1-\delta/C_0$ at the audited read ceiling in
  $O(nL)$ for the marginal band, via concentration under selection,
  or refute with an explicit primitive truth in $\mathcal C_{506}$
  on which every variant of the branch fails; (2) the high-frequency
  total $\ge2$ two-sided rounding argument; (3) the resulting
  near-periodic theorem without (H-GAP) with exact remaining
  dependencies (R2, R4/(GUARD), $X10'$).
* **Result.** (1) **Partially proved, no refutation found.** Theorem
  A closes the whole marginal band at $h^\*=1$ unconditionally
  (zero tilt); Theorem C closes marginal folds at any $h^\*\ge2$
  under the checkable exact-word premises (P-$\Delta$)+(P-M1), with
  exact instance $M_1$ ($f^\*=3/5$, total $400$). The ambiguous
  corner stays open (R2). (2) **Proved as Lemma R + Lemma 4.1:**
  two-sided rounding follows from the mean premise, discharged by
  zero tilt ($h^\*=1$) or concentrated selection ((P-$\Delta$)).
  (3) **Theorem D** states decline-or-correct without (H-GAP) under
  (i)/(ii)/(iii); remainder is exactly R2 (ambiguous selection),
  R4/(GUARD) (coupled-guard line), $X10'$ (subclasses only),
  (P-sound) open.
* **Epistemic class.** Analytical research note with exact finite
  verification and labelled Monte Carlo corroboration. Lemma R,
  Lemma 4.1, Theorems A, C, D are proved here; base branch, read
  law, gates, ceiling, lower bound, Lemma 3.5 are imported as marked;
  the refutation search (\S5) is honestly negative/incomplete.
* **Assumptions.** Exactly $\varepsilon=1/20$ symmetric
  substitution; primitive circular singleton-fibre truths; $h=B=L$
  slice; $L\ge2000$; $u\ge3$; realised $h^\*\in H_{\rm div}$;
  Definition P/V of composition3; sharp $B=L$ lower bound
  $10^{-8}L(u+\ln L)$ (imported); standard toolbox inequalities of
  \S1.
* **Evidence.** Proofs in \S\S2--4; exact instance $M_1$; verifier
  output in \S7 (exact blocks [A]--[E], MC corroboration only).
* **Failed approaches.** Exact mixed-selection search to
  refutation (resource-killed, no claim); Gaussian screening
  (heuristic, 0 flags, not evidence); proving gap-free universal
  decline by mean arguments (impossible where the tilted mean
  exceeds threshold --- the tilt premise is load-bearing, which is
  why Lemma R states it explicitly); $V_c=V_c^\*$ conditioning (refuted
  by the align audit, not reused); sample splitting (would be a
  branch change; unnecessary since concentration around the tilted
  mean is already free by leave-block-out).
* **Recommended next packet.** (i) Attack the ambiguous corner:
  either a leave-one-out/martingale proof of (P-mean) for
  score-small-margin selection at $h^\*\ge2$, or complete the exact
  mixed-selection search to a certified refutation cell (needs
  realisability + Cantelli lower bound at audited $N$); (ii)
  independent audit of this note (especially Lemma 4.1 constants,
  the Hoeffding budget slopes, and the $M_1$ fold/margin
  computation); (iii) (GUARD) (R4) stays with the coupled-guard
  line; $X10'$ composition unchanged.
* **Branch and commit.** `research/506-s49-npmarg-20261211`; this note
  and `verify_506_near_periodic_marginal.py` are committed on it (see
  `git log -1` on the branch). Not merged.
