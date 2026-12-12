# Near-periodic $B=L$ band: literal selection, tag 6 against longer genomes, and (P-complete) without reproduction (#506 milestone 2, $\varepsilon=1/20$)

Status: **research note, independently audited** in `near-periodic-literal-audit-506.md` (`3859a19`): no verdict overturned (literal selection (LIT) OPEN; tag 6 (P-sound) REFUTED for every finite `C_0` at `h = L+1` and `h = 2L`; (P-complete) on `H_q` PROVED modulo the imported Theorems F and B; composition unchanged), with repairs R1-R6 to read alongside this note: (R1) the `439/1260` tilt is a fixed-centre tilt, not a mixture tilt; (R2) condition (i) is per-bin (bin 1 has `f* = 7/10`), so the Sec. 2.4 family lies in the residual gates only for `m <= 200`, not for all `m >= 100`; (R3) (LIT)(b) needs uniform `eta` margins; (R4) witness A's membership needs the `A`-count as well as the `C`-count; (R5) the choice of `n` needs the header term; (R6) the alignment tail at `64Ls` grows by `4^{K_*}` but stays `<= 2^{-47hs}`. Earlier status: **research note, new results; not audited.** Session 49, 2026-12-12,
branch `research/506-s49-npnext-20261212`, based on `origin/optimal-noisy`
newest tip `6bbc3546` (pulled first). Exactly $\varepsilon=1/20$. No Lean, no
manuscript change, no milestone claim, no general lower bound.

**Verdicts (honest, per packet item).**

| # | Item | Verdict |
|---|---|---|
| 1 | Literal argmax selection satisfies P1 (or a weaker premise giving Theorem T) under the R2-amb$''$ gates, or a literal wrong-output cell with probability $>1/8$ for every finite constant | **OPEN.** P1 is false for literal selection in general (imported tilt cell, recomputed). A conditional Theorem T($1/48$) is proved under explicit tilt+concentration premises. Neither premise is proved under the residual gates, and no wrong-output cell in those gates is constructed. Exact missing statement (LIT) in §2.6. A residual-gate family is exhibited where the branch declines (§2.4). |
| 2 | Full (P-sound) of the tag-6 near-periodic branch for $h\in(L,L+o(L))$ and $h=2L$ | **REFUTED for every finite $C_0$** (§3). Witnesses $A^L C$ ($h=L+1$) and $A^{2L-10}CA^8C$ ($h=2L$), both in $\mathcal C_{506}$; the branch emits the wrong length-$L$ tag-6 word with probability $\to1$ as $L\to\infty$ at $u=3$. |
| 3 | (P-complete) on the band home class $H_q$ without exact reproduction, explicit constants, $O(nL)$ | **PROVED modulo imported Theorems F/B** (§4): the exact-reference route (selection + exact seed + alignment fraction + per-letter Bernstein) proves empirical rounding equals the exact fold directly; centre reproduction is never used. $N_q=2448L(u+\ln L)$, $c_q=2.448\times10^{11}$, $O(nL)$. |
| 4 | Effect on the composition ($U_{\rm aud}'''$, $C=2^{4149}$) | **Unchanged** (§5). Tag 6 was not scheduled; Q2 forecloses ungated scheduling, Q1 open forecloses even $B=L$-gated scheduling, Q3 alone adds no coverage without (P-sound). $X10'$ stays open. |

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2; exactly $\varepsilon=1/20$; primitive circular singleton-fibre
truths of unknown $h\ge L\ge2$; estimator gets neither $h$ nor $B$; target
$N_A\le C N^*(B,L,\delta)$ uniformly; worst-case $O(nL)$).

Sources read at audited statements:
[near-periodic-band-506.md](near-periodic-band-506.md) with
[near-periodic-band-audit-506.md](near-periodic-band-audit-506.md) (Lemma MC,
Lemma RB, Theorem H2);
[near-periodic-band2-506.md](near-periodic-band2-506.md) with
[near-periodic-band2-audit-506.md](near-periodic-band2-audit-506.md)
(Theorem H2-close, Theorem BN at the mixture centre);
[near-periodic-noisy-506.md](near-periodic-noisy-506.md) with
[near-periodic-noisy-audit-506.md](near-periodic-noisy-audit-506.md)
(Theorem T under premise P1, Lemma REPRO, the reproduction refutation cell);
[near-periodic-remainder-506.md](near-periodic-remainder-506.md) (Theorem
D$'''$, residual classes R2-tie-amb-narrow$''$ and R2-amb-narrow$''$, Lemma CI,
Lemma 4.1$''$);
[near-periodic-marginal-fix-506.md](near-periodic-marginal-fix-506.md)
((P-$\Delta^*$), Lemma R$'$, Lemma 4.1$'$, §8 tilt cell);
[near-periodic-final-506.md](near-periodic-final-506.md) (`out_q` §4.1,
Theorems F/B/C, Lemma 3.1, Lemma 3.5, $H_{\rm div}$) with its audit repairs;
[near-periodic-open-pieces-506.md](near-periodic-open-pieces-506.md)
(tag-6 structural certificate, Definition P/V, amplification Theorem 2.1)
with its audit;
[composition3-promise-506.md](composition3-promise-506.md) (Definitions P/V,
$X10'$, Theorem 3.1$''$) with [composition3-audit-506.md](composition3-audit-506.md);
[shared-verify-composition-506.md](shared-verify-composition-506.md)
(shared `VERIFY_u`, tag 6) with its audit;
[full-read-bl-anchor-soundness-506.md](full-read-bl-anchor-soundness-506.md)
with [full-read-bl-anchor-soundness-audit-506.md](full-read-bl-anchor-soundness-audit-506.md)
(length-guard witnesses at $h=L+1$ for tags 7, 8, 11; tag 6 left OPEN there);
[full-read-length-guard-506.md](full-read-length-guard-506.md) (doubled family
$S_{L,b}=A^aCA^bC\in\mathcal C_{506}$, polynomial $N^*$ bounds at $B\le2L$)
with its audit;
[x9-word-soundness-506.md](x9-word-soundness-506.md) ($U_{\rm aud}'''$,
$C=2^{4149}$) with its audit.

Companion exact verifier:
[`verify_506_near_periodic_literal.py`](verify_506_near_periodic_literal.py)
(standard library only; integers and `Fraction`; no floats, no Monte Carlo;
recorded output in §6).

Labels: **proved** (argument here), **proved modulo imported** (uses an
audited imported theorem at its stated scope, named), **imported**,
**verified finite**, **open**.

## 1. Setting

Throughout $\varepsilon=1/20$, $K(a,a)=19/20$, $K(a,b)=1/60$ ($a\ne b$),
letters $A<C<G<T$, $t=\log_2(1/\delta)$, $u=\lceil\max(3,t)\rceil$,
$s=u+\ln L$, $H_{\max}=\sqrt{L/\ln L}$,
$H_{\rm div}=\{h:h\mid L,h<L,h\le H_{\max}\}$, $M_h=L/h$. The $B=L$ slice is
$h=L$: $S$ primitive circular of length $L$, every read a full noisy rotation.
For a realised post-normalisation reference $(h^*,T)$, $h^*\in H_{\rm div}$,
$M=M_{h^*}$: folds $n_{c,a}(\kappa)$, $M_T(\kappa)$,
$u^*=\arg\max M_T$, $\Delta^*$, exact total $D=D_{u^*}$, centre bars
$\bar n_{c,a}=\sum_\kappa p_\kappa n_{c,a}(\kappa)$ with
$p_\kappa=\Pr[\mathrm{sel}=\kappa]$ under the branch's **literal** argmax-score
selection, and $\bar V$, $\bar D$ as in the noisy note §1.

`out_q` (imported final-note §4.1, audited) declines unless: $h^*$ defined,
$V$ of minimal period exactly $h^*$ (post-normalisation), every bin top
frequency $\ge3/4$, every defect cap $\le M/4$, rounded total $=1$; then it
outputs the Lemma 3.5 rotation class and emits the tag-6 certificate
(payload $(h^*,V,c_0,a)$; `VERIFY_u` tag 6 is the structural check of
[shared-verify-composition-506.md](shared-verify-composition-506.md) §2,
$O(L)$ work, imported). Blocks are disjoint; extra reads are ignored
(imported §4.1). The final-note consensus block is $\lceil16Ls\rceil$; the
noisy note's Theorem T uses $\lceil64Ls\rceil$. §3 below works for either
($N\ge16Ls$ suffices there); §§2, 4 use $64Ls$.

Residual gates (imported remainder note §5, Theorem D$'''$ cases (i)–(vi)):
(i) is the global decline condition of imported Theorem 3.1 (some bin with
global top frequency $f^*_c$ satisfying
$g=M(3/4-f^*_c-1/60)-\frac32\sqrt{M\ln(4h^*)/2}>0$);
(v) is Lemma M's max-mean decline condition with a strict $\gamma>0$ whose
budget closes. **R2-amb-narrow$''$** is: (P-M1) at $u^*$ (unique majority in
every bin at $u^*$), $\neg$(i), $\neg$(P-$\Delta^*$) ($\Delta^*<\frac52\sqrt{L\ln L}$),
$\neg$QM (the quantitative margin $M(h^*-1)e^{-E}>1/100$ or the variance
analogue, $E$ as in remainder Lemma 4.1$''$), $\neg$(v), fold not
class-invariant. **R2-tie-amb-narrow$''$** replaces (P-M1) by a tie at $u^*$.

Definitions P/V are imported (composition3 §3.2): (P-sound) bounds
$\Pr[\texttt{out\_q}\text{ returns verified }(g,C), g\ne[S]]\le2^{-u}$ for
every $S\in\mathcal C_{506}$, $|S|\le B$, $n\ge C_0N^*(B,L,2^{-u})$.

## 2. Q1: literal selection — OPEN, with a conditional theorem and the exact missing step

### 2.1 Literal population quantities

Per consensus read let $g^{\rm sel}_{c,a}$ be the aligned bin-$c$ count of
letter $a$ under the literal selected class, $g^{\rm sel}\in[0,M]$. Write
$\mu^{\rm lit}_{c,a}=\mathbf E g^{\rm sel}_{c,a}$ and the population scaled
estimate $\zeta_{c,a}=(\mu^{\rm lit}_{c,a}-M/60)\cdot15/14$ (so
$\mathbf E z_{c,a}=\zeta_{c,a}$ for the empirical scaled counts $z$ of the
noisy note §1). The **tilt** is $\tau_{c,a}=\zeta_{c,a}-\bar n_{c,a}$.

Premise P1 (imported, noisy note §1) asserts the conditional law
$\mathbf E[g\mid\kappa]=M/60+(14/15)n_{c,a}(\kappa)$ with independent bin
indicators given $\kappa$, i.e. selection independent of the read letters
given its class. For literal argmax selection the selected class is a
function of the same letters, so conditioning on $\{\mathrm{sel}=\kappa\}$
biases the bin letters toward $T$: $\mu^{\rm lit}\ne\sum p_\kappa\mu_\kappa$
in general.

### 2.2 P1 fails literally in general (imported cell, recomputed)

The marginal-fix §8 cell ($L=2000$, $h^*=2$, $T=AC$, $\Delta^*=0$) proves,
for every tie-break, per-read tilt about both centres of absolute value
$\ge439/1350$ in $g$ units. Verifier [B] recomputes
$469/54-209/25=439/1350$ and the $z$-unit tilt
$\tau_z\ge(439/1350)(15/14)=439/1260>1/48$: no $1/48$-slack version of P1
holds for literal selection in general. **But** the cell is outside the
residual gates: bin 0 is tied ($[500,500,0,0]$), so (P-M1) fails, and
$f^*=1/2$ makes decline condition (i) fire (verifier [B]:
$M(3/4-f^*-1/60)=700/3>(3/2)\sqrt{M\ln8/2}$); the branch declines there by
the top gate (imported §8.4). So Q1 is not settled by that cell in either
direction.

### 2.3 Conditional Theorem T($1/48$): robust soundness under explicit literal premises

**Premises (per realised $(h^*,T)$, $h^*\in H_{\rm div}$, $M\ge\max(7h^*,118)$).**

* (TILT) $\max_{c,a}|\zeta_{c,a}-\bar n_{c,a}|\le1/48$;
* (CONC) at $N=\lceil64Ls\rceil$, with $\Pr[\mathrm{E1}_\zeta]\ge1-\delta/4$,
  $\Pr[\mathrm{E2}_\zeta]\ge1-\delta/2$, where
  $\mathrm{E1}_\zeta=\{\max|z-\zeta|\le M/16\}$ and
  $\mathrm{E2}_\zeta=\{\max|z-\zeta|\le\max(1/6,\zeta/8)\}$.

**Theorem T($1/48$) (proved here conditional on (TILT)+(CONC)).**
*On $\mathrm{E1}_\zeta\cap\mathrm{E2}_\zeta$ (probability $\ge1-3\delta/4$),
if `out_q` outputs then $D=1$ and the unique rounded-1 entry is the true
defect in $\bar V$ coordinates; hence the output is $[S]$.*

*Proof.* Adapt the noisy note's Theorem T proof verbatim with
$B=\bar n$ replaced via (TILT) and deviations centred at $\zeta$ via
(CONC). The changed points, with $\tau=1/48$ (all inequalities verified
finite in [D] on $h^*=1..5000$ with $M_0=\max(7h^*,118)$; for $h^*\ge17$,
$M_0=7h^*$ and each reduces to a linear inequality in $h^*$ as displayed):

*Step 1 ($\hat W=\bar V$).* Top gate gives $z_{c,\hat W_c}\ge11M/14$;
$\zeta_{c,\hat W_c}\ge81M/112$ on E1; centre top $\bar n\ge81M/112-\tau$,
other centre entries $\le31M/112+\tau$, their $\zeta\le31M/112+2\tau$,
$z\le31M/112+2\tau+M/16<11M/14$ since $50M/112>2\tau$ for $M\ge118$.

*Step 2 ($\bar D$ bound).* On output, non-$E^*$ off entries have
$\zeta\le2/3$ (split at $4/3$ as in the noisy note), hence
$\bar n\le2/3+\tau=11/16$; $E^*$ has $\bar n\le12/7+\tau=25/14$. Thus
$\bar D\le12/7+\tau+(3h^*-1)(2/3+\tau)=2h^*+22/21+3h^*\tau=:D_{\rm bar}$
(identity checked in [D]).

*Step 3 (Case B).* Entry $\bar n\ge(M-D)/h^*\ge(M-D_{\rm bar})/h^*$;
$M\ge7h^*$ gives $(M-D_{\rm bar})/h^*\ge7-2-1/16-22/(21h^*)\ge3.89$,
$\zeta\ge\bar n-\tau>12/7$, $z\ge7\zeta/8>3/2$: rounds $\ge3$,
contradicting $\hat R=1$.

*Step 4 (Case A).* PEN (imported) gives $\bar D\ge D+(1-p_0)(M-2D)$
($M\ge2D$; else $\bar D\ge M/2>D_{\rm bar}$ since
$M/2-D_{\rm bar}\ge23h^*/16-22/21>0$).
(i) $p_0\le1/2$: $\bar D\ge M/2>D_{\rm bar}$, same inequality.
(ii) Single pair, $D\ge3$: pair entry $\bar n\ge3p_0>3/2>11/16$, so it is
$E^*$ and $p_0\le(25/14)/3=25/42$, $1-p_0\ge17/42$;
$\bar D\ge(17M+24)/42>D_{\rm bar}$ (linear: difference
$\ge37h^*/48-10/21>0$ at $M\ge7h^*$).
(iii) $\ge2$ pairs: one non-$E^*$ entry $\bar n\ge p_0$, so $p_0\le11/16$;
$\bar D\ge(5/16)M+3/4>D_{\rm bar}$ (for $h^*\ge4$ at $M\ge7h^*$ difference
$\ge h^*/8-13/28>0$; for $h^*\le3$ use $M\ge118$; $h^*=1$ is vacuous since
$p_0=1$).
(iv) Single pair, $D=2$, $p_0>1/2$: pair entry $\bar n\ge2p_0>1>11/16$,
so it is $E^*$, $p_0\le25/28$, $1-p_0\ge3/28$. The cycle-cuts spill
(imported noisy §3(iv)) gives a second witness entry
$\bar n\ge p_\kappa(M-2)$ with $p_\kappa\le(11/16)/(M-2)$; summing,
$1-p_0\le(h^*-1)(11/16)/(M-2)<3/28$ (for $h^*\ge17$ this is
$308h^*-308<336h^*-96$; for $h^*\le16$ use $M\ge118$:
$15\cdot11/(16\cdot116)<3/28$ by $4620<5568$), contradiction.
(v) $D=1$: $1+(1-p_0)(M-2)\le D_{\rm bar}$, so
$1-p_0\le(33h^*/16+1/21)/(M-2)<5/16$ (for $h^*\ge17$:
$33h^*+16/21<35h^*-10$; for $h^*\le16$, $M\ge118$ gives
$\le33.05/116<5/16$), i.e. $p_0>2/3+\tau=11/16$. The true entry
$\bar n\ge p_0>11/16$ cannot be a non-$E^*$ entry, so it is $E^*$;
Lemma 3.5 (imported) applied to $(\bar V,T^*)$ gives $[S]$.
$D=0$ contradicts primitivity. $h^*=1$ has one class, so $\tau=0$ and
(CONC) is the noisy note's Lemma CONC. ∎

*Remark on (CONC).* (CONC) is a strong premise: the imported Lemma VAR
variance bound used P1's conditional independence, and range-only
Hoeffding ($N/M^2$ exponent) cannot give $1/6$ accuracy. Proving (CONC)
for literal selection needs a literal-specific concentration argument
(e.g. bounded differences with the cost of flipping the selected class
accounted for). This is part of the missing step, not a detail.

### 2.4 The residual gates are nonempty — and that family declines

Family ($M=10m$, $m\ge100$, $L=2M$, $h^*=2$, $T=AC$): even-position counts
$a=(0.8,0.2,0,0)M$, odd-position counts $b=(0.7,0.1,0.2,0)M$, arranged as
$A$/$C$ runs on even positions and $A$/$C$/$G$ runs on odd positions.
*Gates (proved; finite instance $L=2000$ in [C]).* $S$ is primitive: an
even shift would give a period of the even subsequence (runs $8m,2m$,
distinct lengths, so trivial) or of the odd subsequence (runs
$7m,m,2m$, distinct, so trivial); an odd shift maps the nonempty
$G$-set (odd positions) to even positions, which contain no $G$.
$M_T(0)=a_A+b_C=0.9M=M_T(1)=a_C+b_A$, so $\Delta^*=0$ ($\neg$(P-$\Delta^*$),
$\neg$QM since $E=0$). (P-M1) holds with margins $0.6M,0.5M$.
$f^*=0.8$ in both bins, and $3/4-0.8-1/60<0$, so $\neg$(i).
$\max_\kappa\mu_\kappa+\sqrt{h^*M/4}\ge M/60+(14/15)(0.8M)>3M/4$, so
$\neg$(v). The fold is not class-invariant ($a\ne b$). Hence every member
is in R2-amb-narrow$''$ (conditional on the realised pair $(2,AC)$, which
occurs with positive probability by the imported §8.1 argument; at
$L=2000$ the clean-tuple lag minimum is strict at $h=2$, verifier [C]).

*Population decline (proved).* For **any** selection distribution $p$,
centre bin-0 $C$-entry is $\bar n_{0,C}=p_0(0.2M)+p_1(0.1M)\ge0.1M$, and by
Cauchy–Schwarz per class with fixed-class variance $\le M/4$,
$|\zeta_{0,C}-\bar n_{0,C}|\le(15/14)\sqrt{M/4}\,(\sqrt{p_0}+\sqrt{p_1})
\le(15/14)\sqrt{M/2}=15\sqrt L/28$. For $m\ge100$,
$0.1M-15\sqrt L/28=m-(15/14)\sqrt{5m}>3/2$ (at $m=100$: $100-675/28>3/2$
by verifier [C] finite check $45^2\ge2000$; increasing in $m$). The
empirical bin-0 argmax is $A$ with probability $\to1$ (Hoeffding with
range $M$ and deviation $cM$ has exponent $\ge2Nc^2\to\infty$), so
$(0,C)$ is off-max with $\hat r_{0,C}\ge2$ eventually: rounded total
$\ne1$, decline (also $\hat V=(A,A)$ of period $1\ne2$ declines).
So this natural residual candidate does **not** refute soundness.

### 2.5 Why one-defect attempts leave the residual, and the borderline window

**Lemma (proved here).** *If $T$ is a rotation of the exact fold majority
$W$ at $u^*$ and $D\le M/4$, then $\Delta^*\ge2M-2D\ge3M/2$.*

*Proof.* $M_T(u^*)\ge L-D$. For $s\ne0$,
$M_T(u^*+s)\le L-Md_W(s)+D$ (matches outside the $Md_W(s)$ positions
where $W$ changes under shift $s$ require $s$-agreement; $S$ differs
from the $W$-periodic word at $\le D$ positions). $d_W(s)\ge2$: on each
cycle of $+s$, a nonconstant cycle has $\ge2$ changes, and some cycle is
nonconstant or $W$ is $s$-invariant, contradicting minimal period
$h^*$. ∎

Hence with $D=o(M)$, $E=( \frac{14}{15}\Delta^*)^2/(2(L+\Delta^*/3))
\approx\frac{392}{225}M^2/L\ge1.74\ln L$ (using $M^2/L\ge\ln L$ from
$h^*\le H_{\max}$), so $M(h^*-1)e^{-E}\le L\cdot L^{-1.74+o(1)}\to0$:
QM holds for large $L$ and the pair is in Theorem D$'''$(iii), not the
residual. The only exact-$T$ window that can stay residual is the
borderline $h^*\approx H_{\max}$ with $D\approx M/4$ (then
$\Delta^*\ge3M/2$ gives $E\approx0.98\ln L<\ln L$). There the centre
defect mass is $\bar D\ge D\approx M/4$, while the crude tilt bound
$|\zeta-\bar n|\le(15/14)\sqrt{M/4}\sum\sqrt{p_\kappa}\le(15/14)\sqrt L/2$
per entry summed over $3h^*$ entries is $O(h^*\sqrt L)\gg M/4$: too weak
to decide whether literal tilt can cancel the defect mass to a rounded
total of 1. That cancellation question is exactly the open step.

### 2.6 Verdict and exact missing statement

**Q1 is OPEN.** Neither a proof of (TILT)+(CONC) under the residual gates
nor a literal wrong-output cell in those gates is produced here; a failed
construction (§2.4) is not an impossibility proof, and nothing open is
called proved.

**(LIT) (exact missing statement).** *For every realised $(h^*,T)$ with
$h^*\in H_{\rm div}$ satisfying (P-M1) [resp. a tie, for R2-tie-amb$''$],
$\neg$(i), $\neg$(P-$\Delta^*$), $\neg$QM, $\neg$(v), non-class-invariant
fold, one of the following holds for literal argmax selection:*
*(a) (TILT) with $\tau=1/48$ and (CONC) hold at $N=\lceil64Ls\rceil$
(then Theorem T($1/48$) gives literal slice (P-sound) on that pair); or*
*(b) the population literal decision declines with constant margin:
$\zeta$ has a bin whose top entry is $<3/4$-frequency, or $\hat V(\zeta)$
is non-primitive, or $\sum_{a\ne\hat V_c}\mathrm{round}(\zeta_{c,a})\ne1$
with an entry at distance $\ge\eta>0$ from every rounding threshold
(then Hoeffding at deviation $\eta$ gives decline with probability
$\to1$ along the block sizes).*

Proving (LIT)(a) in general, or exhibiting a pair satisfying the gates
with $\zeta$ of rounded total 1, primitive $\hat V$, top $\ge3/4$, and
wrong output with probability $>1/8$ at $u=3$ for every finite $C_0$
(refuting (LIT)(b) and literal slice (P-sound)), would close Q1. The
borderline window of §2.5 ($h^*\approx H_{\max}$, $D\approx M/4$, exact
$T$) is the concrete place to look for either a proof that (b) holds
there or a refuting cell.

## 3. Q2: tag 6 against longer genomes — REFUTED

The tag-6 branch emits only length-$L$ words $g$ ($V$ repeated off one
position, $h^*\mid L$). For a truth with $h>L$ any emission is therefore
wrong. Full (P-sound) requires $\Pr[\text{wrong verified}]\le2^{-u}$ at
every $n\ge C_0N^*(B,L,2^{-u})$. We refute it for every finite $C_0$ at
$u=3$, in both ranges. The branch is the imported `out_q` (§4.1 final
note): selection block (Theorem F argmin; always some $h^*\in H_{\rm div}\ni1$),
seed block ($K=\lceil s\rceil$ reads, fold mod $h^*$, medoid, normalise
$h$ to the reference's minimal period), consensus block ($N\ge16Ls$ reads
in either spec), gates, output. Extra reads beyond the blocks are ignored
(imported), so the emission probability at fixed $(L,u)$ is independent
of $n$ once $n$ exceeds the block total; taking
$n=\max(\lceil C_0N^*(B,L,1/8)\rceil,\text{block total})$ is legitimate
with $N^*$ finite (explicit polynomial bounds imported below).

### 3.1 Witness A: $h=L+1$ (hence $h\in(L,L+o(L))$)

Let $L\ge2000$, $S=A^LC$, $h=L+1$, $B=h$.

*Membership (proved).* $S$ is primitive (one $C$). Singleton
$L$-spectrum fibre: the $h$ length-$L$ windows have $C$-count sum
$=L\cdot1$ (each position lies in exactly $L$ windows); a rival $T$ of
length $h$ with the same multiset has sum $=L\cdot c_T$, so $c_T=1$ and
$T=A^LC$ up to rotation. (Finite check at $L=400$: 401 distinct windows,
verifier [E].) More generally $A^{h-1}C$ with $h=L+k$, $1\le k=o(L)$,
is in $\mathcal C_{506}$ by the same counting; $k=1$ suffices below.

*Branch population.* Whatever $h^*$ the selection argmin returns, each
seed read folded mod $h^*$ has at most one clean $C$ per bin
($\le M/4$ defects from the all-$A$ majority), so by imported Lemma 3.1
(final note) each bin majority is $A$ except with probability
$\le e^{-M/8}$; union over $K$ reads and $h^*$ bins costs
$Kh^*e^{-M/8}\le L^{3/2}e^{-2\ln L}=L^{-1/2}\to0$
(using $K\le L$, $h^*\le\sqrt L$, $M\ge\sqrt{L\ln L}\ge16\ln L$ via
$L\ge256\ln L$ imported-bracket monotonicity; verifier [E]). The medoid
is $A^{h^*}$ w.h.p.; normalisation sets $h=1$. Consensus at $h=1$ (single
class, no selection tilt): expected clean $C$ per read is
$\rho=L/(L+1)\ge3/4$, so $\zeta_C=\rho$, $\zeta_G=\zeta_T=0$,
$\mathbf E g_A/L\to19/20>3/4$. Bernstein concentration (variance bound
$\mathrm{Var}(z_i)\le L/20$ and range $<2L$, verifier [E]; exponent
$\ge2s\to\infty$ at $N\ge16Ls$) gives, with probability $\to1$ as
$L\to\infty$ ($u=3$ fixed): $\hat W=A$ (period $1=h^*$), top frequency
$\ge3/4$, $\hat r_C=1\le L/4$, $\hat r_G=\hat r_T=0$, rounded total $1$
with entry $(0,C)$. The branch outputs the rotation class of
$A^{L-1}C$ with tag-6 payload $(1,A,0,C)$, accepted by `VERIFY_u`.
$|g|=L\ne h$: wrong verified emission.

*Quantifiers.* $N^*(L+1,L,1/8)\le36L^5$ (imported length-guard Theorem 2,
audited). For every finite $C_0$ choose $L$ large enough that the wrong
emission probability exceeds $1/8$ at $u=3$; set $B=L+1$,
$n=\max(\lceil C_0N^*\rceil,\text{block total})$. Then
$\Pr[\text{wrong verified}]>1/8=2^{-3}$ with $n\ge C_0N^*$: full
(P-sound) fails for this $C_0$. Since $C_0$ was arbitrary, it fails for
every finite $C_0$. The same argument with $\rho=L/(L+k)\to1$ covers any
fixed $k=o(L)$ family for large $L$.

### 3.2 Witness B: $h=2L$ (doubled family)

Let $L\ge2000$, $b=8$, $a=2L-2-b$, $S=A^aCA^bC$ ($|S|=2L$, two $C$'s),
$B=2L$. Membership $S\in\mathcal C_{506}$ is imported (length-guard
Lemma 4.1, audited: primitive, singleton fibre via the order-$(L-1)$
de Bruijn graph; finite primitivity/count check at $L=100$ in [E]).
Expected clean $C$ per length-$L$ window is $L\cdot2/(2L)=1$ exactly.
Seed bins have at most two clean $C$'s ($\le M/4$), so §3.1's seed and
normalisation argument is verbatim; consensus at $h=1$ has
$\zeta_C=1$ (interior, margins $1/2$), $\zeta_G=\zeta_T=0$, top $\to19/20$;
concentration as in §3.1. Wrong emission of $A^{L-1}C$ with probability
$\to1$. With $N^*(2L,L,1/8)\le160L^5$ (imported length-guard Theorem 2),
full (P-sound) fails at $h=2L$ for every finite $C_0$ by the same choice
of $L,n$.

### 3.3 Scope

Defeated: exactly the full (P-sound) clause of the tag-6 near-periodic
branch for $|S|>L$, in ranges $h=L+1$ (hence $(L,L+o(L))$) and $h=2L$,
for every finite $C_0$. Not defeated: the $B=L$ slice statement under P1
(Theorem T, imported conditional), (P-complete) on $H_q$ (§4), the
$O(nL)$ work bound, or tag 6's $O(L)$ check work (imported). No repair
gate is constructed; a repair would need a length guard of (GUARD) type
(imported open statement), which is not claimed here.

## 4. Q3: (P-complete) on $H_q$ without reproduction — PROVED modulo imported Theorems F/B

Home class (imported open-pieces §0, existential form):
$H_q=\{S: L\ge2000,\ q\mid L,\ 2q\le L,\ q\le H_{\max},\
S_x=V_{x\bmod q}\text{ off exactly one position},\ V\text{ of minimal
period }q\}$.

**Theorem (proved here modulo imported Theorems F/B/C at their audited
statements).** *For every $S\in H_q$, every $B\ge L$, every integer
$u\ge3$, and $n\ge N_q(u)=2448L(u+\ln L)$, the branch with consensus block
$\lceil64Ls\rceil$ returns a tag-6-verified rotation of $S$ with
probability $\ge1-2^{-u}$, in worst-case $O(nL)$ work. Hence
$N_q\le c_qN^*(B,L,2^{-u})$ with $c_q=2.448\times10^{11}$.*

*Route (no centre reproduction).* (1) Selection (imported Theorem F):
$h^*$ is a multiple of $q$ and $D_{h^*}\le2$ with probability
$\ge1-\delta_0/3$ at exponent $u_0$ (below); the fold at $h^*$ has
majority $V$ repeated and total defect $1\le M_{h^*}/4$, so Theorem B's
hypotheses hold. (2) Seed reference (imported Lemma 3.3): exact with
probability $\ge1-\delta_0/6$; normalisation collapses the repeated
majority to its minimal period $q$. (3) Alignment fraction
(imported, audit-repaired $K_*=\lceil hs\rceil$ bad reads allowed):
bias $K_*M_h$ below half the one-defect signal $(7/15)N$ — at
$N=64Ls$ the ratio is $\le15/224<1/2$ (verifier [F]; at $16Ls$ the
imported proof already closes, and increasing $N$ only improves every
budget). (4) Per-letter Bernstein (imported Lemma 3.4): deviation below
half the signal, so empirical rounding returns the exact defect profile,
total $1$; gates pass on the good event (imported final §4.3);
Lemma 3.5 (imported) outputs $[S]$. At no point is the centre decision
$\mathrm{round}(\bar n)$ reproduced: the argument proves the empirical
rounding equals the *exact fold* directly. (The noisy note's §4
reproduction cell uses an arbitrary non-literal $p$; under literal
exact-template alignment there $p$ concentrates on $u^*$, so it is not a
counterexample to this route.)

*Constants.* Base range $s\le16L-3$ (imported Theorem B work hypothesis
$K^2\le N_{\rm fold}$): selection $\le314Ls$ (imported) $+$ seeds
$\lceil s\rceil$ $+$ consensus $\lceil64Ls\rceil$ $\le384Ls$ for
$L\ge2000$, $s\ge10$ (verifier [F]), i.e.
$N_{\rm base}(u_0)=384L(u_0+\ln L)\le3.84\times10^{10}N^*(B,L,2^{-u_0})$
(imported $N^*\ge10^{-8}L(t+\ln L)$; general-$\delta$ display
$4.224\times10^{10}$ per the noisy audit repair, [F]).
Amplification to all $u\ge3$ (imported open-pieces argument with its
audit repair $u_0=\min(u,15L-2)$): if $u\le u_0$ run the base branch;
else $m=3\lceil u/u_0\rceil$ independent base blocks at exponent $u_0$,
canonicalise outputs (lex-min rotation, $O(L)$ each) and take a strict
majority class else abstain. Reads
$mN_{\rm base}(u_0)\le3(u/u_0+1)384L(u_0+\ln L)\le1152L\cdot\frac{17}8u
\le2448L(u+\ln L)$ using $\ln L\le u_0/16$ (via $L\ge256\ln L$, verifier
[F]); error $\le\Pr[\mathrm{Bin}(m,2^{-u_0})\ge m/2]
\le\exp(-mD(\frac12\|2^{-u_0}))\le2^{-(u+1)}$ since
$mD\ge\frac m2(u_0-2)\ln2$ and $\frac m2(u_0-2)\ge u+1$ for
$u>u_0\ge29998$ (verifier [F] coefficient check). Work: $m$ base runs
$O(nL)$ in total plus $O(mL)$ canonicalisation; decline paths are $O(1)$
after the header guard, and divisor enumeration $O(\sqrt L)=O(nL)$ on
the run path (imported accounting).

## 5. Q4: composition — unchanged

Current unconditional composition (imported x9-word Theorem 6.1, audited):
$U_{\rm aud}'''=\{L<400\}\cup R4\cup W_{R1}\cup H_{\gamma3}\cup W_{\rm band}
\cup H_7^2$ with $C=2^{4149}$; the near-periodic tag-6 branch is **not**
scheduled there. Effects of §§2–4:

* **§3 (Q2) changes the status of tag 6 from "partial/open" to
  "full (P-sound) refuted":** the branch cannot be scheduled ungated in
  any composition, since (P-sound) at the actual truth ($h=L+1$ or $2L$)
  fails for every finite $C_0$ and would void the selector union bound
  (composition3 X3$'$). No currently scheduled branch is affected.
* **§2 (Q1 open) forecloses the gated alternative:** scheduling tag 6 only
  when the dispatch certifies $B=L$ ($U<L$ under the promise, imported
  X1$'$(3)) would still need literal slice (P-sound); only the
  P1-conditional Theorem T is available, and P1 is false for literal
  selection in general (§2.2).
* **§4 (Q3) adds no coverage by itself:** (P-complete) on $H_q$ without
  (P-sound) does not meet the full-home-class condition of composition3
  Theorem 3.1$''$.
* **Hypothetical (not claimed):** if (LIT)(a) were proved, a $B=L$-gated
  tag-6 branch could be scheduled with $C_{0,\rm slice}=3.84\times10^{10}$,
  $c_q=2.448\times10^{11}$; $125\max(C_0,c_q)<2^{45}\ll2^{4148}$
  (verifier [G]) and $k$ would go $5\to6$ ($k+1\le7\le16$), so
  $C=2^{4149}$ would be unchanged and $U_{\rm aud}'''$ would grow by
  $H_q\cap\{L\ge2000\}$.

Therefore $U_{\rm aud}'''$ and $C=2^{4149}$ are **unchanged**, $X10'$
remains open, and no milestone is claimed. The tag-6 verifier itself
(work, structure) is untouched.

## 6. Finite verifier

`python3 docs/research/verify_506_near_periodic_literal.py` (standard
library only; exact; ~0.3 s). Recorded output:

```
[A] toolbox
[ok] [A] e >= 163/60 >= 27/10 (partial sum = 163/60)
[ok] [A] ln2 <= 7/10: 27^7 >= 2^10*10^7
[ok] [A] ln2000 <= 125/16: (27/10)^7*(1097/512) >= 2000
[ok] [A] 2000 = 256*(125/16) >= 256 ln2000 (bracket)
[B] Q1: imported tilt cell (marginal-fix Sec.8) arithmetic and gates
[ok] [B] tilt: 469/54 - 209/25 = 439/1350 per read (both centres, imported bounds)
[ok] [B] tilt in z units = 439/1260 > 1/48 (P1-style slack fails in general)
[ok] [B] tilt cell: f*=1/2, M(3/4-f*-1/60)=700/3 > (3/2)*39 >= (3/2)sqrt(1500) (39^2=1521>=1500>=M ln8/2 via ln8<=3)
[ok] [B] 39^2 = 1521 >= 1500 (sqrt bound, exact)
[C] Q1: residual-gate family at L=2000 (h*=2, T=AC)
[ok] [C] S primitive (no proper period divides)
[ok] [C] folds a=[800, 200, 0, 0], b=[700, 100, 200, 0]
[ok] [C] M_T(0)=900, M_T(1)=900, Delta*=0 (not(P-Delta*), not QM since E=0)
[ok] [C] (P-M1) holds at both classes (unique majorities, margins 600 and 500)
[ok] [C] exact folded total D = 500 >= 2
[ok] [C] global top f*=4/5 in both bins: decline condition (i) fails (first term negative)
[ok] [C] Lemma M fails: max mu = 2290/3, +sqrt(500) > 2290/3+22 > 750 = 3M/4
[ok] [C] fold profile not class-invariant (a != b)
[ok] [C] centre bars (p=1/2): bin0=[Fraction(750, 1), Fraction(150, 1), Fraction(100, 1), Fraction(0, 1)], min off entry = 100
[ok] [C] crude tilt bound: |zeta-nbar| <= 15 sqrt(L)/28 < 675/28 < 25 < 100-3/2, so zeta_off > 3/2 (population total != 1: decline)
[ok] [C] lag disagreements {1: 599, 2: 5, 4: 10, 5: 599, 8: 20, 10: 25, 16: 40}: strict unique minimum at h*=2
[D] Q1: Theorem T(tau=1/48) inequalities (grid h=1..5000, M0=max(7h,118))
[ok] [D] all Theorem T(1/48) inequalities on grid h=1..5000 (bad=[])
[ok] [D] defect-pair identifications: 3p0>3/2>11/16 and 2p0>1>11/16 for p0>1/2 (11/16=2/3+1/48)
[E] Q2: longer-genome witnesses
[ok] [E] S=A^400 C (h=401=L+1) primitive
[ok] [E] 401 distinct length-400 windows, sum of C-counts = 400 = L*1 (singleton fibre by counting: rival has exactly one C)
[ok] [E] rho=L/(L+1)=400/401 >= 3/4 (margin >=1/4 to threshold 1/2)
[ok] [E] doubled S=A^190 C A^8 C (h=200=2L) primitive
[ok] [E] doubled: sum of C-counts over 2L windows = 200 = L*2, rho = L*2/(2L) = 1 (interior)
[ok] [E] seed: 2000 >= 256 ln2000 (bracket); L/lnL increasing for L>e (text)
[ok] [E] seed: L^{-1/2} <= 1/44 for L>=2000 (Kh*exp(-M/8) <= L^{-1/2})
[ok] [E] consensus: Var(z_i) <= (225/196)(L/60+3) <= L/20 for L>=2000 (coefficient + constant, linear)
[ok] [E] consensus exponent >= (30/13)s >= 2s at N>=16Ls, dev 1/4 (union over letters -> 0 as s->oo)
[ok] [E] argmax/top exponent: denom <= L^2/3 for L>=60, exponent >= (192/25)s >= 2s
[F] Q3: completeness constants (exact-reference route, consensus 64Ls)
[ok] [F] reads: 314Ls + seeds + 64Ls <= 384Ls for L>=2000, s>=10 (2sqrt(L)<=90 at 2000; algebra in text)
[ok] [F] c_base = 384*10^8 at delta=2^-u
[ok] [F] general-delta constant 4.224*10^10 = 384*(11/10)*10^8 (t+lnL>=10)
[ok] [F] amplification: 3*384*(17/8) = 2448 (reads <= 2448 L(u+lnL))
[ok] [F] amplification error: (1/2-3/u0) >= 1/4 for u0=15L-2>=29998, so m*D >= (u+1)ln2 (algebra in text)
[ok] [F] alignment-fraction bias ratio at 64Ls: 15/224 < 1/2 (audit-repaired K*=ceil(hs))
[G] composition constants
[ok] [G] 125*c_q(NP) = 125*2.448e11 < 2^45 <= 2^4148
[ok] [G] 125*C0(NP slice, P1) < 2^43 <= 2^4148
[ok] [G] k+1 <= 7 <= 16 after hypothetical gated NP addition (union bound slack intact)
OK: all near-periodic literal checks passed
```

The finite checks are evidence for the displayed instances and
inequalities; the all-parameter statements are the arguments above.

## 7. Limitations

* Q1 is open: (LIT) is neither proved nor refuted. The §2.4 family
  declining is one family, not a soundness proof.
* Q3 is proved modulo imported Theorems F/B at their audited statements
  (with the consensus constant updated $16\to64$ and budgets checked
  monotone); Theorem B is not re-proved here.
* Q2 refutes the tag-6 branch as defined (imported `out_q` spec) against
  $|S|>L$ truths. It is not an impossibility proof for other branches or
  for a guarded tag-6 branch, and claims no general lower bound.
* Constants are inherited and crude; $L<2000$ is outside the near-periodic
  branch. No length selector, no milestone completion, no Lean.

## 8. Ledger

* **Question.** (1) Literal argmax selection vs P1 under R2-amb$''$ gates:
  prove P1/weaker premise giving Theorem T, or a literal wrong-output cell
  with probability $>1/8$ for every finite constant. (2) Tag 6 full
  (P-sound) for $h\in(L,L+o(L))$ and $h=2L$: proof or witness. (3)
  (P-complete) on the band home class without exact reproduction, explicit
  constants, $O(nL)$. (4) Effect on $U_{\rm aud}'''$, $C=2^{4149}$.
* **Result.** (1) **OPEN** with exact missing statement (LIT) (§2.6):
  P1 is false literally in general (tilt $\ge439/1260$ in $z$, imported
  cell outside the residual gates); Theorem T($1/48$) proved conditional
  on (TILT)+(CONC) (§2.3); residual gates are nonempty (§2.4 family) and
  that family declines; one-defect exact-$T$ attempts leave the residual
  except in the borderline window $h^*\approx H_{\max}$, $D\approx M/4$
  (§2.5). (2) **REFUTED for every finite $C_0$** (§3): $A^LC$ at $h=L+1$
  and $A^{2L-10}CA^8C$ at $h=2L$ force wrong tag-6 emission with
  probability $\to1$. (3) **PROVED modulo imported Theorems F/B** (§4):
  exact-reference route, $N_q=2448L(u+\ln L)$, $c_q=2.448\times10^{11}$,
  $O(nL)$, no centre reproduction used. (4) **Unchanged**: $U_{\rm aud}'''$
  and $C=2^{4149}$; tag 6 remains unscheduled (ungated scheduling now
  refuted, gated scheduling blocked by Q1); $X10'$ open (§5).
* **Epistemic class.** Analytical research note with exact finite
  verification. Theorem T($1/48$) (conditional), the §2.5 lemma, the §2.4
  gate/decline analysis, §3's refutation (modulo imported Lemma 3.1 and
  $N^*$ bounds), and §4's theorem (modulo imported Theorems F/B/C) are
  argued here; Lemma S/MC/PEN, Theorems BN/G, Lemma R$'$, the tilt cell,
  $N^*$ envelopes and the doubled-family membership are imported at
  audited statements. Q1's (LIT) is labelled open.
* **Assumptions.** Exactly $\varepsilon=1/20$; scope lock of
  joint-input-linear-goal-506.md; $L\ge2000$ for the near-periodic branch;
  Definition P/V; imported `out_q` spec (disjoint blocks, extra reads
  ignored, normalisation); $u\ge3$.
* **Evidence.** Proofs §§2–5; verifier output §6 (tilt arithmetic,
  residual family at $L=2000$, Theorem T($1/48$) grid $h^*\le5000$,
  witness windows/counts, Bernstein/seed exponents, Q3 constants,
  composition bookkeeping).
* **Failed approaches.** Perturbing the §8 tilt cell to restore (P-M1)
  and break (i) while keeping $\Delta^*=0$ (§2.4): gates are restored but
  the branch declines by centre defect mass $\gg$ tilt. One-defect
  exact-$T$ cells: $\Delta^*\ge2M-2D$ forces QM/(P-$\Delta^*$) outside
  the residual (§2.5). Routing completeness through centre reproduction:
  refuted in the noisy note §4 (arbitrary-$p$ cell); the §4 route here
  avoids reproduction entirely.
* **Recommended next packet.** (i) Independent audit of this note
  (Theorem T($1/48$) adaptation, §2.4 primitivity/gates, §3 concentration
  constants, §4 constant updates). (ii) Resolve (LIT) in the borderline
  window $h^*\approx H_{\max}$, $D\approx M/4$: prove literal tilt +
  concentration under the residual gates, or build a wrong-output cell
  there. (iii) A length guard (GUARD) would be needed for any gated
  tag-6 scheduling at $B>L$; Q2 shows spectrum/fold-only guards of the
  present form cannot work.
* **Branch and commit.** `research/506-s49-npnext-20261212`, based on
  `origin/optimal-noisy` at `6bbc3546`; verifier committed at `e9dde9c5`,
  this note committed on the branch (see `git log`). Not merged.
