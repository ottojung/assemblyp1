# Near-periodic corner: R2-tie closed under score margin, R2-amb existence with a max-mean decline, and the exact remainder (#506 milestone 2, B = L slice, h = L)

Status: **research note, new result; audited PASS (near-periodic-corner-audit-506.md, ba7ba4b) with minor repairs: Theorem E's displayed step must apply Lemma N's argument to E mu_sel, Lemma M needs gamma = 10 for strictness, and one recorded verifier line is stale; no (P-complete) class is discharged. Session 49, 2026-12-12, branch
`research/506-s49-npcorner-20261212`, base `origin/optimal-noisy`.**
No Lean, no merge, no manuscript or slide change. This note works only on
the $B=L$ branch ($h=L$) at exactly $\varepsilon=1/20$. It does not solve
milestone 2, does not discharge $X10'$, and claims no general lower bound.
A failed construction is not an impossibility proof.

**Headline results.** (1) **Theorem E (proved): the whole R2-tie-conc
subcase closes.** A realised pair with a tied bin at $u^*$ and
$(\mathrm{P}\text{-}\Delta^*)$ is declined by the unchanged `out_q`
with probability $\ge1-\delta/C_0$ (same $C_0$, same ceiling, same
$O(nL)$); correct output is impossible there ($D_{u^*}\ge M/2\gg1$).
This covers the fix note's tie cell. (2) **R2-amb exists as a realisable
cell with a unique majority at $u^*$ and case (i) failing (proved,
explicit).** The sym cell ($L=2000$, $h^*=2$, $T=AC$, shifted
$A^{750}C^{250}$ blocks) has $\Delta^*=0$, unique majorities, global
$f^*=3/4$ so case (i) fails, and $(h^*,T)$ occurs with positive
probability. (3) **Lemma M (proved): a selection-free max-mean decline.**
If some bin's worst-class letter mean plus $\sqrt{h^*M/4}$ sits below
the $3/4$ gate with a budgeted margin, `out_q` declines — no selection
premise at all. It closes the sym cell and a realisable R2-tie-amb cell
(tamb), both $O(nL)$ at $N\le3\cdot10^9N^*$. (4) **The remainder is
nonempty and realisable (proved, explicit):** a high-fold R2-amb cell
(rem, $f^*=0.9$) where Lemma M honestly does not apply; its decline is
**open**. (5) **Theorem D$''$** restates the near-periodic theorem with
the two new cases; the unsafe realised-pair set shrinks to the
flat-selection high-fold remainder. **No truth-class (P-complete) of
$X10'$ at $B=L$ is discharged** (all new results are decline-side);
the exhibit truths lie outside every branch with proved verified-form
completeness, so the packet's second horn is unsatisfiable in the
current interface (stated as a rigorous obstruction, not a lower bound).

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
[near-periodic-marginal-fix-506.md](near-periodic-marginal-fix-506.md)
with
[near-periodic-marginal-fix-audit-506.md](near-periodic-marginal-fix-audit-506.md)
(Theorems A, C$'$, D$'$; Lemmas R$'$, 4.1$'$; the tie cell; the
§8 (P-mean) refutation cell, which the audit places in case (i), not
R2-amb; the $D_{u^*}=1$-vacuous-in-(i) clarification used in §6);
[near-periodic-marginal-506.md](near-periodic-marginal-506.md) with
[near-periodic-marginal-audit-506.md](near-periodic-marginal-audit-506.md);
[near-periodic-decline-506.md](near-periodic-decline-506.md) with
[near-periodic-decline-audit-506.md](near-periodic-decline-audit-506.md)
(Theorem 3.1 under (H-GAP), $C_0=331\times10^8$, read ceiling);
[near-periodic-align-506.md](near-periodic-align-506.md) with
[near-periodic-align-audit-506.md](near-periodic-align-audit-506.md);
[near-periodic-open-pieces-506.md](near-periodic-open-pieces-506.md) with
[near-periodic-open-pieces-audit-506.md](near-periodic-open-pieces-audit-506.md)
(Lemma 3.1 expectation $\mu=M/60+(14/15)n$, used in §2);
[near-periodic-final-506.md](near-periodic-final-506.md) with
[near-periodic-final-audit-506.md](near-periodic-final-audit-506.md)
(`out_q` gates of §4.1, Lemma 3.5, Theorem F front end, $H_{\rm div}$);
[near-periodic-full-read-506.md](near-periodic-full-read-506.md) with
[near-periodic-full-read-audit-506.md](near-periodic-full-read-audit-506.md)
($h=L$ read law);
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (Definitions P/V,
$X10'$, Remark 3.3$''$);
[shared-verify-composition-506.md](shared-verify-composition-506.md) with
[shared-verify-composition-audit-506.md](shared-verify-composition-audit-506.md)
(tag-6 NP certificate, $H_V$, Corollary 4.5);
[full-read-bl-certificate-506.md](full-read-bl-certificate-506.md) with
[full-read-bl-certificate-audit-506.md](full-read-bl-certificate-audit-506.md);
[full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md)
($10^{-8}L(t+\ln L)\le N^\*(L,L,\delta)$, used in §5);
[full-read-blocks-506.md](full-read-blocks-506.md)
(four-block/excursion shapes, used in §7);
[middle-band-certified-audit-506.md](middle-band-certified-audit-506.md)
(Definition P, used in §7).

Companion bounded verifier:
[`verify_506_near_periodic_corner.py`](verify_506_near_periodic_corner.py)
(standard library only; exact integer and `Fraction` arithmetic, no
Monte Carlo). Recorded output in §8.

Labels: **proved** (written argument), **verified finite** (exact bounded
computation, evidence only), **imported** (proved in an accepted note),
**open**, **conjecture** (labelled, one-way).

## 0. Result summary

| Item | Verdict |
|---|---|
| Lemma N (Cauchy–Schwarz selection noise $\le\sqrt{h^\*M/4}$) | **proved** (§2) |
| Theorem E: tied at $u^*$ + $(\mathrm{P}\text{-}\Delta^*)$ $\Rightarrow$ decline | **proved** (§3); fix-note tie cell covered (verified finite) |
| R2-amb realisable cell, unique majority at $u^*$, case (i) fails (sym) | **proved + verified finite** (§4) |
| R2-tie-amb realisable cell (tamb) | **proved + verified finite** (§4) |
| Lemma M (max-mean decline, no selection premise) + sym/tamb decline | **proved + verified finite** (§5) |
| Remainder realisable cell (rem, high-fold, Lemma M inapplicable) | **proved + verified finite**; its decline **open** (§5) |
| Theorem D$''$ with cases (i)(ii)(iii$'$)(iv)(v); exact remainder | **proved conditional + honest open list** (§6) |
| $X10'$ (P-complete) at $B=L$ discharged | **none** (decline-side only); obstruction stated (§7) |

## 1. Setting and imports

Throughout $\varepsilon=1/20$, $K(a,a)=19/20$, $K(a,b)=1/60$ ($a\ne b$),
$t=\log_2(1/\delta)$, $u=\lceil\max(3,t)\rceil$, $s=u+\ln L$,
$H_{\max}=\sqrt{L/\ln L}$,
$H_{\rm div}=\{h:h\mid L,\ h<L,\ h\le H_{\max}\}$ ($|H_{\rm div}|\le2\sqrt L$),
$M_h=L/h$, $C_0=331\times10^8$. The truth slice is $h=B=L$: $S$
primitive circular of length $L$ (primitivity gives the singleton
own-length $L$-spectrum fibre at $h=L$, per the fix audit §4.1); every
read is a full noisy rotation of $S$ (imported read law). At realised
$h^*=2$ with $T=AC$, class $0$ folds are (evens, odds) and class $1$
swaps the bins; $M_T(\kappa)$ and $u^*$ are as in the fix note §2.2;
$n_{c,a}(\kappa)$ are the fold counts. For fixed class $\kappa$ the
per-read aligned bin-$c$ count of $a$ has mean
$\mu_\kappa(c,a)=M/60+(14/15)n_{c,a}(\kappa)$ (imported Lemma 3.1).
`out_q` is the imported branch (final note §4.1): if $L<2000$ or
$n<\lceil CLs\rceil$ decline; else selection, seed ($K=\lceil s\rceil$),
consensus ($N=\lceil16Ls\rceil$) blocks, all disjoint; decline (fixed
word, no certificate) unless **all** hold: $h^*$ defined; $V$ of minimal
period exactly $h^*$; every bin top frequency $\ge3/4$; every class
defect cap $\le M/4$; rounded total $==1$. Work is worst-case $O(nL)$
(imported). The consensus reads are iid given the selection/seed blocks
(imported leave-block-out). Standard toolbox (imported, as in the fix
note §1): Hoeffding; $1-x\le e^{-x}$; $e\ge27/10$; $\ln2\le7/10$;
$\ln L\ge7$, $\ln2000\le8$, $\ln331\le6$, $\ln10\le12/5$ for $L\ge2000$
(all rechecked exactly in verifier [A]); hence $\ln C_0\le26$.

## 2. Selection-noise lemma (proved)

**Lemma N (proved).** Fix realised $(h^\*,T)$. For the consensus block
and any bin $c$ and letter $a$, with $g$ one read's aligned bin-$c$
count of $a$ under its selected shift and
$\mu_{\rm sel}$ the fixed-class mean at the selected shift,
$$
\mathbf E\,C[c][a]/N\ \le\ \max_\kappa\mu_\kappa(c,a)+\sqrt{h^\*M/4}\,.
$$
The bound holds for every tie-breaking rule, with no premise on
selection, folds, or scores.

*Proof.* $\mathbf E\,g_{\rm sel}=\mathbf E\,\mu_{\rm sel}
+\mathbf E\,[g_{\rm sel}-\mu_{\rm sel}]
\le\max_\kappa\mu_\kappa+\sqrt{\mathbf E\,(g_{\rm sel}-\mu_{\rm sel})^2}$
(Jensen). Now
$(g_{\rm sel}-\mu_{\rm sel})^2
=\sum_\kappa(g_\kappa-\mu_\kappa)^2\mathbf1_{\{{\rm sel}=\kappa\}}$,
so the expectation is
$\le\sum_\kappa\mathbf E\,(g_\kappa-\mu_\kappa)^2
=\sum_\kappa{\rm Var}(g_\kappa)\le h^\*M/4$: under fixed class $\kappa$,
$g_\kappa$ is a sum of $M$ independent Bernoulli indicators (fixed
shift, coordinatewise noise), variance $\le M/4$. ∎

Remark. Lemma N upper-bounds the *mean* below a gate; it cannot support
rounding (the $\sqrt{h^\*M/4}$ envelope dwarfs the one-defect signal).
All new decline arguments route through gate *failures* with large
margins, never through rounding. This is why §8's pair-covariance
machinery is not extended here: upper bounds do not need it.

## 3. R2-tie with score margin closes (proved)

**Theorem E (proved).** Fix realised $(h^\*,T)$ with $h^\*\ge2$
satisfying $(\mathrm{P}\text{-}\Delta^*)$, and suppose some bin $c_0$ is
tied at $u^*$ (no unique majority; (P-M1) fails there). Then `out_q`
declines with probability at least $1-\delta/C_0$ at consensus size
$N=\lceil16Ls\rceil$ in the inherited $O(nL)$ work, for every
tie-breaking rule. Correct output is impossible on such pairs.

*Proof.* Tied $c_0$ at $u^*$ gives
$n_{c_0,a}(u^*)\le M/2$ for every $a$ (a top count above $M/2$ is
unique), so
$\mu_{u^*}(c_0,a)\le M/60+(14/15)M/2=29M/60$ for every $a$, and
$D_{u^*}\ge M/2\ge59$ (imported $M\ge118$), so the pair is wrong and
decline is the correct decision. By imported Lemma 4.1$'$,
$\Pr[{\rm sel}\ne u^*]\le(h^\*-1)e^{-E}$ with
$M(h^\*-1)e^{-E}\le M/100$, so
$\mathbf E\,\mu_{\rm sel}\le\mu_{u^*}+M/100$. With Lemma N,
$\mathbf E\,C[c_0][a]/N\le29M/60+M/100+\sqrt{h^\*M/4}$ for every $a$.
Since $h^{\*2}\le L/\ln L$ and $\ln L\ge7$,
$\sqrt{h^\*M}/(2M)=\sqrt{h^{\*2}/L}/2\le1/(2\sqrt{\ln L})\le1/(2\sqrt7)
<189/1000$ (exact: $10^6\le378^2\cdot7$, verifier [A]). Hence with
$\gamma/M\ge3/4-29/60-1/100-189/1000=203/3000$,
Hoeffding over the $N$ iid $[0,M]$ read counts gives, per letter,
$\Pr[C[c_0][a]\ge3MN/4]\le\exp(-2N(\gamma/M)^2)$; union over the $4$
letters. The budget
$2\cdot16L(u+7)(203/3000)^2\ge t\ln2+\ln C_0+\ln4$ holds for all
$L\ge2000$, $u\ge3$ (verifier [F]: base $659344/225\ge59/2$ at
$(2000,3)$, $u$-slope $\ge7/10$, $L$-monotone). So bin $c_0$'s top is
below $3/4$ with probability $\ge1-\delta/C_0$, and the top gate (which
needs every bin $\ge3/4$) fails. No new computation is added: the
estimator uses only the reads, $L$, $\delta$ (neither $h$ nor $B$);
$u^*$ is analysis-side only. ∎

**Covered instance (verified finite).** The fix note's tie cell
($L=2000$, $h^*=2$, $T=AC$, evens $A^{500}C^{500}$, odds all $A$)
recomputes to $M_T=(500,1500)$ ($u^*=1$, $\Delta^*=1000$ with
$1000^2\ge25\cdot2000\cdot8/4$, so $(\mathrm{P}\text{-}\Delta^*)$
holds), bin $1$ tied at $u^*$, global $f^*=1$ (case (i) fails),
$D_{u^*}=500\ge2$ (verifier [B][D]). Theorem E declines it. Its
realisability ($(h^*,T)=(2,AC)$ with positive probability) is certified
in §4 below. This is the R2-tie-conc subcase, now closed in general
(any $h^*\ge2$, any $T$).

## 4. Exhibits: realisable R2-amb, R2-tie-amb, and remainder cells (proved)

All three words below are length $L=2000$ over $\{A,C,G\}$,
primitive by brute force over proper divisors (verifier [B]), hence in
$\mathcal C_{506}$.

* **sym (R2-amb).** Evens $A^{750}C^{250}$ (positions $0,\dots,1498$ $A$,
  $1500,\dots,1998$ $C$); odds $C^{250}A^{750}$ ($1,\dots,499$ $C$,
  $501,\dots,1999$ $A$). Folds (both classes): bins $[750,250,0,0]$;
  $M_T=(1000,1000)$, $\Delta^*=0$; unique $A$-majorities ((P-M1) holds);
  global $f^*=3/4$ with $M(3/4-f^*-1/60)=-50/3<0$, so the (H-GAP) gap
  condition fails for every bin (case (i) fails); $D=500\ge2$.
* **tamb (R2-tie-amb).** Evens $A^{500}G^{500}$; odds $A^{750}C^{250}$.
  $M_T=(750,750)$, $\Delta^*=0$; bin $0$ tied $A/G$ at every maximiser
  ((P-M1) fails); global $f^*=3/4$, gap $<0$ (case (i) fails);
  $D=750\ge2$.
* **rem (high-fold remainder).** Evens $A^{900}C^{100}$; odds
  $C^{100}A^{900}$ (shifted blocks). $M_T=(1000,1000)$, $\Delta^*=0$;
  unique $A$-majorities $900/100$ ((P-M1) holds); global $f^*=0.9$,
  gap $<0$ (case (i) fails); $D=200\ge2$. Lemma M does **not** apply
  ($\max\mu+45/2=856\frac23+22.5>750$, verifier [E]).

**Realisability (proved per cell).** For each cell,
$n_{\rm dis}(h)=\#\{x:S_x\ne S_{x+h}\}$ over the imported
$H_{\rm div}=\{1,2,4,5,8,10,16\}$ is strictly minimal at $h=2$
(verifier [B]: sym $(1000,4,8,996,16,20,32)$; tamb
$(1001,4,8,1003,16,20,32)$; rem $(400,4,8,396,16,20,32)$; note
$2\in H_{\rm div}$ since $2\mid L$ and $4\le L/\ln L$ from $\ln L\le8$).
On the all-clean-selection-reads tuple the front-end value at $h$ is
$Z_h(S)=(900\,n_{\rm dis}(h)-87L)/784$ (exact inverse-channel
counting: agreeing positions contribute $-87/784$, disagreeing
$813/784$), strictly increasing in $n_{\rm dis}(h)$, so the argmin is
at $h=2$ on that tuple, which has positive probability
$((1/L)(19/20)^L)^{n_{\rm sel}}>0$, so $h^*=2$ there. All seed reads equal to $(AC)^{1000}$ (positive
probability) fold to template $(A,C)$ of minimal period $2$
(verifier [C]), whose medoid is $(A,C)$ and whose normalisation keeps
$h^*=2$. The blocks are independent, so
$\Pr[h^*=2\wedge T=AC]>0$ for every exhibit. The same argument certifies
the tie cell of §3. Tied score maxima are broken arbitrarily; all
statements hold for every tie-breaking rule.

Packet question 2, first half, is answered: realisable cells with a
unique majority at $u^*$ and case (i) failing exist (sym; rem is a
second one).

## 5. Max-mean decline and the $O(nL)$ decoder for sym/tamb (proved)

**Lemma M (proved).** Fix realised $(h^\*,T)$ with $h^\*\ge2$ (no
selection, fold, or score premise). If some bin $c$ satisfies
$\max_\kappa\mu_\kappa(c,a)+\sqrt{h^\*M/4}<3M/4-\gamma$ for every $a$
with $\gamma>0$, then bin $c$'s empirical top is below $3/4$ except
with probability at most $4\exp(-2N\gamma^2/M^2)$. If moreover
$4\exp(-2N\gamma^2/M^2)\le\delta/C_0$, `out_q` declines with
probability at least $1-\delta/C_0$ (top gate fails), in the inherited
$O(nL)$ work.

*Proof.* Lemma N bounds each letter mean; Hoeffding over the $N$ iid
$[0,M]$ read counts per letter; union over $4$ letters. ∎

**Application (proved + verified finite).** At $h^*=2$, $M=1000$,
$\sqrt{h^\*M/4}=\sqrt{500}<45/2$ (exact, verifier [A]). For sym and
tamb the worst slot is letter $A$ with
$\max\mu=2150/3$ ($n=750$), so the mean is $\le2150/3+45/2=4435/6<750$
with $\gamma=65/6$ (verifier [E]); the Hoeffding budget closes for all
$u\ge3$ at $L=2000$ (base $676/9\ge59/2$, slope $338/45\ge7/10$).
Both cells have $D\ge2$ (verifier [D]), so decline is the correct
decision, at consensus size $N=\lceil16Ls\rceil$ with
$N\le3\cdot10^9N^\*(B,L,\delta)$ at $B=L$ (exact envelope, verifier
[G]: $s\le t+1+\ln L$, $N^\*\ge10^{-8}L(t+\ln L)$ imported). The
decision procedure is the unchanged `out_q` (no new reads, no new
arithmetic, neither $h$ nor $B$ used); the proof is the new content.
Constants are absolute.

The rem cell is the honest boundary: same $\Delta^*=0$ flatness and
realisability, but a $900$-count global top pushes its max-mean above
the gate, so neither Theorem E (no tie at issue... precisely: (P-M1)
holds and $\Delta^*=0$, so Theorem E's tie hypothesis fails too) nor
Lemma M fires. Its decline-or-correct status is **open**. The open
remainder is therefore nonempty and realisable — ruling it out is
impossible, and no wrong output of `out_q` on it is exhibited here.

## 6. What Theorem D$'$ becomes (proved conditional + exact remainder)

**Theorem D$''$ (proved).** On the $B=L$ slice at $\varepsilon=1/20$,
let $(h^\*,T)$ be realised with $h^\*\in H_{\rm div}$ and $u^*$ as in
fix-note §2.2. If any one of

* (i) some bin satisfies imported decline Theorem 3.1's gap condition
  with the **global** $f^*$ (decline-only: the $D_{u^*}=1$ correct-output
  clause is vacuous here, since $D_{u^*}=1$ forces a bin count $M-1$ and
  hence global $f^*\ge(M-1)/M\ge3/4>41/60$ at $M\ge4$, contradicting
  $g>0$ — fix-audit §3.3 clarification);
* (ii) $h^*=1$ (imported Theorem A; every fold, no premise);
* (iii$'$) $(\mathrm{P}\text{-}\Delta^*)$ and (P-M1) at $u^*$ (imported
  Theorem C$'$; non-vacuous by $M_1$);
* (iv) some bin tied at $u^*$ and $(\mathrm{P}\text{-}\Delta^*)$
  (Theorem E; non-vacuous by the tie cell, §3);
* (v) some bin $c$ with
  $\max_{\kappa,a}\mu_\kappa(c,a)+\sqrt{h^\*M/4}$ below the $3/4$ gate
  with a budgeted margin (Lemma M; non-vacuous by sym and tamb, §5);

then `out_q` declines when the realised exact total $D_{u^*}\ge2$ and
returns a rotation of $S$ when $D_{u^*}=1$, with probability at least
$1-\delta/C_0$ at consensus size $N=\lceil16Ls\rceil$ (inside
$331Ls+2\sqrt L+s+2$) in the inherited worst-case $O(nL)$ word-RAM
work, for every tie-breaking rule.

*Proof.* (i)–(iii$'$) imported; (iv) Theorem E; (v) Lemma M for the
decline half. Correct-output vacuity: (i) is decline-only by the
fix-audit §3.3 argument above; (iv) forces
$D_{u^*}\ge M/2\ge59>1$ (tied bin); (v) forces $D_{u^*}\ge2$ as well,
since its witnessed bin $c$ has every realised letter count
$n<M(3/4-1/60)(15/14)=11M/14$ (from $\mu<3M/4$), hence at least
$3M/14\ge25$ defects at $M\ge118$. So the $D_{u^*}=1$ correct-output
clause is discharged by (ii)/(iii$'$) only, via their imported gate
analyses (top/cap gates pass at defect count $1\le M/4$; $V$-period
gate either passes with correct output by imported Lemma 3.5 or
declines). Read budget, work, and blindness ($h$, $B$ unused) are
inherited. ∎

**Exact remainder (proved partition).** For $h^\*\ge2$ outside
(i)$\cup$(ii)$\cup$(iii$'$)$\cup$(iv)$\cup$(v), with (ii) vacuous:
$\neg$(iii$'$) is $\neg$(P-M1)$\vee\neg(\mathrm{P}\text{-}\Delta^*)$ and
$\neg$(iv) is (no tie at $u^*$)$\vee\neg(\mathrm{P}\text{-}\Delta^*)$;
hence the remainder is exactly

* **R2-tie-amb-narrow:** tied at $u^*$, $\Delta^*$ small,
  Lemma-M condition failing (high max-mean in every bin);
* **R2-amb-narrow:** unique majorities at $u^*$, $\Delta^*$ small,
  Lemma-M condition failing (high max-mean in every bin).

Both sit inside flat selection ($\Delta^*<(5/2)\sqrt{L\ln L}$) with
global tops above $\approx0.58M$ in every bin (or Lemma M would fire).
The rem cell of §4 is a certified realisable member of R2-amb-narrow.
No member is closed here; no wrong `out_q` output is exhibited on any
of them. The fix note's §8 refutes the (P-mean) *route* in general, not
the branch; Lemma N is the selection-free replacement used above, and
it is one-sided (upper bounds only), so mixture rounding for the
remainder stays open.

## 7. Impact on $X10'$ (P-complete) at $B=L$, and the interface obstruction

**No truth-class (P-complete) of $X10'$ is discharged by this packet.**
Theorems E and Lemma M are decline-side (soundness-side): they certify
that *wrong* realised pairs emit no verified word. (P-complete) is a
per-truth statement (for $S$ in some class, `out_q` returns a verified
rotation w.h.p.), and every result here assumes $D_{u^*}\ge2$ on the
exhibits; the $D_{u^*}=1$ correct-output side is imported, not extended.
The $B=L$ completeness gap is unchanged: no $O(nL)$ decoder for all
primitive length-$L$ truths is known (composition3 §6.4; bl-certificate
Proposition 3.4).

**The packet's second horn is unsatisfiable in the current interface
(rigorous obstruction, not a lower bound).** "Declines into a branch
that is already proved complete" would require the exhibit truths to
lie in a home class with a proved verified-form (P-complete) clause.
The only such coverage at $B=L$ is $H_V\cup H_{ACAG}^{\rm bal}$
(shared-verify Corollary 4.5; every other $X10'$ subclass is verified
form OPEN per composition3 §6.4). The exhibit truths ($h=L=2000$) lie
outside $H_V=((H)\cap R1\cap\{L\ge100\})\cup\{L\le9\}$ by length alone
($R1$ needs $L<h<6L/5$; $L\le9$ is false; verifier [H]), and outside
the four-block family (cyclic runs $400$–$1001>4$, verifier [H]) and
the three-marker excursion family (no $T$ letter, verifier [H];
shapes per [full-read-blocks-506.md](full-read-blocks-506.md) §4).
Hence no proved-complete branch covers them today, and none is claimed:
their completeness remains with the open $X10'$. What this packet
delivers instead is the soundness side — on the closed pairs no wrong
verified word is emitted, so the selector's union bound is safe there —
plus four realisable cells that pin down exactly where the unsafe set
ends. `out_q` decline emits no certificate, so the shared-verify tag-6
NP check is untouched (it only ever sees emitted pairs); no
certificate, verifier, or composition change is needed or made.

## 8. Finite verifier

`python3 docs/research/verify_506_near_periodic_corner.py` (standard
library only; exact integer/`Fraction` arithmetic; no Monte Carlo).
Recorded output:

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

The exact blocks are finite evidence for the displayed instances and
inequalities; the all-parameter statements are the arguments in §§2–6.

## 9. Limitations and honest open list

* Lemma M is decline-only and one-sided; mixture rounding for the
  R2-amb-narrow/R2-tie-amb-narrow remainder (flat selection, global tops
  above $\approx0.58M$) is open. The rem cell is the standing exhibit:
  realisable, $D=200$, no theorem fires, no wrong output exhibited.
* Theorem E needs $(\mathrm{P}\text{-}\Delta^*)$; tied bins with small
  score margins outside Lemma M are open (tamb is closed only because
  its max-mean sits below the gate).
* The $D_{u^*}=1$ correct-output side on new pairs is imported, not
  extended; no $D=1$ R2-amb cell is exhibited (existence open).
* Realisability is qualitative (positive probability via explicit
  tuples, fix-note §8.1 pattern); no constant lower bound on
  $\Pr[h^*=2\wedge T=AC]$ is claimed or needed.
* Constants are explicit but crude ($C_0$ inherited; Hoeffding constants
  unoptimised); $L<2000$ is outside the branch; the Lemma-M exhibit
  budgets are at $L=2000$ while Theorem E is uniform in $L\ge2000$.
* No length selector, no $B>L$ statement, no milestone completion, no
  Lean, no manuscript change.

## 10. Ledger

* **Question.** On the near-periodic $B=L$ corner at exactly
  $\varepsilon=1/20$: (1) decide R2-tie (rounding under tied empirical
  $V$) in $O(nL)$ with a proof, or give a rigorous obstruction;
  (2) construct or rule out a realisable R2-amb cell with a unique
  majority at $u^*$ where case (i) fails, and either give an $O(nL)$
  complete decoder for it at $N\le C N^\*$ or show none exists inside
  `VERIFY_u`'s interface; (3) state exactly what Theorem D$'$ becomes
  and which part of $X10'$ (P-complete) at $B=L$ is discharged.
* **Result.** (1) Theorem E closes tied-at-$u^*$ pairs with
  $(\mathrm{P}\text{-}\Delta^*)$ (decline; correctness impossible since
  $D_{u^*}\ge M/2$); the fix-note tie cell is an instance. The second
  horn (decline into a proved-complete branch) is unsatisfiable in the
  current interface (§7). (2) R2-amb realisable cells exist (sym, unique
  majorities, (i) fails); `out_q` + Lemma M is the $O(nL)$ complete
  (decline-or-correct) decoder for sym/tamb at $N\le3\cdot10^9N^\*$;
  a realisable high-fold remainder cell (rem) is exhibited where the
  lemmas honestly do not fire. (3) Theorem D$''$ adds cases (iv)(v);
  the remainder is exactly R2-tie-amb-narrow $\cup$ R2-amb-narrow;
  **no (P-complete) truth-class of $X10'$ is discharged** (all new
  results are decline-side).
* **Epistemic class.** Analytical research note with exact finite
  verification. Lemma N, Theorem E, Lemma M, Theorem D$''$ (new cases),
  the four exhibit constructions with realisability, and the remainder
  partition are proved here; base branch, read law, gates, ceiling,
  lower bound, Lemma 3.5, Theorems A/C$'$/3.1, Lemma 4.1$'$ are imported
  as marked; instance checks are verified finite.
* **Assumptions.** Exactly $\varepsilon=1/20$ symmetric substitution;
  primitive circular singleton-fibre truths; $h=B=L$ slice; $L\ge2000$;
  $u\ge3$; realised $h^\*\in H_{\rm div}$; Definition P/V of
  composition3; sharp $B=L$ lower bound $10^{-8}L(u+\ln L)$ (imported);
  standard toolbox of §1.
* **Evidence.** Proofs in §§2–6; exact instances sym/tamb/tie/rem and
  budgets in the verifier output (§8); the cited audited notes at their
  corrected statements.
* **Failed approaches.** Extending the §8 pair-covariance/Paley–Zygmund/
  Fourier machinery to the new cells (unnecessary: one-sided upper
  bounds for gate failures follow from Lemma N in three lines; the heavy
  machinery was load-bearing only for the refutation direction).
  Rounding-based closure of the remainder (the $\sqrt{h^\*M/4}$
  envelope dwarfs the one-defect signal, so Lemma N cannot support
  rounding — decline-side only). Proving R2-tie-amb empty (an explicit
  counterexample, tamb, was found instead). Claiming (P-complete)
  discharge (the interface obstruction of §7 forbids it; decline-side
  closure is what the packet's confidence requirement can use).
* **Recommended next packet.** (i) Attack the flat-selection high-fold
  remainder (rem cell): either a mixture-aware rounding/gate proof that
  declines it (e.g. a score-margin-sum ambiguity guard, with the
  H_q-side preservation lemma as the load-bearing open step), or a
  certified wrong-output cell extending rem with a Cantelli lower bound
  at audited $N$. (ii) $D=1$ R2-amb cells: existence + correct-output
  analysis. (iii) Independent audit of this note (especially Lemma N's
  use in Theorems E/M, the realisability tuples, and the [E][F][G]
  budget envelopes). (iv) (GUARD)/R4 stays with the coupled-guard line;
  $X10'$ composition unchanged.
* **Branch and commit.** `research/506-s49-npcorner-20261212`; this note
  and `verify_506_near_periodic_corner.py` are committed on it (see
  `git log -1` on the branch). Not merged.
