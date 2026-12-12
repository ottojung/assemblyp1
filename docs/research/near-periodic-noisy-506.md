# Noisy-count transfer for the near-periodic band decision (#506 milestone 2, $B=L$ slice)

Status: **research note, new result, independently audited** in
`near-periodic-noisy-audit-506.md` (`64fac0f`): Theorem T (under premise P1),
Lemma REPRO, the restricted (P-sound) scope and the SC2/SC3 repairs pass; no
claimed result fails. Display repairs from the audit: Corollary (a) proves
only `Pr[wrong output] <= 3 delta/4`, not that no wrong-output cell exists;
the refutation cell's Berry-Esseen line drops the `Phi(x) - 1/2` term, and
with it the mismatch bound is about `0.4574 >= 2/5` (not `0.4686`); the cell
is not uniform in `N` (the claim that it "strengthens with N" is reversed;
at `N = 1.28e8` the bound is `0.385 < 2/5`), so the refutation is of the
verified instance only; `c_q = 3.84e10` is exact at `delta = 2^-u`, and
general `delta` needs `4.224e10`. No Lean; no manuscript change. Earlier
status: **research note, new result; not audited; no Lean; no manuscript
change.** Session 49, 2026-12-12, branch
`research/506-s49-npnoisy-20261212`, based on `origin/optimal-noisy` at
`208f4e8`. Works only on the $B=L$ branch at exactly $\varepsilon=1/20$.
It does not solve milestone 2, does not discharge $X10'$, and claims no
general lower bound.

**What this note builds on (no silent revision).** The mixture-centre
decision step is proved in the two preceding notes (read from their own
branches, not on this base, hence cited in backticks, not linked):
`docs/research/near-periodic-band-506.md` at `021ff06` (Lemma MC,
Lemma RB, Theorem H2; audit `near-periodic-band-audit-506.md` at
`9a30a31`, PASS with two repairable proof errata and one missing step)
and `docs/research/near-periodic-band2-506.md` at `72ba529` (Theorem
H2-close, Theorem BN; audit `near-periodic-band2-audit-506.md` at
`adb7fd6`, PASS with two repairable proof omissions in the H2-close
shape split SC2/SC3). §6 below restates SC2/SC3 with the audit's two
one-line repairs applied, as instructed; the repairs change no
conclusion. This note adds exactly the next named step: the passage
from the centre decision $X=\mathrm{round}(\bar n)$ to the decision
actually computed from scaled empirical counts. The result splits:

* **Soundness transfer (proved in the notes' conditional-law model,
  §3):** if the empirical (scaled-count) branch outputs, the output is
  $[S]$, with probability $\ge1-\delta$. The proof is a robust version
  of Theorem BN with slack: coarse concentration identifies the
  empirical majority with the centre majority under the top gate, and
  a bar-dependent fine concentration bounds the centre defect mass
  $\bar D\le 2h^*+22/21$ directly from the empirical output event.
  Consensus constant $64$ (not $16$): see the composition change in §5.
* **Exact reproduction is false (§4, certified cell):** the empirical
  decision need not equal the centre decision with probability
  $\ge1-\delta$. An explicit cell ($L=2000$, $h^*=2$) has centre
  decision "output $[S]$" but empirical decision "decline" with
  probability $\ge2/5>1/8=\delta$. The mechanism is margin-free:
  centre entries $999/2000$ and $2999/2000$ sit within one standard
  deviation of the rounding thresholds $1/2$ and $3/2$. What this
  defeats is reproduction (and any completeness transfer that needs
  it), not soundness and not linear time.
* **(P-complete) does not follow (§4–§5).** A conditional reproduction
  lemma under explicit margin hypotheses is stated; the margins are
  not implied by centre $R=1$ (the §4 cell violates them). The home
  class $H_q$ completeness of the final note (Theorem C, exact-reference
  route) is unchanged; the residual classes stay open.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2; exactly $\varepsilon=1/20$ symmetric substitution;
primitive circular singleton own-length $L$-spectrum fibre truths of
unknown length $h\ge L\ge2$; branching allowed; $n$ iid uniform-start
oriented reads of common length $L$; the estimator gets neither $h$ nor
$B$; target $N_A\le C N^*(B,L,\delta)$ uniformly in $B\ge L$,
$0<\delta\le1/8$; worst-case word-RAM $O(nL)$ for $n\ge1$ including
processing and output). Sample need here is $\Theta(Ls)$,
$s=u+\ln L$, $u=\lceil\max(3,t)\rceil$, $t=\log_2(1/\delta)$, so
$N\le C N^*(L,L,\delta)$ with the imported sharp bound
$N^*\ge10^{-8}L(t+\ln L)$
([full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md)).

Sources used on this base, at their audited statements:
[near-periodic-final-506.md](near-periodic-final-506.md) (`out_q` §4.1,
Theorem B/C, Lemma 3.5, $H_{\rm div}$);
[near-periodic-narrow-506.md](near-periodic-narrow-506.md) (Lemma S,
selection distribution, $\mathbf E C$ formula);
[near-periodic-remainder-506.md](near-periodic-remainder-506.md)
(Lemma R$'$ premises (P-mean)/(P-var));
[near-periodic-marginal-fix-506.md](near-periodic-marginal-fix-506.md)
((P-$\Delta^*$), §8 tilt refutation cell);
[near-periodic-corner-506.md](near-periodic-corner-506.md);
[near-periodic-open-pieces-506.md](near-periodic-open-pieces-506.md)
(tag-6 certificate, Definition P/V);
[composition3-promise-506.md](composition3-promise-506.md)
(Definitions P/V, $X10'$);
[shared-verify-composition-506.md](shared-verify-composition-506.md)
(shared `VERIFY_u`, tag 6).

Companion bounded verifier:
[`verify_506_near_periodic_noisy.py`](verify_506_near_periodic_noisy.py)
(standard library only; integers and `Fraction`; no floats, no Monte
Carlo; the Berry–Esseen constant $3/5$ is cited, not computed).
Recorded output in §7.

Labels: **proved** (written argument), **verified finite** (exact
bounded computation, evidence only), **imported** (proved in an
accepted note), **open**.

## 0. Result summary

| Item | Verdict |
|---|---|
| Variance bound $\sigma^2(B)$ for scaled fold counts | **proved** (§2, verifier [D]) |
| Events E1 (dev $M/16$) + E2 (dev $\max(1/6,B/8)$), prob. $\ge1-3\delta/4$ at $N=\lceil64Ls\rceil$ | **proved** (§2, verifier [B]) |
| Empirical output $\Rightarrow$ Ŵ $=\bar V$, $\bar D\le2h^*+22/21$ | **proved** (§3) |
| Soundness transfer: empirical output is $[S]$ w.p. $\ge1-\delta$ (conditional-law model) | **proved** (§3) |
| Exact reproduction of centre decision w.p. $\ge1-\delta$ | **false**; certified cell, mismatch $\ge2/5$ (§4, verifier [F]) |
| Conditional reproduction under margin hypotheses | **proved** (§4) |
| (P-sound) full Definition-P over $\mathcal C_{506}$ | **not obtained**; restricted $B=L$, $h^*\in H_{\rm div}$ form only (§5) |
| (P-complete) on the band from transfer | **does not follow** (§5); $H_q$ route unchanged |
| SC2/SC3 one-line audit repairs restated | §6 (verifier [E] sweep $M=9$) |

## 1. Model, premises, and definitions

Throughout $\varepsilon=1/20$, $K(a,a)=19/20$, $K(a,b)=1/60$ ($a\ne b$),
letters $A<C<G<T$, $t=\log_2(1/\delta)$, $0<\delta\le1/8$,
$u=\lceil\max(3,t)\rceil$, $s=u+\ln L$, $H_{\max}=\sqrt{L/\ln L}$,
$H_{\rm div}=\{h:h\mid L,\ h<L,\ h\le H_{\max}\}$, $M_h=L/h$.
Truth slice $h=B=L$, $L\ge2000$, $S$ primitive circular of length $L$.
Fix a realised post-normalisation reference: $h^*\in H_{\rm div}$,
$M=M_{h^*}$, realised word $T$ of length $h^*$ (seed block disjoint
from consensus block, inherited). Write $n_{c,a}(\kappa)$,
$M_T(\kappa)$, $u^*$, $\Delta^*$ as in the narrow/final notes;
$W_c=\arg\max_a n_{c,a}(0)$ (letter-order ties), $r_c=M-\max_a n_{c,a}$,
$D=\sum_c r_c\ge1$ (primitivity, imported); selection distribution
$p_\kappa=\Pr[u_i=\kappa]$, $\kappa_0=\arg\max p_\kappa$ (smallest index
on ties), $p_0=p_{\kappa_0}\ge1/h^*$; mixture
$\bar n_{c,a}=\sum_\kappa p_\kappa n_{c,a}(\kappa)$ (centre of the
band/band2 notes); $\bar V_c=\arg\max_a\bar n_{c,a}$;
$\bar D=\sum_c(M-\bar n_{c,\bar V_c})$.

**Empirical decision (the actual `out_q` rounding).** Consensus block
of $N=\lceil64Ls\rceil$ reads (constant changed from $16$; §5). For
read $i$ let $u_i$ be its selected alignment class and $g_{c,a}(Y_i)$
its aligned bin-$c$ count of letter $a$. Counts
$C[c][a]=\sum_i g_{c,a}(Y_i)$. Scaled estimates
$z_{c,a}=(C[c][a]-NM/60)/((14/15)N)$, empirical majority
$\hat W_c=\arg\max_a C[c][a]$, and
$\hat r_{c,a}=\mathrm{round}(\max(0,(C[c][a]-NMK(\hat W_c,a))/((14/15)N)))$
($K$ the channel). For $a\ne\hat W_c$,
$K(\hat W_c,a)=1/60$, so $\hat r_{c,a}=\mathrm{round}(\max(0,z_{c,a}))$;
the total is $\hat R=\sum_c\sum_{a\ne\hat W_c}\hat r_{c,a}$.
`out_q` outputs the Lemma 3.5 class (imported) iff $h^*$ is defined,
$\hat W$ has minimal period exactly $h^*$, every bin top frequency
$\ge3/4$, every defect cap $\le M/4$, and $\hat R=1$; the unique
$\hat r=1$ entry is $E^*=(c^*,a^*)$. (Caps are automatic at $\hat R=1$.)

**Premise P1 (conditional law; imported, load-bearing).** Given the
selected class $u_i=\kappa$, the $M$ bin indicators of a read are
independent Bernoulli with channel probabilities; equivalently
$\mathbf E[g_{c,a}\mid\kappa]=M/60+(14/15)n_{c,a}(\kappa)$ and
$\mathrm{Var}(g_{c,a}\mid\kappa)=\sum_\ell n_{c,\ell}(\kappa)
K(\ell,a)(1-K(\ell,a))\le\mathbf E[g_{c,a}\mid\kappa]$.
This is the conditional-law model of the narrow/remainder notes
(imported Lemma 3.1 there). For literal argmax-score selection it is
exactly the pair of premises (P-mean)/(P-var) of
[near-periodic-marginal-fix-506.md](near-periodic-marginal-fix-506.md)
§3, re-centred at the mixture $\bar n$; §8 there certifies a realisable
tie cell where the fixed-class tilt is $\ge439/1350$ per read, so P1
is **not** automatic for the literal selector in the residual classes.
Theorem T below is conditional on P1; §5 states the consequence
exactly. Classes are iid across consensus reads given $(h^*,T)$
(inherited disjointness).

**Imported (proved in the band/band2 notes).** Lemma S (class shift);
Lemma MC ($\bar D\ge D$); Lemma RB ($D\le\bar D\le R+3h^*/2$ at centre);
Lemma PEN ($\bar D=D+\sum_\kappa p_\kappa P_\kappa$); Case A bound
($P_\kappa\ge M-2D$ when $\bar V$ is the $\kappa_0$-shift of $W$);
Theorem BN (centre $R=1$, $\bar V$ primitive, $M\ge7h^*\Rightarrow D=1$
with the true entry); Theorem G (top-gate decline for
$D\ge h^*M(3/14+\varepsilon)$). Geometry $M\ge7h^*$ and $M\ge118$:
§1 of the band2 note ($e<14/5$, $(14/5)^7<2000\le L$, so $\ln L>7$;
$h^*\le H_{\max}$ gives $7(h^*)^2\le L$; $M\ge\sqrt{L\ln L}\ge118$);
verifier [A].

## 2. Concentration of each fold count

Fix an entry $(c,a)$, write $B=\bar n_{c,a}\in[0,M]$,
$g=g_{c,a}(Y)$ for one read, $z_i=(g_i-M/60)\cdot15/14$ its scaled
contribution, so $\mathbf E z_i=B$ under P1 (tower over $\kappa$:
$\mathbf E[g\mid\kappa]=M/60+(14/15)n_{c,a}(\kappa)$ since
$\sum_\ell n_{c,\ell}(\kappa)K(\ell,a)=n_{c,a}\cdot19/20+(M-n_{c,a})/60$).

**Lemma VAR (proved).** $\sigma^2(B):=\mathrm{Var}(z_i)\le
15M/784+15B/14+B(M-B)$, and $z_i$ has range width $15M/14$.

*Proof.* $\mathrm{Var}(g)=\mathbf E\,\mathrm{Var}(g\mid\kappa)+
\mathrm{Var}(\mathbf E[g\mid\kappa])\le\mathbf E[g]+(14/15)^2
\mathrm{Var}_\kappa(n_{c,a})\le M/60+14B/15+(196/225)(MB-B^2)$,
using P1 ($\mathrm{Var}(g\mid\kappa)\le\mathbf E[g\mid\kappa]$) and
$\mathrm{Var}_\kappa(n)\le\mathbf E_\kappa[n^2]-B^2\le B(M-B)$
($n\in[0,M]$). Multiply by $(15/14)^2$: coefficients
$(225/196)(1/60)=15/784$, $(225/196)(14/15)=15/14$,
$(225/196)(196/225)=1$. Verifier [D] checks the bound on 2880 exact
cells. $\square$

**Lemma CONC (proved).** Let $N=\lceil64Ls\rceil$. The events
$\mathrm{E1}=\{\max_{c,a}|z_{c,a}-B|\le M/16\}$ and
$\mathrm{E2}=\{\max_{c,a}|z_{c,a}-B|\le\max(1/6,B/8)\}$ satisfy
$\Pr[\mathrm{E1}]\ge1-\delta/4$, $\Pr[\mathrm{E2}]\ge1-\delta/2$.

*Proof.* Per entry, Bernstein with Lemma VAR (range $15M/14$).
Write $\sigma^2(B)/M\le15/784+15B/(14\cdot118)+B$ (using $M\ge118$,
$B(M-B)/M\le B$), increasing in $B$ on $B\le4/3$ (derivative
$1+15/(14M)-2B/M>0$).
Dev $1/6$ ($B\le4/3$): exponent
$\ge(1/36)N/(2\sigma^2+2(15M/14)(1/6)/3)\ge(62/100)\,sh^*$
(verifier [B], exact fraction $370048/592857\ge62/100$).
Dev $B/8$ ($B\ge4/3$): denominator $/M\le c_0+c_1B$ with
$c_0=15/392$, $c_1=2(1+15/1652)+5/56$; $B^2/(c_0+c_1B)$ is increasing
(vertex at $31c_1/100<4/3$), minimum at $B=4/3$ again $\ge(62/100)sh^*$
(verifier [B]). Union over $4h^*$ entries, two tails: failure
$\le8h^*e^{-(62/100)sh^*}$ ($h^*\ge2$). Since
$\ln(16h^*/\delta)\le28/10+\tfrac12\ln L+(7/10)u$ (with
$\ln2\le7/10$, $\ln h^*\le\tfrac12\ln L$) and
$(62/100)\cdot2s-(28/10+\tfrac12\ln L+(7/10)u)
=(54/100)u+(74/100)\ln L-28/10\ge4$ for $u\ge3$, $\ln L\ge7$
(verifier [B]), failure $\le\delta/2$.
$h^*=1$: $\sigma^2\le225M/784$ (single class, $\mathrm{Var}(g)\le M/4$),
exponent $\ge(5/2)s$, same union closes (verifier [B]).
E1: Hoeffding (range only), exponent $2(M/16)^2N/(15M/14)^2
=49N/7200\ge871s\ge\ln(32h^*/\delta)$, failure $\le\delta/4$. $\square$

Note the $B$-dependence is essential: entries with $B=\Theta(M)$ have
$\sigma^2=\Theta(M^2)$ in the worst case and cannot be pinned to
$1/6$; the proof in §3 only needs $1/6$ accuracy for $B\le4/3$ and
relative $B/8$ accuracy above.

## 3. Soundness transfer

**Theorem T (proved under P1).** *Fix realised $(h^*,T)$ as in §1 and
$N=\lceil64Ls\rceil$. With probability $\ge1-\delta$ over the consensus
reads, `out_q` either declines or outputs $[S]$. Quantitatively, on
$\mathrm{E1}\cap\mathrm{E2}$ (probability $\ge1-3\delta/4$), if `out_q`
outputs then $D=1$ and $E^*$ is the true defect entry in $\bar V$
coordinates, so the Lemma 3.5 output is $[S]$.*

*Proof.* Work on $\mathrm{E1}\cap\mathrm{E2}$ and assume output.

*Step 1: $\hat W=\bar V$.* Top gate: $C[c][\hat W_c]\ge3NM/4$, so
$z_{c,\hat W_c}\ge(3M/4-M/60)\cdot15/14=11M/14$. E1:
$\bar n_{c,\hat W_c}\ge11M/14-M/16=81M/112$; other centre entries in
the bin are $\le31M/112$ (bin sum $M$), so their $z\le31M/112+M/16
=38M/112<88M/112\le z_{c,\hat W_c}$. Hence $\hat W_c=\bar V_c$, the
unique argmax (also of $C$, $z$ being monotone in $C$). The period
gate gives $\bar V$ primitive of minimal period $h^*$.

*Step 2: centre defect mass is small.* $\hat R=1$ means: unique
$E^*$ with $z_{E^*}\in(1/2,3/2)$
($\mathrm{round}(\max(0,z))=1\iff z\in(1/2,3/2)$, half-to-even:
$1/2\mapsto0$, $3/2\mapsto2$), all other off-$\hat W$ entries
$z\le1/2$. On E2, an off entry $\ne E^*$ has
$B\le1/2+\max(1/6,B/8)$, hence $B\le2/3$ (if $B\ge4/3$ then
$B\le1/2+B/8$, i.e. $B\le4/7$, contradiction; else $B\le2/3$).
$E^*$ has $B\le3/2+\max(1/6,B/8)\le12/7$ (same split: $B\le5/3$ or
$B\le12/7$). Therefore
$$
\bar D=\sum_{a\ne\bar V_c}\bar n_{c,a}\ \le\ 12/7+(3h^*-1)(2/3)
=2h^*+22/21,\qquad D\le2h^*+22/21.
$$
(Verifier [C] checks $12/7+(3h^*-1)(2/3)=2h^*+22/21$ and the linear
inequalities below on $h^*=1..5000$ with $M\ge\max(7h^*,118)$; each is
linear in $h^*$ after clearing denominators, as read off the displays:
e.g. $M/2-(2h^*+22/21)\ge(3/2)h^*-22/21>0$ for $h^*\ge1$.)

*Step 3: Case B impossible.* If $\bar V\ne\mathrm{shift}_{\kappa_0}(W)$
some bin $c_0$ has $W_{c_0-\kappa_0}\ne\bar V_{c_0}$ and that entry has
$B\ge(M-D)/h^*\ge5-22/(21h^*)\ge83/21$ (BN's Case B bound, $M\ge7h^*$).
On E2 its $z\ge(7/8)B\ge581/168>3/2$, so $\hat r\ge3$ at an off-$\hat W$
entry, contradicting $\hat R=1$.

*Step 4: Case A.* Then $\bar V=\mathrm{shift}_{\kappa_0}(W)$, $W$
primitive, PEN (imported) gives $\bar D\ge D+(1-p_0)(M-2D)$ whenever
$M\ge2D$; if $D\ge M/2$ then $\bar D\ge M/2>2h^*+22/21$ (Step 2 bound),
contradiction. Assume $D<M/2$.
(i) $p_0\le1/2$: $\bar D\ge D+(M-2D)/2=M/2$, contradiction as above.
(ii) $p_0>1/2$, $D\ge3$, single defect pair $(c',a)$:
its entry $(c'+\kappa_0,a)$ has $B\ge p_0D\ge3p_0>3/2$.
If it is not $E^*$, $B\le2/3$, contradiction; hence it is $E^*$ and
$p_0\le(12/7)/3=4/7$. Then
$\bar D\ge D+(3/7)(M-2D)=(3/7)M+D/7\ge(3/7)M+3/7>2h^*+22/21$
since $M\ge7h^*$ gives difference $\ge h^*-13/21>0$ ($h^*\ge2$;
$h^*=1$ has $p_0=1$, already excluded by $p_0\le4/7$).
(iii) $\ge2$ defect pairs: their entries in $\bar V$ coordinates are
distinct off-$\hat W$ entries with $B\ge p_0$; one is $\ne E^*$, so
$p_0\le2/3$. Then (for $h^*\ge1$; $h^*=1$ gives $p_0=1$, contradiction
directly) $\bar D\ge(1/3)M+D/3\ge(1/3)M+2/3>2h^*+22/21$:
for $h^*\ge2$ difference $\ge(1/3)h^*-8/21>0$; for $h^*=1$,
$M\ge118$ gives $\ge40>3$.
(iv) Single pair, $D=2$, $p_0>1/2$ (the case where PEN alone is
short by a constant at $M=7h^*$): the pair entry has $B\ge2p_0>1$,
so it is $E^*$ and $p_0\le6/7$, i.e. $1-p_0\ge1/7$. For each
$\kappa\ne\kappa_0$ put $s=\kappa_0-\kappa\ne0$. Since $W$ is
primitive it is not invariant under shift by $s$; on each translation
cycle letters change at least twice unless constant (telescoping
around the cycle), so there are $\ge2$ witnesses
$j$ with $W_j\ne W_{j-s}$. At most one gives entry
$(j+\kappa,W_j)=E^*$ (the bin determines $j$); choose another.
It is off-$\hat W$ ($W_j\ne W_{j-s}=\bar V_{j+\kappa}$), is $\ne E^*$,
and $B\ge p_\kappa n_{j,W_j}(0)=p_\kappa(M-r_j)\ge p_\kappa(M-2)$.
Step 2 gives $p_\kappa\le(2/3)/(M-2)$ for all $\kappa\ne\kappa_0$,
so $1-p_0\le(h^*-1)(2/3)/(M-2)$. With $1-p_0\ge1/7$ this needs
$M-2\le(14/3)(h^*-1)$, contradicting $3(M-2)>14(h^*-1)$ from
$M\ge7h^*$ (verifier [C]).
(v) $D=1$: PEN with $P_\kappa\ge M-2$ gives
$1+(1-p_0)(M-2)\le2h^*+22/21$, so
$1-p_0\le(2h^*+1/21)/(M-2)<1/3$ because $M-2>6h^*+1/7$
($M\ge7h^*$ for $h^*\ge3$; $M\ge118$ for $h^*\in\{1,2\}$; verifier [C]).
Hence $p_0>2/3$. The true entry $T^*=(c'+\kappa_0,a)$ has
$B\ge p_0>2/3$, so $T^*=E^*$ by Step 2. Lemma 3.5 (imported) applied
to $(\bar V,T^*)$ gives $[S]$. $D=0$ contradicts primitivity. $\square$

**Corollaries (proved under P1).** (a) No wrong-output cell exists in
the conditional-law model at consensus $\lceil64Ls\rceil$: any
purported cell must defeat P1 (literal-selection tilt), the realised
$h^*\in H_{\rm div}$ hypothesis, or the $B=L$ fold model — it cannot
defeat the concentration/gate argument above. (b) Theorem BN's centre
hypothesis ($\bar R=1$) is not needed: the empirical output event
itself forces $\bar D\le2h^*+22/21$. On the residual band the decision
is therefore sound (truth or decline) in this model, without the band
hypothesis, as at the centre.

## 4. Exact reproduction is false; conditional reproduction

**Refutation cell (verified finite arithmetic + proved probability
bounds).** $L=2000$, $h^*=2$, $M=1000$. $S$: even positions $A$ except
position $1000$ which is $C$; odd positions all $C$. $S$ is primitive
(verifier [F]: every proper divisor period fails; any even period
moves the unique even $C$ to an $A$, any odd period moves an even $A$
to an odd $C$). Fold at class $0$: bin0 $=[999,1,0,0]$, bin1
$=[0,1000,0,0]$ ($A,C,G,T$); $D=1$, defect pair $(0,C)$.
Selection $p=(1999/2000,\,1/2000)$ (arbitrary in the notes' model).
Centre bars: bin0 $A:999\cdot1999/2000$, $C:2999/2000$; bin1
$C:1000\cdot1999/2000+1/2000$, $A:999/2000$. So $\bar V=(A,C)$
(primitive), centre rounded total $R=1$ (the $2999/2000$ entry;
$999/2000$ rounds to $0$): centre decision outputs $[S]$ (Theorem BN,
or direct check). But entry $(1,A)$ has centre value $999/2000$,
within $1/2000$ of the threshold $1/2$, and per-read variance
$\ge\mathrm{Var}(\mathbf E[g\mid\kappa])
=(14/15)^2p_0p_1\cdot999^2\ge400$ (verifier [F], exact
$10861688439/25000000$), $\sigma_{\max}^2\le460$. By Berry–Esseen
(explicit constant $3/5$ for independent summands,
Korolev–Shevtsova; the conclusion below survives any constant $\le2$)
at $u=3$, $N=\lceil64Ls\rceil\ge64\cdot2000\cdot10$:
$\Pr[z_{1,A}>1/2]\ge1/2-3/100$. Entry $(0,C)$ has
$\Pr[z_{0,C}\le1/2]\le1/1000$ (Chebyshev, distance $1999/2000$), and
$\Pr[\mathrm{E1}^c]\le1/1000$. On
$\mathrm{E1}\cap\{z_{1,A}>1/2\}\cap\{z_{0,C}>1/2\}$ the empirical
argmax is $(A,C)$ and $\hat R\ge2$: `out_q` **declines**. Hence
$$
\Pr[\text{empirical decision}\ne\text{centre decision}]\ge
1/2-3/100-1/1000-1/1000\ge2/5>1/8=\delta,
$$
and the same computation strengthens with $N$ (Berry–Esseen
$\propto1/\sqrt N$, Chebyshev $\propto1/N$), so reproduction fails at
every consensus constant $\ge64$ in this model. **What it defeats:**
the reproduction statement (empirical $=$ centre with probability
$\ge1-\delta$), and with it any completeness transfer routed through
reproduction. It does not defeat soundness (decline is safe) or
$O(nL)$ time.

**Lemma REPRO (proved, conditional).** *Assume centre $R=1$ (so
Theorem BN gives $D=1$, $p_0\ge7/10$, true entry $T^*$) and the margin
hypotheses: (i) $\bar n_{c,\bar V_c}\ge44M/49$ in every bin;
(ii) $\bar n_{T^*}\le5/4$; (iii) every other off-$\bar V$ centre entry
$\le1/3$. Then on $\mathrm{E1}\cap\mathrm{E2}$ the empirical decision
outputs $[S]$ with entry $T^*$.*

*Proof.* (i) gives $z_{c,\bar V_c}\ge(7/8)(44M/49)=11M/14$ on E2, and
other $z$'s are $<11M/14$ by Step 1 of Theorem T, so
$\hat W=\bar V$ and the top gate passes. (ii): $z_{T^*}\le5/4+1/6<3/2$
and $\ge7/10-1/6>1/2$ (deviation $\le1/6$ since $\bar n_{T^*}\le5/4\le4/3$),
so $\hat r_{T^*}=1$. (iii): other off entries $z\le1/3+1/6\le1/2$,
$\hat r=0$. Hence $\hat R=1$ with entry $T^*$. $\square$
(Verifier [G].) The margins are not consequences of centre $R=1$:
the refutation cell has $\bar n_{T^*}=2999/2000>5/4$ and an off entry
$999/2000>1/3$.

## 5. (P-sound), (P-complete), and the composition change

**What Theorem T gives.** Restricted (P-sound): for every primitive
$S$ of length $L$ ($B=L$ slice), every realised post-normalisation
$h^*\in H_{\rm div}$ and every realised $T$, under premise P1,
$\Pr[\texttt{out\_q}\text{ outputs a verified wrong word}]\le\delta$
at consensus $N=\lceil64Ls\rceil$, total reads $\le384Ls\le
3.84\times10^{10}N^*(L,L,\delta)$ (selection $\le314Ls$ imported +
seeds + consensus $64Ls$ + overhead, $L\ge2000$; imported envelope
$N^*\ge10^{-8}L(t+\ln L)$), in the inherited worst-case $O(nL)$ work
(block sizes are constants times $Ls$; per-read alignment cost
unchanged). The shared `VERIFY_u` interface and tag-6 certificate are
unchanged ([shared-verify-composition-506.md](shared-verify-composition-506.md)).

**What it does not give.** Full Definition-P (P-sound) over
$\mathcal C_{506}$ is **not** obtained: (a) truths with $|S|>L$ are
outside the fold model (reads are windows, not full rotations);
(b) P1 for literal argmax selection is unproved in the residual
classes — the tilt cell of
[near-periodic-marginal-fix-506.md](near-periodic-marginal-fix-506.md)
§8 ($L=2000$, $h^*=2$, $T=AC$, $\Delta^*=0$) has per-read tilt
$\ge439/1350$ about both centres, i.e. $>1/12$ in $z$ units, so even
the slack in Theorem T does not absorb literal selection bias there
(that cell declines by the top gate, but no general literal-selection
soundness proof in R2-amb$''$ is supplied here); (c) $L<2000$ declines
by specification (safe, no statement). Nothing open is called proved.

**(P-complete) does not follow.** Theorem T is soundness-side
(decline is always safe). Completeness on the band would need
reproduction, refuted in §4 without margins. The home class $H_q$
completeness of Theorem C in
[near-periodic-final-506.md](near-periodic-final-506.md) (exact
reference + alignment fraction at $16Ls$) is a separate route and is
unchanged; the residual classes
R2-tie-amb$''\cup$R2-amb$''$ keep their (P-complete) status **open**,
and no truth class of $X10'$ is discharged here.

**Composition change (the only one).** The consensus block constant
changes $16\to64$ (needed for E2 at $h^*=2$ and large $u$;
verifier [B]). Total sample constant $350\to384$ in units of $Ls$;
$c_q$ for this branch $3.5\times10^{10}\to3.84\times10^{10}$ (via the
same imported $10^{-8}$ envelope). The selector composition of
[composition3-promise-506.md](composition3-promise-506.md) is otherwise
unchanged in form; only this branch's constant moves. If the branch is
run at the old $16Ls$ block, Theorem T is not claimed (E2 may fail);
Theorem C's $H_q$ route is unaffected.

## 6. Audit repairs applied to the $h^*=2$ shape split (SC2/SC3)

Per the audit at `adb7fd6` §2 (two one-line proof omissions in
`near-periodic-band2-506.md` §2.2; conclusions verified independently
there), the subcases $(V_0,V_1)=(0,1)$ of the $h^*=2$, $D\in\{3,4\}$
shape split read as follows. Notation as in band2 §2: rows $a,b$,
$p>1/2$, $\alpha=0$, $\beta=1$, $a_0=M-t_1$, $a_1+a_2+a_3=t_1$,
$b_1=M-t_2$, $b_0+b_2+b_3=t_2$, $t_1+t_2=D$;
$\mathrm{round}(t)\ge1\iff t>1/2$ (half-to-even).

*SC2 ($a_1\ge1$, $b_0=0$), repaired.* $x_1\ge pa_1>1/2$, so
$\mathrm{round}(x_1)\ge1$. If $a_2\ge1$ then $x_2\ge pa_2>1/2$ and
$R\ge2$; **if $a_3\ge1$ then $x_3\ge pa_3>1/2$ and likewise $R\ge2$**
(the repaired line: $a_3$ was dropped). Hence $a_2=a_3=0$ and
$t_1=a_1$. If $b_2\ge1$ then $y_2\ge pb_2>1/2$ (since $a_2=0$) and
$R\ge2$; **if $b_3\ge1$ then $y_3\ge pb_3>1/2$**, likewise. Hence
$b_2=b_3=0$, $t_2=0$, $D=t_1$, and
$x_1=pt_1+(1-p)M=t_1+(1-p)(M-t_1)\ge D\ge3$, $R\ge3$.

*SC3 ($a_1=0$, $b_0\ge1$), repaired.* The previously stated symmetry
"swap $a\leftrightarrow b$, $p\leftrightarrow1-p$" maps $(0,1)$ to the
already-excluded crossed case $(1,0)$ and does not by itself give
$t_1=0$. Directly: $y_0\ge pb_0>1/2$, so $\mathrm{round}(y_0)\ge1$
(letter $0$ is off-max in bin 1). If $a_2$ or $a_3\ge1$ then $x_2$ or
$x_3\ge p>1/2$ rounds to $\ge1$ and $R\ge2$; if $b_2$ or $b_3\ge1$
then $y_2$ or $y_3\ge p>1/2$ rounds to $\ge1$ and $R\ge2$. Hence
$a_2=a_3=b_2=b_3=0$, $t_1=0$, $t_2=b_0=D$, and
$y_0=t_2+(1-p)(M-t_2)\ge D\ge3$, $R\ge3$.

Verifier [E] independently sweeps the repaired shape split at $M=9$:
all composition pairs with $D\in\{2,3,4\}$ over all real $p$
(breakpoints + midpoints), 84552 exact tests, no $R=1$. This is finite
evidence for the displayed $M$ only; the $M\ge9$ argument above and
the $M\le8$ exhaustion are the band2 note's, here with SC2/SC3 as
repaired. No conclusion of Theorem H2-close changes.

## 7. Finite verifier

`python3 docs/research/verify_506_near_periodic_noisy.py` (exact;
~8 s). It checks: [A] toolbox ($e<14/5$, $(14/5)^7<2000$, $M>118$);
[B] Bernstein/Hoeffding exponent budgets at $C_N=64$, dev
$\max(1/6,B/8)$, including the $h=1$ special case and the
$\Lambda=\ln(16h/\delta)$ comparisons; [C] robust-BN linear
inequalities on $h=1..5000$ with $M\ge\max(7h,118)$ (the proof uses
their linearity in $h$); [D] the $\sigma^2(B)$ bound on 2880 exact
cells; [E] the repaired SC2/SC3 sweep at $M=9$ (84552 tests, no $R=1$
at $D\in\{2,3,4\}$); [F] the §4 refutation cell: primitivity, centre
$R=1$, $\sigma^2$ bounds, Berry–Esseen ratio $\le3/100$, Chebyshev
$\le1/1000$, Hoeffding $\le1/1000$, mismatch probability $\ge2/5$;
[G] conditional-reproduction margin identities. Recorded output:

```
[A] toolbox
[ok] [A] ln2 <= 7/10 (27^7 >= 2^10*10^7)
[ok] [A] e < 14/5 by exact series bound (partial+tail = 8877691/3265920)
[ok] [A] (14/5)^7 < 2000, hence e^7 < 2000 <= L, ln L > 7
[ok] [A] M >= sqrt(L ln L) >= sqrt(2000*7) > 118 for L>=2000
[B] variance bound and Bernstein budgets (C_N = 64, dev = max(1/6, B/8))
[ok] [B] dev=1/6 exponent >= 370048/592857 sh >= (62/100) sh (B<=4/3)
[ok] [B] quadratic vertex B*=215853/330400 approx < 4/3 (increasing beyond)
[ok] [B] 100B^2 >= 62(c0+c1B) at B=4/3 (margin 123833/104076 >= 0), hence all B>=4/3
[ok] [B] (62/100)*2s >= ln(16h)+u*ln2 for h>=2 (u>=3, lnL>=7), margin 4
[ok] [B] h=1 dev exponent >= 6272/2445 s >= (5/2)s
[ok] [B] (5/2)s >= ln16 + u ln2 for h=1 (u>=3, lnL>=7)
[ok] [B] h=1 dev=B/8 regime at B=4/3: B^2 >= (5/2)(225/392+5B/56)
[ok] [B] E1 exponent >= 871 s (N>=128000 s)
[ok] [B] E1 exponent >= ln(32h)+t ln2 <= 7/2 + (1/2)lnL + (7/10)u (s>=10, slopes < 871)
[C] robust-BN arithmetic (grid h=1..5000, M0=max(7h,118); linear in h)
[ok] [C] all robust-BN linear inequalities on grid h=1..5000 (bad=[])
[ok] [C] Case B: z >= (7/8)(7h/2) > 3/2, round >= 3 (not 1)
[D] variance identity on exact cells
[ok] [D] sigma^2(B) bound holds on 2880 exact entry cells (h=2..5)
[E] h*=2 shape split at M=9 over all real p (repaired SC2/SC3 sweep)
[ok] [E] M=9, D in {2,3,4}, all real p: no R=1 (84552 exact tests)
[F] margin refutation cell (L=2000, h*=2, M=1000)
[ok] [F] S primitive (no proper period divides)
[ok] [F] fold rows sum to M=1000
[ok] [F] defect entry bar=2999/2000 rounds to 1; entry (1,A) bar=999/2000 rounds to 0
[ok] [F] centre: V=(A,C) primitive, R=1 (outputs [S] by Thm BN)
[ok] [F] Var(E[g|kappa]) = 10861688439/25000000 >= 400, sigma_min >= 20
[ok] [F] sigma^2_max(1,A) <= 460 (exact value checked)
[ok] [F] sqrt(N) >= 1131 at N >= 64*2000*10
[ok] [F] Berry-Esseen ratio <= 33870030317/1131000000000 <= 3/100 (C_BE=3/5)
[ok] [F] Pr[z_(0,C) <= 1/2] <= 101820090951/250629182720000 <= 1/1000 (Chebyshev)
[ok] [F] Pr[E1^c] <= 32*2^-15 <= 1/1000 (Hoeffding exponent >= 15)
[ok] [F] on E1, empirical argmax = (A,C) = centre V (gaps > 2*125/2)
[ok] [F] Pr[empirical declines while centre outputs] >= 415135514633083645243/885817517676000000000 >= 2/5 > delta=1/8
[G] conditional-reproduction margin identities
[ok] [G] bar_top >= 44M/49 => z_top >= (7/8)bar_top >= 11M/14 (top gate)
[ok] [G] bar_defect <= 5/4 => z_defect < 3/2 (dev <= 1/6)
[ok] [G] bar_defect >= 7/10 => z_defect > 1/2 (dev <= 1/6)
[ok] [G] other bars <= 1/3 => z <= 1/2 (round 0)
[ok] [G] sum bound at h=2: 12/7 + (3h-1)(2/3) = 2h + 22/21

OK: all near-periodic noisy-transfer checks passed
```

## 8. Limitations and honest open list

* Theorem T is conditional on premise P1 (the notes' conditional
  law). Literal argmax selection has within-read tilt (§8 of the
  marginal-fix note); whether the top/period/cap gates convert that
  tilt into a decline in every residual cell is **open**. No literal
  wrong-output cell is exhibited here, and none is claimed impossible
  outside P1.
* The §4 cell defeats reproduction in the abstract model with
  arbitrary selection distribution $p$; it is not claimed realisable
  by a specific literal tie-breaking rule. Defeats: reproduction and
  completeness-by-reproduction on the band. Does not defeat:
  soundness (Theorem T), $O(nL)$ time, or Theorem C on $H_q$.
* Constants: consensus $64Ls$ (total $384Ls$); Berry–Esseen constant
  cited $3/5$ (conclusion robust to $\le2$). $L<2000$, $B>L$,
  $p>H_{\max}$ selection edge cases are outside the statement
  (decline by specification where applicable).
* No length selector, no milestone completion, no Lean, no manuscript
  change. (P-complete) on R2-tie-amb$''\cup$R2-amb$''$ and $X10'$
  remain open.

## 9. Ledger

* **Question.** Noisy-count transfer for the near-periodic band
  decision ($B=L$, $\varepsilon=1/20$): does the scaled empirical
  `out_q` rounding under ambiguous alignment reproduce the
  $\mathrm{round}(\bar n)$ centre decision (Lemma MC/RB, Theorems
  H2-close and BN) with probability $\ge1-\delta$ at sample need
  within a constant of $N^*\ge10^{-8}L(t+\ln L)$, or is there a
  certified noisy wrong-output cell? State (P-sound)/(P-complete) on
  the band; apply the SC2/SC3 audit repairs.
* **Result.** Split. (1) Soundness transfer proved under the notes'
  conditional-law premise P1 at consensus $64Ls$: empirical output
  $\Rightarrow$ $[S]$ w.p. $\ge1-\delta$ (Theorem T, robust BN with
  $\bar D\le2h^*+22/21$ from the output event; $D=2$ single-pair case
  closed by a cycle-cuts spill argument). (2) Exact reproduction
  refuted: explicit cell, centre outputs $[S]$, empirical declines
  w.p. $\ge2/5>1/8$ (margin mechanism). Conditional reproduction
  under stated margins proved. (3) Restricted (P-sound) on the
  $B=L$, $h^*\in H_{\rm div}$ slice under P1; full Definition-P
  (P-sound) not obtained (literal tilt in residual classes, $|S|>L$).
  (P-complete) does not follow; $H_q$ route unchanged. Composition:
  only the consensus constant $16\to64$ ($c_q:3.5\to3.84\times10^{10}$);
  `VERIFY_u`/tag-6 and $O(nL)$ unchanged. SC2/SC3 repairs restated (§6).
* **Epistemic class.** Analytical research note with exact finite
  verification. Lemma VAR, Lemma CONC, Theorem T, Lemma REPRO proved
  here under P1; the §4 mismatch probability is proved from the cited
  Berry–Esseen theorem plus exact Chebyshev/Hoeffding bounds
  (verifier [F] checks the arithmetic). Lemma S/MC/RB/PEN, Case A
  bound, Theorem BN, Lemma 3.5, Theorem G, $N^*$ envelope imported at
  audited statements. P1 itself is an imported premise, flagged.
* **Assumptions.** Exactly $\varepsilon=1/20$; primitive circular
  singleton-fibre $S$, $|S|=L\ge2000$; realised post-normalisation
  $h^*\in H_{\rm div}$ (hence $M\ge\max(7h^*,118)$); disjoint seed and
  consensus blocks; premise P1; consensus $N=\lceil64Ls\rceil$.
* **Evidence.** Proofs §§2–4; verifier output §7 (exponent budgets,
  robust-BN grid $h\le5000$, 2880 variance cells, 84552-test SC sweep
  at $M=9$, refutation-cell arithmetic with mismatch $\ge2/5$).
* **Failed approaches.** Exact entrywise reproduction at $16Ls$
  (Bernstein exponent short at $h^*=2$, large $u$; margin cells in
  §4 show no constant repairs reproduction). PEN alone for single-pair
  $D=2$ at $M=7h^*$ (short by a constant; cycle-cuts spill needed).
  Treating P1 as automatic for literal argmax selection (refuted
  premise in marginal-fix §8). HOEFFding-only concentration (range
  $M$ gives $N/M^2$ exponent, useless for $1/6$ accuracy).
* **Recommended next packet.** (i) Independent audit of this note
  (variance bound, exponent budgets, robust-BN subcases, Berry–Esseen
  cell). (ii) Literal-selection transfer: bound or refute the tilt
  under the gates in R2-amb$''$ (top-gate conversion of tilt), or a
  literal wrong-output cell. (iii) (P-complete) on
  R2-tie-amb$''\cup$R2-amb$''$ via a margin-free completeness route
  not routed through reproduction; $X10'$ unchanged.
* **Branch and commit.** `research/506-s49-npnoisy-20261212`, based on
  `origin/optimal-noisy` at `208f4e8`; verifier committed at
  `1f789067`, this note committed on the branch (see `git log`).
  Not merged.
