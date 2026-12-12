# The near-periodic residual band at 5%: mixture-defect concavity, a rounding budget, and the $h^*=2$ undercount reduction (#506 milestone 2, B = L slice)

Status: **research note, new result; independently audited at `9a30a31`
(`near-periodic-band-audit-506.md`): PASS. Lemma MC, Lemma RB (with
`V = argmax(bar n)`) and the settled cases of Theorem H2 hold; the all-real-`p`
exhaustion is complete. Two proof errata, conclusions unchanged: the
`V_0 = V_1` proof uses a false equality `D = 2M - s_V`, and the `V_0 != V_1`
proof has a round-half-to-even boundary slip; both are repaired in the audit.
The step "`V` is a rotation of `V*`" in §5 is not yet proved. No Lean; no
manuscript change.** Session 49, 2026-12-12, branch
`research/506-s49-npband-20261212`, base `origin/optimal-noisy` at
`bb8baed`. This note works only on the $B=L$ branch ($h=L$) at exactly
$\varepsilon=1/20$. It does not solve milestone 2, does not discharge
$X10'$, and claims no general lower bound. A failed construction is not an
impossibility proof.

**Headline results.** (1) **Lemma MC (proved): mixture-defect
concavity.** For every selection distribution $p_\kappa$ the mixture fold
$\bar n_{c,a}=\sum_\kappa p_\kappa n_{c,a}(\kappa)$ has the same letter
totals as the exact fold, and its defect total
$\bar D=\sum_c(M-\max_a\bar n_{c,a})$ is at least the exact total $D$;
equality holds exactly when, in every bin, the maximising letter is the
same in every selected class. (2) **Lemma RB (proved): a rounding budget
that does not use any score margin.** With $X_{c,a}$ the half-to-even
rounding of $\bar n_{c,a}$ and $R=\sum_{c,a\ne V_c}X_{c,a}$ the rounded
total of `out_q` at the mixture centre, one has $R=1\Rightarrow
D\le1+\frac32h^*$. (3) **Theorem H2 (proved in part): the $h^*=2$
undercount.** At $h^*=2$: if $V$ is constant ($V_0=V_1$, so the
$V$-period gate declines) then $R=1$ forces $D=1$; if $V_0\ne V_1$ then
$D=2$ is impossible, and whenever the rounding error $E$ of Lemma RB is
$\ge0$ again $D=1$. The only remaining $h^*=2$ case is $V_0\ne V_1$,
$E\le-1$, $D\in\{3,4\}$. (4) **Verified finite:** at $h^*=2$ there is no
rounded total $1$ with $D\ge2$ for $M\le7$ over **all real** $p$ (445071
exact cases, not only $p=k/20$), and deterministic exact sweeps at
$h^*=3,4,5$ find no $R=1$, $D\ge2$ with $V$ of minimal period $h^*$. The
full $h^*=2$ no-undercount conjecture remains **open**; the exact
remaining case is stated in §5. (5) **Proposition O is reproduced:** at
$h^*=3$ mixture rounding gives total $1$ at $D=2$ with all caps passing;
the $V$-period gate, not $D$, is what declines it. No certified
wrong-output cell was found.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2; exactly $\varepsilon=1/20$ symmetric substitution;
primitive circular singleton own-length $L$-spectrum fibre truths of
unknown length $h\ge L\ge2$; branching allowed; $n$ iid uniform-start
oriented reads of common length $L$; the estimator gets neither $h$ nor
$B$; target $N_A\le C N^*(B,L,\delta)$ uniformly in $B\ge L$,
$0<\delta\le1/8$; worst-case word-RAM $O(nL)$ for $n\ge1$ including
preprocessing and output).

The immediately preceding packet is `near-periodic-narrow-506.md` with
its independent audit `near-periodic-narrow-audit-506.md` (on
`origin/research/506-s49-npnarrow-20261212` and
`research/506-s49-npnaudit-20261212`; cited by path, not linked, because
neither is on this base). It proves Lemma S (the fold at class $\kappa$
is a cyclic shift of the fold at class $0$), Theorem G (the top gate
declines when $D\ge h^*M(3/14+\varepsilon)$), and Proposition O, and
leaves the residual band $D<h^*M(3/14+\varepsilon)$ open. This note takes
that residual band as its object.

Sources read and used on this base, at their audited statements:
[near-periodic-remainder-506.md](near-periodic-remainder-506.md) with
[near-periodic-remainder-audit-506.md](near-periodic-remainder-audit-506.md)
(Theorem D$'''$; the exact residual classes R2-tie-amb-narrow$''$ and
R2-amb-narrow$''$; Lemma CI; Lemma 4.1$''$);
[near-periodic-corner-506.md](near-periodic-corner-506.md)
(Theorem E, Lemmas M and N);
[near-periodic-marginal-fix-506.md](near-periodic-marginal-fix-506.md)
($(\mathrm{P}\text{-}\Delta^*)$, $u^*$, (P-M1), Lemma R$'$,
Lemma 4.1$'$);
[near-periodic-final-506.md](near-periodic-final-506.md) (the `out_q`
specification of §4.1, Lemma 3.5, $H_{\rm div}$, $M\ge\sqrt{L\ln L}$);
[near-periodic-open-pieces-506.md](near-periodic-open-pieces-506.md) (the
structural tag-6 certificate and Definition P/V);
[composition3-promise-506.md](composition3-promise-506.md)
(Definitions P/V, $X10'$);
[shared-verify-composition-506.md](shared-verify-composition-506.md)
(the shared `VERIFY_u`, tag 6, $H_V$);
[full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md)
($10^{-8}L(t+\ln L)\le N^*(L,L,\delta)$).

Companion bounded verifier:
[`verify_506_near_periodic_band.py`](verify_506_near_periodic_band.py)
(standard library only; integers and `Fraction`; no floats, no Monte
Carlo). Recorded output in §7.

Labels: **proved** (written argument), **verified finite** (exact bounded
computation, evidence only), **imported** (proved in an accepted note),
**open**, **conjecture** (labelled, one-way).

## 0. Result summary

| Item | Verdict |
|---|---|
| Lemma MC: $\bar D\ge D$, letter totals class-independent, equality condition | **proved** (§2) |
| Lemma RB: $R=1\Rightarrow D\le1+\frac32h^*$ (all mixtures, no margin) | **proved** (§3.1) |
| $h^*=2$, $V_0=V_1$: $R=1\Rightarrow D=1$ | **proved** (§3.2) |
| $h^*=2$, $V_0\ne V_1$, $D=2$: impossible | **proved** (§3.3) |
| $h^*=2$, $V_0\ne V_1$, $E\ge0$: $R=1\Rightarrow D=1$ | **proved** (§3.3) |
| $h^*=2$, $V_0\ne V_1$, $E\le-1$: remaining $D\in\{3,4\}$ | **open**, reduced (§5) |
| $h^*=2$ no undercount, all real $p$, $M\le7$ | **verified finite** (§4) |
| Proposition O at $h^*=3$ | **imported**, reproduced (§4) |
| Residual band soundness / wrong-output cell | **open**; no cell found (§5) |
| $X10'$ (P-sound) at $B=L$ | **unchanged, open** (§6) |

## 1. Setting and notation

Throughout $\varepsilon=1/20$, $K(a,a)=19/20$, $K(a,b)=1/60$
($a\ne b$), letters ordered $A<C<G<T$, $t=\log_2(1/\delta)$,
$u=\lceil\max(3,t)\rceil$, $s=u+\ln L$, $H_{\max}=\sqrt{L/\ln L}$,
$H_{\rm div}=\{h:h\mid L,\ h<L,\ h\le H_{\max}\}$, $M_h=L/h$,
$C_0=331\times10^8$. The truth slice is $h=B=L$: $S$ primitive circular
of length $L$, every read a full noisy rotation of $S$. For a realised
reference $T$ of length $h^*\in H_{\rm div}$:

* folded counts $n_{c,a}(\kappa)=\#\{j:S_{c-\kappa+jh^*}=a\}$,
  $c\in\mathbb Z_{h^*}$, $j\in[0,M)$, $M=M_{h^*}$;
* $M_T(\kappa)=\#\{y:S_y=T_{y+\kappa}\}$, $u^*=\arg\max_\kappa M_T(\kappa)$,
  $\Delta^*=\min_{s\ne0}(M_T(u^*)-M_T(u^*+s))$;
* exact total $D=D_{u^*}=\sum_c(M-\max_a n_{c,a}(u^*))$;
* the selection distribution $p_\kappa=\Pr[u_i=\kappa]$ of one consensus
  read, and the mixture fold $\bar n_{c,a}=\sum_\kappa p_\kappa
  n_{c,a}(\kappa)$.

`out_q` and its gates are the imported final-note specification (§4.1):
decline unless $h^*$ is defined, $V$ has minimal period exactly $h^*$,
every bin top frequency is $\ge3/4$, every class defect cap is $\le M/4$,
and the rounded total is $1$; then output the Lemma 3.5 rotation class.
The per-bin cap of a bin $c$ is $\sum_{a\ne V_c}X_{c,a}$ with
$X_{c,a}$ the rounded per-letter count, $V_c=\arg\max_a$ of the (mixture)
counts and half-to-even rounding, exactly as in `out_q`.

Two imported facts are used repeatedly.

**Lemma S (imported, narrow note §2).** $n_{c,a}(\kappa)
=n_{c-\kappa,a}(0)$; hence $\sum_c\max_a n_{c,a}(\kappa)$ and
$D_\kappa$ do not depend on $\kappa$.

**Primitivity gives $D\ge1$.** If $D=0$ at some class then $S$ is
$h^*$-periodic with $h^*\mid L$ and $h^*<L$, contradicting the
primitivity of $S$.

## 2. Lemma MC: the mixture has no smaller defect total

**Lemma MC (proved).** Fix $h^*\mid L$, $M=L/h^*$, a fold profile
$n_{c,a}(\kappa)$ and a selection distribution $p_\kappa$. Then

1. $\sum_c\bar n_{c,a}=\sum_c n_{c,a}(0)$ for every letter $a$ (the
   letter totals are class-independent);
2. $\bar D:=\sum_c(M-\max_a\bar n_{c,a})\ \ge\ D:=\sum_c(M-\max_a
   n_{c,a}(0))$;
3. equality holds iff for every bin $c$ there is a letter $a_c$ with
   $n_{c,a_c}(\kappa)=\max_a n_{c,a}(\kappa)$ for every $\kappa$ with
   $p_\kappa>0$.

*Proof.* (1) is Fubini plus Lemma S. For (2),
$$
\sum_c\max_a\bar n_{c,a}
=\sum_c\max_a\sum_\kappa p_\kappa n_{c,a}(\kappa)
\le\sum_\kappa p_\kappa\sum_c\max_a n_{c,a}(\kappa)
=\sum_c\max_a n_{c,a}(0),
$$
because a maximum of a convex combination is at most the convex
combination of the maxima, and the last equality is Lemma S. Subtract
from $h^*M$. (3) Equality in the middle step holds exactly when the
argmax is attained at one common letter for every class carrying
positive weight. $\square$

**Reading.** The mixture can only *increase* the defect total. This is
the opposite of an undercount mechanism: an undercount of the rounded
total $R$ below $D$ must come from the rounding step, not from the
mixture. It also shows that the residual-band hypothesis
$D<h^*M(3/14+\varepsilon)$ does not by itself bound $\bar D$, which is
why the rounding budget below is needed.

## 3. Lemma RB and the $h^*=2$ theorem

### 3.1 Lemma RB: the rounding budget

**Lemma RB (proved).** Let $X_{c,a}=\mathrm{round}(\bar n_{c,a})$
(half-to-even), $V_c=\arg\max_a\bar n_{c,a}$ (letter order on ties) and
$R=\sum_{c}\sum_{a\ne V_c}X_{c,a}$. Then

$$
D\ \le\ \bar D\ \le\ h^*M-\sum_c\bar n_{c,V_c}\ \le\ R+\frac32h^*,
$$

so $R=1$ implies $D\le1+\frac32h^*$. Moreover
$E:=\sum_{c,a}(X_{c,a}-\bar n_{c,a})$ is an integer and
$R=h^*M+E-\sum_c X_{c,V_c}$.

*Proof.* The first inequality is Lemma MC. Since $\bar n_{c,V_c}
=\max_a\bar n_{c,a}$, the second is the definition of $\bar D$. For each
bin, at most three letters differ from $V_c$ and each is at most
$X_{c,a}+1/2$, so
$$
\sum_{a\ne V_c}\bar n_{c,a}\ \le\ \sum_{a\ne V_c}X_{c,a}+\frac32 .
$$
Summing over $c$ gives the third inequality. For the identity, sum
$X_{c,a}=\bar n_{c,a}+(X_{c,a}-\bar n_{c,a})$ over all $(c,a)$ and use
$\sum_a\bar n_{c,a}=M$; the error is an integer because
$\sum_{c,a}\bar n_{c,a}=h^*M$ is an integer and the $X_{c,a}$ are
integers. $\square$

**Why this is the right shape for the residual band.** Lemma RB uses no
score margin, no (P-M1), no class invariance and no bound on $\Delta^*$;
it is valid for every selection distribution. It is the mixture-aware
counterpart of Theorem G's defect-mass decline, but on the *output*
side: it says that a rounded total of $1$ certifies that the exact total
is at most $1+\frac32h^*$. At $h^*=2$ this is $D\le4$.

### 3.2 The case $V_0=V_1$: no undercount

**Theorem H2(a) (proved).** At $h^*=2$, if $R=1$ and $V_0=V_1$ then
$D=1$.

*Proof.* Write $X_i=\mathrm{round}(x_i)$, $Y_i=\mathrm{round}(y_i)$,
$s_i=a_i+b_i$ with $a=n_{\cdot}(0)$, $b=n_{\cdot}(1)$, so $x+y=s$ and
$R=\sum_{i\ne V}(X_i+Y_i)=1$ because $V_0=V_1=V$.

If some $i\ne V$ has $s_i\ge2$, then $X_i+Y_i\ge s_i-1\ge1$ and, for
$s_i=2$, $X_i+Y_i=2$ exactly (two numbers whose sum is an even integer
round to values summing to that integer); for $s_i=3$ the sum is at
least $2$; for $s_i\ge4$ at least $s_i-1\ge3$. Hence $R\ge2$, a
contradiction. Therefore $s_i\le1$ for all $i\ne V$, and
$D=2M-s_V=\sum_{i\ne V}s_i\le3$.

If $D\ge2$ then at least two indices $i\ne V$ have $s_i=1$. For such an
index $X_i+Y_i\in\{0,1\}$; since the total is $1$, at least one of them
has $X_i+Y_i=0$, which with $x_i+y_i=1$ forces $x_i=y_i=1/2$. But
$s_i=1$ and $x_i=p a_i+(1-p)b_i=1/2$ force $p=1/2$ (as $a_i+b_i=1$).
Then $x=y$, so $V_0=V_1$ and $R=2\sum_{i\ne V}X_i$ is even, contradicting
$R=1$. Hence $D\le1$, and $D\ge1$ by primitivity. $\square$

Note that $V_0=V_1$ means $V$ has period $1\ne h^*=2$, so `out_q`
declines at the $V$-period gate. The statement above is therefore part of
the $h^*=2$ no-undercount conjecture, not a soundness gain.

### 3.3 The case $V_0\ne V_1$: $D=2$ is impossible

**Theorem H2(b) (proved).** At $h^*=2$ with $V_0\ne V_1$: $D=2$ is
impossible, and if the rounding error $E$ of Lemma RB is $\ge0$ then
$R=1$ implies $D=1$.

*Proof.* $D=2$ means $A+B=2M-2$ with $A=\max a$, $B=\max b$, $A,B\le M$;
hence $A=B=M-1$. Write $a=(M-1)e_\alpha+e_j$ and $b=(M-1)e_\beta+e_k$.

If $\alpha=\beta$ then $x_\alpha\ge M-1$ and $y_\alpha\ge M-1$, so
$V_0=V_1=\alpha$, a contradiction. Let $\alpha\ne\beta$ and, by symmetry
$(a,b,p)\mapsto(b,a,1-p)$, assume $p\ge1/2$. There are four cases.

* $j=\beta$, $k=\alpha$: $x_\alpha-x_\beta=(2p-1)(M-2)\ge0$ and
  $y_\alpha-y_\beta=(2p-1)(M-2)\ge0$, so $V_0=V_1=\alpha$ (at $p=1/2$,
  $x=y$ anyway).
* $j=\beta$, $k\ne\alpha$ (then $k\ne\beta$, as $b_\beta$ would exceed
  $M-1$): $y_\beta-y_\alpha=(1-p)+(2p-1)(M-1)>0$, so $W=\beta$. If
  $V=\beta$ then $V=W$. If $V=\alpha\ne\beta$, then $X_\beta\ge1$ for
  $M\ge3$ (as $x_\beta=p+(1-p)(M-1)\ge(M-1)/2\ge1$; $M=2$ is covered by
  the exhaustive check), and either $Y_\alpha\ge1$ (when
  $(1-p)(M-1)\ge1/2$) or $X_k=\mathrm{round}(p)=1$ (when it is
  $<1/2$, using $p>1/2$); in both alternatives $R\ge2$.
* $j\ne\beta$, $k=\alpha$: the same argument with the roles of $a,b$
  exchanged.
* $j\ne\beta$, $k\ne\alpha$: $x_\alpha=p(M-1)\ge x_\beta=(1-p)(M-1)$
  and $y_\beta=p(M-1)\ge y_\alpha$, so $V_0=\alpha\ne\beta=V_1$; then
  $X_\beta=Y_\alpha=\mathrm{round}((1-p)(M-1))$, which is $\ge1$ for
  $(1-p)(M-1)\ge1/2$, while for $(1-p)(M-1)<1/2$ the extras give
  $X_j=\mathrm{round}(p)=1$ and $Y_k=\mathrm{round}(p)=1$ (here
  $p>1/2$; at $p=1/2$, $x=y$ and $V=W$); either way $R\ge2$.

Hence $V_0\ne V_1$ forces $R\ge2$ when $D=2$.

For the second claim, $R-D=A+B+E-X_V-Y_W$ and $A+B\ge x_V+y_W$
(because $x_V+y_W=p(a_V+b_W)+(1-p)(b_V+a_W)\le A+B$), while
$X_V\le x_V+1/2$ and $Y_W\le y_W+1/2$; hence $R-D\ge E-1$, and $R=1$
gives $D\le2-E$. With $E\ge0$, $D\le2$, and $D=2$ is excluded, so
$D=1$. $\square$

The verifier [E] checks the $D=2$ case split exactly on the grid
$M=40$, $p=k/40$ for all letter choices.

## 4. Finite exact verification

`python3 docs/research/verify_506_near_periodic_band.py` is exact (integers
and `Fraction`). It checks:

* [B] Lemma MC on exact cells ($h=2,3,5$): $\bar D\ge D$ and the letter
  totals agree;
* [C] the identity $R=h^*M+E-\sum_cX_{c,V_c}$ with $E\in\mathbb Z$, and
  the bound of Lemma RB when $R=1$;
* [D] at $h^*=2$, **all real $p$**: for every pair of compositions $(a,b)$
  of $M\le7$ the breakpoints of $R(p)$ (where some $x_i$ is a half-integer
  or some argmax changes) are enumerated exactly, and both the breakpoints
  and one interior point of each interval are tested: no rounded total $1$
  with $D\ge2$ in $445071$ exact cases. This strictly contains the earlier
  census ($M\le7$, $p=k/20$, $488167$ cases counted with a different
  multiplicity convention: here every real interval is covered, there only
  the grid points).
* [E] the $D=2$ case split;
* [F] Proposition O at $h^*=3$, $M=5$: $D=2$, rounded total $1$,
  $V=A^3$ of minimal period $1\ne3$, all caps $\le M/4$;
* [G] the residual-band envelope: $\varepsilon_{\max}^2
  =67725/1254400000\le(1/28)^2$, $\le(1/126)^2$,
  $\le(736/100000)^2$, and $3/14+\varepsilon_{\max}\le22165/100000$;
* [H] a deterministic exact sweep at $h^*=3,4,5$ ($M=9$, 900 profile
  trials): no $R=1$, $D\ge2$ with $V$ of minimal period $h^*$.

The finite checks are evidence for the displayed instances only; the
all-parameter statements are the arguments of §§2-3. In particular the
all-$p$ exhaustion at $M\le7$ is not a proof of the $h^*=2$ conjecture.

## 5. The residual band: what is proved and the exact remainder

The residual classes of the remainder note are R2-tie-amb-narrow$''$ and
R2-amb-narrow$''$, and the narrow note's Theorem G removes their part
with $D\ge h^*M(3/14+\varepsilon)$. What is left is exactly

$$
D<h^*M\Bigl(\frac3{14}+\varepsilon\Bigr)
\le\frac{22165}{100000}\,h^*M
\qquad(\varepsilon\le\varepsilon_{\max}).
$$

On this band Lemma RB gives, whenever the rounded total is $1$,

$$
D\le\min\Bigl(1+\frac32h^*,\ \frac{22165}{100000}h^*M\Bigr).
$$

**What is proved.** The decision step is sound (output is the truth) in
the following mixture-rounding sense: if the rounded total is $1$ and the
$V$-period gate passes and $h^*=2$ and ($V_0=V_1$ or $E\ge0$), then
$D=1$, so $S$ is $V$ off one position and Lemma 3.5 returns $[S]$. The
cap gate is automatic when $R=1$: the per-bin caps sum to $R=1$, so each
is $\le1\le M/4$ for $M\ge4$. The top gate is a consequence of the
one-defect profile and is not needed separately on these cases.

**What remains, exactly.**
1. The $h^*=2$ no-undercount conjecture: prove that $R=1$ forces $D=1$
   for all $M$ and all real $p$. By Theorem H2 the remaining case is
   $V_0\ne V_1$, $E\le-1$, with $D\in\{3,4\}$ (Lemma RB gives $D\le3$ for
   $E=-1$ and $D\le4$ for $E=-2$, and $D=2$ is excluded).
2. The general-$h^*$ soundness on the residual band: prove that
   $R=1$, the $V$-period gate and the cap gate cannot coexist with
   $D\ge2$, or exhibit a certified wrong-output cell (explicit
   $(h^*,T,S,p)$ with $R=1$, gates passing, $D\ge2$ and output different
   from $[S]$). A search over exact profiles at $h^*=3,4,5$ found no such
   cell; Proposition O is the obstruction to a proof that ignores the
   $V$-period gate, not a wrong-output cell (there the gate declines).

**Why the $V$-period gate matters.** Proposition O has $D=2$ and rounded
total $1$ but $V=A^3$ of period $1$, so the gate declines. Any proof of
the residual must use the period gate (or the actual selection law), as
the narrow note concluded. Lemma RB isolates the only remaining
rounding loss $E$; Theorem H2 shows that at $h^*=2$ the gate plus
$E\ge0$ is already enough.

## 6. Interface and composition

The certificate is the tag-6 structural one of
[near-periodic-open-pieces-506.md](near-periodic-open-pieces-506.md) §1:
$g$ is $V$ repeated with one position changed from $V_{c_0}$ to $a$, and
`VERIFY_u` accepts it in $O(L)\subseteq O(nL)$
([shared-verify-composition-506.md](shared-verify-composition-506.md)
§2.2-2.3, tag 6). A decline emits no certificate, so on declined pairs the
tag-6 NP check sees nothing and (P-sound) is trivially satisfied. The
sample need of the branch is $N=\lceil16Ls\rceil\le3\cdot10^9N^*$ by the
imported envelope, unchanged here.

**No (P-complete) truth class of $X10'$ is discharged.** This note is
soundness-side only: a decline does not produce a verified rotation, and
the residual's (P-sound) analysis is still open. The composition and the
constant are unchanged. The $B=L$ coverage remains
$H_V\cup H_{ACAG}^{\rm bal}$ of Corollary 4.5.

## 7. Finite verifier

`python3 docs/research/verify_506_near_periodic_band.py` (standard library
only; exact integer/`Fraction` arithmetic; no Monte Carlo). Recorded
output:

```
[A] toolbox
[ok] [A] ln2<=7/10: 27^7 >= 2^10*10^7
[ok] [A] ln7>=2: 27^2 >= 7*10^2
[ok] [A] ln331<=6: 27^6 >= 331*10^6
[ok] [A] ln10<=12/5: 27^12 >= 10^17
[ok] [A] lnC0<=26 for C0=331*10^8
[B] mixture-defect concavity (Lemma MC)
[ok] [B] h=2 M=20: mixture total 23 >= exact total 19
[ok] [B] h=2 M=20: letter totals class-independent
[ok] [B] h=3 M=15: mixture total 457/16 >= exact total 18
[ok] [B] h=3 M=15: letter totals class-independent
[ok] [B] h=5 M=10: mixture total 341/12 >= exact total 23
[ok] [B] h=5 M=10: letter totals class-independent
[C] rounding budget (Lemma RB) and R=1 => D <= 1+3h*/2
[ok] [C] h=2: E = sum(round(bar)-bar) is an integer
[ok] [C] h=2: R = h*M + E - sum_c round(bar_{c,V_c})
[ok] [C] h=3: E = sum(round(bar)-bar) is an integer
[ok] [C] h=3: R = h*M + E - sum_c round(bar_{c,V_c})
[ok] [C] h=4: E = sum(round(bar)-bar) is an integer
[ok] [C] h=4: R = h*M + E - sum_c round(bar_{c,V_c})
[D] h* = 2: exhaustive over all real p (M <= 7) and V=W cells
[ok] [D] h*=2 all real p, M<=7: no rounded total 1 with D>=2 (445071 exact cases)
[ok] [D] h*=2: round(x)+round(2-x)=2 for x=k/20
[E] h* = 2: D = 2 with V != W is impossible (case split)
[ok] [E] D=2, A!=B: every (j,k) has R>=2 whenever V!=W (M=40, p=k/40)
[F] Proposition O: mixture rounding does not track D (h*=3)
[ok] [F] h*=3 cell: exact total D = 2
[ok] [F] h*=3 cell: mixture rounded total = 1 (undercount)
[ok] [F] h*=3 cell: V = A^3
[ok] [F] h*=3 cell: V has minimal period 1 != h*=3 (the V-period gate declines)
[ok] [F] h*=3 cell: every per-bin cap <= M/4
[G] residual-band envelope
[ok] [G] eps_max^2 = 225*301/(100*6272*2000) = 67725/1254400000
[ok] [G] eps_max <= 1/28
[ok] [G] eps_max <= 1/126
[ok] [G] eps_max <= 736/100000
[ok] [G] 3/14 + eps_max <= 22165/100000
[ok] [G] h*=2 threshold 2(3/14+1/28) = 1/2
[H] h* = 3,4,5 deterministic profile sweep
[ok] [H] no R=1, D>=2, V of minimal period h* in 900 exact profile trials

OK: all near-periodic band checks passed
```

## 8. Limitations and honest open list

* The $h^*=2$ no-undercount conjecture is not proved in general: the
  remaining case is $V_0\ne V_1$, $E\le-1$, $D\in\{3,4\}$. The all-real-$p$
  exhaustion covers $M\le7$ only.
* The general-$h^*$ residual is not closed. No wrong-output cell is
  exhibited; a failed search is not an impossibility proof.
* Lemma RB's bound $1+\frac32h^*$ is linear in $h^*$ and does not by
  itself contradict the residual-band bound.
* The cap gate being automatic at $R=1$ is an exact-word/mixture statement;
  the passage to the actual noisy counts uses the imported concentration
  events of Theorem B and is not redone here.
* Constants are inherited and crude; $L<2000$ is outside the branch;
  $u\ge3$. No length selector, no $B>L$ statement, no milestone
  completion, no Lean, no manuscript change.

## 9. Ledger

* **Question.** On the near-periodic residual
  $D<h^*M(3/14+\varepsilon)$ at exactly $\varepsilon=1/20$, decide
  soundly (truth or decline) at $N\le cN^*$ by a mixture-rounding
  argument tracking the $V$-period gate and the per-bin caps, or exhibit a
  certified wrong-output cell; and prove or refute the $h^*=2$
  no-undercount conjecture.
* **Result.** Lemma MC: $\bar D\ge D$ and the letter totals are
  class-independent. Lemma RB: $R=1\Rightarrow
  D\le1+\frac32h^*$, without any score margin. Theorem H2: at $h^*=2$
  the cases $V_0=V_1$ (then $D=1$), $D=2$ (impossible), and $E\ge0$
  (then $D=1$) are settled; the remaining case is $V_0\ne V_1$,
  $E\le-1$, $D\in\{3,4\}$. All-real-$p$ exhaustion for $M\le7$ finds no
  undercount, and no wrong-output cell was found. The general
  $h^*=2$ conjecture and the general residual remain **open**.
* **Epistemic class.** Analytical research note with exact finite
  verification. Lemma MC, Lemma RB and Theorem H2 are proved here;
  the exhaustion and sweeps are verified finite; the $h^*=2$
  no-undercount statement beyond the proved cases is a labelled
  conjecture. Lemma S, Theorem G, Proposition O, the read law, the gates,
  Lemma 3.5 and the $N^*$ envelope are imported at their audited
  statements.
* **Assumptions.** Exactly $\varepsilon=1/20$ symmetric substitution;
  primitive circular singleton-fibre truths; $h=B=L$ slice; $L\ge2000$;
  $u\ge3$; realised $h^*\in H_{\rm div}$; Definition P/V; the standard
  toolbox; the sharp $B=L$ lower bound (imported).
* **Evidence.** Proofs in §§2-3; the exact verifier output in §7
  (Lemma MC cells, the rounding identity, $445071$ all-real-$p$ cases at
  $h^*=2$, the $D=2$ split, Proposition O, the envelope, the $h^*=3,4,5$
  sweep).
* **Failed approaches.** Proving soundness from the exact total $D$
  alone: Proposition O gives total $1$ at $D=2$. Proving
  $R\ge D$ at $h^*=2$: a counterexample with $R=D-1$ exists when
  $V_0\ne V_1$ (found in exploration, not a wrong-output cell), so only
  the $R=1$ statement survives. Proving $E\ge0$ whenever $R=1$: false
  ($E=-1$ occurs at $R=1$, always with $D=1$ in the exhaustion).
* **Recommended next packet.** (i) Close the $h^*=2$ remaining case
  $V_0\ne V_1$, $E\le-1$, $D\in\{3,4\}$ by the $A+B=2M-3$ case split.
  (ii) The general residual: a mixture-rounding proof using $V$-period
  and caps (Lemma RB is the budget), or a certified wrong-output cell.
  (iii) Independent audit of this note (Lemma RB's constants, the
  exhaustion's breakpoint coverage, Theorem H2's case split).
* **Branch and commit.** `research/506-s49-npband-20261212`, based on
  `origin/optimal-noisy` at `bb8baed`; this note and
  `verify_506_near_periodic_band.py` are committed on it (see `git log`
  on the branch). Not merged.
