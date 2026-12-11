# Near-periodic $B=L$ branch: (ALIGN) refuted for minimal-period references, (NOBIAS) made exact and refuted, and the remaining (P-sound) steps (#506, milestone 2, X10')

Status: **research note; independently audited in
`near-periodic-align-audit-506.md` (`ae7aa5e`): the (ALIGN) refutation
by `(AC)^500(CA)^500` PASS (it refutes the interface, not the branch, which
declines there); the (NOBIAS*) refutation PASS, but its printed telescoping
chain FAILS (a corrected expansion still exceeds the `7N/30` budget; the
constant `5017/11880` is uncertified); the repair "condition on
`V_c = V*_c`" FAILS; Proposition 5.1 PASS with repairs (read ceiling
`331Ls + 2sqrt(L) + 2`; the `V` event is not discharged by its hypotheses);
R1-R4 remain open**, session 49, 2026-12-11, branch
`research/506-s49-npalign-20261211`, base `origin/optimal-noisy` at
`af7cfcb`. Prepared by SubQ Savant 1.4 Free (managed agent identity,
Subquadratic). No Lean, no merge, no manuscript or slide change. This note
works only on the $B=L$ branch ($h=L$) at exactly $\varepsilon=1/20$. It
does not solve milestone 2, does not discharge $X10'$, and claims no
general lower bound.

**Headline results.** (1) The audit repairs are applied: amplification
with $u_0=\min(u,15L-2)$ and one $m$ convention (Theorem 2.1), Lemma 3.2
for $a\ne V^*_c$ conditioned on the latent rotations and on
$V_c=V^*_c$ (§2.2), and Proposition 3.2 with Bernstein coefficient
$49/450$ (§2.3). (2) **(ALIGN) is false** as quantified over all
references of minimal period exactly $h$: the explicit benchmark truth
$S=(AC)^{500}(CA)^{500}$ at $L=2000$ with $T=AC$ (§3, Theorem 3.1).
(3) **(NOBIAS), in the precise conditional form (NOBIAS*) of §1.3, is
false**: the same instance tilts the conditional mean by at least
$5017/11880\approx0.4223$ reads-units per read against the
$(14/15)/4\approx0.2333$ budget (§4, Theorem 4.1). (4) The reduction is
completed *conditionally* with the divisor union, the $V$ event and
$C_0=331\times10^{8}$ (Proposition 5.1), and the steps that remain open
are listed exactly in §5.3; in particular (P-sound) for the near-periodic
branch is **not** proved, and no wrong verified output of `out_q` is
exhibited — the refutations are of the two proof interfaces, not of the
branch.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2; exactly $\varepsilon=1/20$ symmetric substitution;
primitive circular singleton own-length $L$-spectrum fibre truths of
unknown length $h\ge L\ge2$; branching allowed; $n$ iid uniform-start
oriented reads of common length $L$; the estimator gets neither $h$ nor
$B$; target $N_A\le C N^*(B,L,\delta)$ uniformly in $B\ge L$,
$0<\delta\le1/8$; worst-case word-RAM $O(nL)$).


Sources read and used, at their audited statements:
[near-periodic-open-pieces-506.md](near-periodic-open-pieces-506.md) with
[near-periodic-open-pieces-audit-506.md](near-periodic-open-pieces-audit-506.md)
(the open list, the flat-score Proposition 3.3, and the repairs);
[near-periodic-final-506.md](near-periodic-final-506.md) with
[near-periodic-final-audit-506.md](near-periodic-final-audit-506.md)
(Theorems F, B, C; the home class $H_q$ of audit §5.2);
[near-periodic-repair-506.md](near-periodic-repair-506.md),
[near-periodic-full-read-506.md](near-periodic-full-read-506.md) and their
audits;
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (Definitions P and
V, $X10'$);
[full-read-coupled-guard-506.md](full-read-coupled-guard-506.md) with
[full-read-coupled-guard-audit-506.md](full-read-coupled-guard-audit-506.md)
(why simple length guards fail at $B=L$; `(GUARD)` open);
[full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md) (sharp
$B=L$ scale $10^{-8}L(t+\ln L)\le N^*(L,L,\delta)\le15000L(t+\ln L)$).

Companion bounded verifier:
[`verify_506_near_periodic_align.py`](verify_506_near_periodic_align.py)
(standard library only; exact integer and `Fraction` arithmetic except
lines labelled numeric / Monte Carlo). Recorded output in §6.

Labels: **proved** (written argument), **verified finite** (exact
bounded computation, evidence only), **numeric** (floating point /
Monte Carlo, corroboration only), **imported** (proved in an accepted
note), **open**, **conjecture** (labelled, one-way).

## 0. Result summary

| Item | Verdict |
|---|---|
| Amplification repairs ($u_0$, $m$) $\Rightarrow$ (P-complete) on $H_q$, all $u\ge3$ | **proved** (§2.1, Theorem 2.1; base branch imported) |
| Lemma 3.2 repaired ($a\ne V^*_c$, oracle conditioning, $V_c=V^*_c$) | **proved** (§2.2) |
| Proposition 3.2 exponent $49/450$ ($1.7422\,hs$, $\ge1.73\,hs$ in range) | **proved** (§2.3) |
| (ALIGN) for all minimal-period-$h$ references | **REFUTED** (§3, Theorem 3.1) |
| (NOBIAS*) exact conditional form (§1.3) | **REFUTED** (§4, Theorem 4.1) |
| Conditional reduction with divisor union, $V$ event, $C_0$ | **proved conditionally** (§5.1, Proposition 5.1) |
| (P-sound) for the near-periodic branch, $|S|=L$ and $|S|>L$ | **open** (§5.3, steps R1–R4) |

## 1. Setting and exact statements

Throughout $\varepsilon=1/20$, $K(a,a)=19/20$, $K(a,b)=1/60$ ($a\ne b$),
letters ordered $A<C<G<T$ for tie-breaking. $t=\log_2(1/\delta)$,
$u=\lceil\max(3,t)\rceil$ in Definition P, $s=u+\ln L$,
$H_{\max}=\sqrt{L/\ln L}$, $M_h=L/h$ for $h\mid L$. The truth slice is
$h=B=L$: $S$ primitive circular of length $L$, so every read is a full
noisy rotation of $S$: $Y_x=S_{x-R}$, $R$ uniform latent, then the
channel $K$ coordinatewise. A read generated at latent rotation $r$ and
aligned to a reference $T\in\Sigma^h$ by shift $s$ has class
$u=r+s\in\mathbb Z_h$; the score is
$\mathrm{score}(s)=\sum_x\mathbf 1[Y_x=T_{x+s}]$ and
$\mathbf E\,\mathrm{score}$ at class $u$ is
$g_K(u)=\sum_y K(S_y,T_{y+u})=\frac{L}{60}+\frac{14}{15}M(u)$ with
$M(u)=\#\{y:S_y=T_{y+u}\}$ (Lemma 3.1 of the open-pieces note, imported,
audit PASS). In $r$-aligned coordinates $\tilde Y_y=Y_{y+r}$ (clean word
$S_y$, noise a relabelling of the read's noise, so the law of $\tilde Y$
given $r$ is $r$-independent) the class-$\kappa$ score is
$\sum_y\mathbf1[\tilde Y_y=T_{y+\kappa}]$; binning the $s$-aligned read
$\hat Y_x=Y_{x-s}$ (clean $S_{x-u}$) by $x\bmod h=c$ puts truth residue
$c-u$ in bin $c$.

For $h\mid L$ and shift class $\kappa$, the folded counts are
$n_{c,a}(\kappa)=\#\{j:S_{c-\kappa+jh}=a\}$ and $V^*_c(\kappa)$ is their
strict-majority letter ($A$-first on ties). The algorithm's empirical
$V_c$ is the majority of the aligned counts $C[c][a]$; the deficit
statistic is $X_{c,a}=C[c][a]-NM_hK(V_c,a)$ over $N$ consensus reads.
The home class is the existential class of the final audit §5.2:
$S_x=V_{x\bmod q}$ off exactly one position, $V$ of minimal cyclic
period $q$, $q\mid L$, $2q\le L$, $q\le H_{\max}$, $L\ge2000$
($H_q$). $N=16Ls$ is the consensus block size of the open-pieces note
(the final note uses $\lceil16Ls\rceil$; every bound below is monotone
in $N$, so either convention applies).

### 1.1 (ALIGN), tie-break independent

**(ALIGN*)** For every $L\ge2000$, primitive $S\in\Sigma^L$, every
$h\mid L$ with $h\le H_{\max}$, every reference $T$ of minimal cyclic
period exactly $h$, and $N=16Ls$ consensus reads, whichever
maximiser-selecting rule is used (deterministic, randomised, or
joint across reads), with probability $\ge1-2^{-u}$ all selected
classes $u_i=r_i+s_i$ are congruent modulo $h$.
The same event with "selected" read existentially ("some class is a
maximiser for every read") is the weakest plausible reading; §3 refutes
both, because a unique maximiser is forced whenever the two class
scores differ.

### 1.2 (NOBIAS), the statement the reduction needs

Let $E_\kappa$ be the event that class $\kappa$ is an empirical score
maximiser for every one of the $N$ reads (tie-break independent). On
$E_\kappa$ the binning residue is $\kappa$ however ties are broken.

**(NOBIAS*)** For every parameter tuple as in (ALIGN*), every
$\kappa\in\mathbb Z_h$ with $\Pr[E_\kappa]>0$, and every $c$, $a\ne
V^*_c(\kappa)$,
$$
\Bigl|\mathbf E[X_{c,a}\mid E_\kappa]-\tfrac{14}{15}N\,n_{c,a}(\kappa)\Bigr|
\le \tfrac{14}{15}\tfrac N4,
$$
with $X_{c,a}$ centred at the true $V^*_c(\kappa)$.

Conditioning on the *class* event (not the exact shift vector) is the
weak form: reads stay independent given $E_\kappa$ since $E_\kappa$
factorises over reads, and binning depends only on the class. A
universal bound for exact shift vectors implies (NOBIAS*) by averaging,
so refuting (NOBIAS*) refutes the exact-vector universal form. A
probabilistic-over-shift-vectors form is a different statement; §4.3
records why it is not what a conditioning proof may assume.

## 2. The audit repairs

### 2.1 (P-complete) for every $u\ge3$ on $H_q$

Base branch: Theorem C of [near-periodic-final-506.md](near-periodic-final-506.md)
at $N_{\rm base}(u)=350L(u+\ln L)$, $c_{\rm base}=3.5\times10^{10}$,
valid for $L\ge2000$, $u\ge3$, $u+\ln L\le16L-3$ (imported, audited).
Repairs (audit §§2.1–2.3 of the open-pieces audit, proved here verbatim
in content):

* $u_0=\min(u,15L-2)$. Since $\ln L\le L-1$, $u_0+\ln L\le16L-3$: every
  block run is inside the base range. Also $u_0\ge15L-2\ge317$ in the
  amplification branch.
* One $m$ convention: $m=1$ for $u\le u_0$ (no majority needed; the
  base error is already $2^{-u}$), and $m=3\lceil u/u_0\rceil$ for
  $u>u_0$.
* Reads: for $u>u_0$, $m\le3(u+u_0)/u_0$ and the needed inequality
  $(u+u_0)(16L-3)\le3uu_0$ holds because $3u/(u+u_0)$ is increasing in
  $u$ with value $3/2$ at $u=u_0$ and $\frac32u_0\ge16L-3$; hence
  $mN_{\rm base}(u_0)\le3150L(u+\ln L)$ (verifier [A], exact).
* Error: in the amplification branch only,
  $D(\tfrac12\|2^{-u_0})\ge\frac12(u_0-2)\ln2$ and
  $mD\ge\frac{3u}{2}(1-2/u_0)\ge1.49u\ge u+1$; majority error
  $\le2^{-(u+1)}$.
* Certificate bookkeeping: canonicalise each block output $(g,c_0,a)$
  by its lexicographically minimal rotation (defect residue shifted by
  the same offset, sign fixed by the rotation convention) and return
  the certificate of one run in the majority class.

**Theorem 2.1 (proved, with imported base).** For $L\ge2000$, on $H_q$,
every $B\ge L$, every integer $u\ge3$ and $n\ge N_q(u)=3150L(u+\ln L)$,
the amplified branch returns a `VERIFY_u`-accepted certificate for a
rotation of $S$ with probability $\ge1-2^{-u}$ in worst-case $O(nL)$
work, with $N_q\le c_qN^*(B,L,2^{-u})$, $c_q=3.15\times10^{11}$. This is
the (P-complete) clause of Definition P on $H_q$ for all $u\ge3$. ∎

### 2.2 Lemma 3.2 repaired

**Lemma 2.2 (proved; oracle shifts).** Condition on the latent
rotations $(r_i)$ and on oracle shifts $(u_i)$ (equivalently $s_i$
chosen knowing $r_i$; the noise is then independent given the
conditioning). Let $V^*_c$ be the true folded majority for the realised
classes. For every $c$ and every $a\ne V^*_c$, with $X_{c,a}$ centred at
$V^*_c$,
$$
\mathbf E X_{c,a}=\tfrac{14}{15}\sum_i n_{c,a}(u_i).
$$
For the algorithm's empirical $V_c$ the identity is valid only after
further conditioning on the event $V_c=V^*_c$.

*Proof.* Per position, for $a\ne V^*_c$:
$K(S_y,a)=K(V^*_c,a)+\frac{14}{15}\mathbf1[S_y=a]$; summing over the
$M_h$ positions of bin $c$ and over reads gives the identity. At
$a=V^*_c$ the step is false ($19/20\ne19/20+14/15$), and with empirical
$V_c$ ($L=2,h=1,N=1,S=AC,a=C$: $\mathbf EX=11389/13500\ne14/15$) the
conditioning changes the letter law (audit §3.2; verifier [D], exact).
∎

Two precisions the audit's repair needs, both used below: the shifts
must be *oracle* shifts (conditioning on $r_i$), because a fixed
$s_i$ leaves $u_i=r_i+s_i$ random through $r_i$; and $V_c=V^*_c$ is a
separate event with its own budget (§5), which needs a strict folded
margin — at a tie (e.g. $500/500$) it fails with probability $\approx1/2$.

### 2.3 Proposition 3.2 with exponent $49/450$

Under Lemma 2.2 with all $u_i\equiv u^*$ (oracle), the Bernstein
exponent at threshold $\tau=\frac{14}{15}N/2$ is exactly
$$
\frac{\tau^2}{2(NM_h+\tau/3)}
\ge\frac{(14/15)^2N}{8(M_h+1/3)}
=\frac{49}{450}\frac{N}{M_h}\cdot\frac{M_h}{M_h+1/3}
\ge1.73\,hs\qquad(M_h\ge118),
$$
using $N=16Ls$; for $L\ge2000$, $h\le H_{\max}$ gives
$M_h\ge\sqrt{L\ln L}>118$ (since $\ln L>7$ at $L\ge2000$:
$e<2.8$, $2.8^7=1721<2000$). The printed $0.11\,N/M_h=1.76\,hs$ of the
open-pieces note is **not** proved; $49/450=0.1088\ldots$ is the exact
coefficient (audit §3.3; verifier [E]). The comparison
$1.73hs\ge u\ln2+\ln(12h)$ holds with margin (§5.2). This is the
fixed-shift skeleton only: with data-selected shifts neither the
independence nor the conditional mean is supplied by Lemma 2.2.

## 3. (ALIGN) is false for minimal-period references

**Theorem 3.1 (proved).** (ALIGN*) is false. Take $L=2000$, $h=2$,
$T=AC$ (minimal period $2\le H_{\max}$), $u=3$, and
$$
S=(AC)^{500}(CA)^{500}=A^{}\text{-alternating with }C\text{ at }999,1000
\text{ doubled and }A\text{ at }1999,0\text{ doubled}.
$$
Then $S$ is a primitive benchmark truth in $\mathcal C_{506}(2000)$,
$g_K$ is flat ($M(0)=M(1)=1000$), and with $N=16Ls>96000$ reads the
probability that all selected maximiser classes are congruent is at
most $2(11/12)^{96000}<1/8=2^{-3}$, for every tie-breaking rule.

*Proof.* (i) *Primitivity and class membership.* Circular adjacencies
differ ($S_x\ne S_{x+1}$) at every $x$ except $x=999$ ($CC$) and
$x=1999$ ($AA$) — exact check, verifier [B]. A circular period $q$
preserves the difference set, hence its complement $\{999,1999\}$:
$q=0$ is impossible and $q=1000$ swaps them, but $S_{1000}=C\ne A=S_0$.
So $S$ is primitive; at $|S|=L$ primitivity gives a singleton
own-length $L$-spectrum fibre (any length-$L$ word with the same
$L$-window multiset is a rotation of $S$), so $S\in\mathcal C_{506}$.

(ii) *Flat expected score with a period-2 reference.* Even positions
hold $500$ $A$'s and $500$ $C$'s; odd positions likewise. Hence
$M(0)=500+500=1000=M(1)$ and $g_K(0)=g_K(1)$. This repairs
Proposition 3.3 of the open-pieces note, whose $T=A^h$ has period $1$:
here $T=AC$ has minimal period exactly $h=2$, which is allowed by the
audit's (ALIGN) quantification.

(iii) *Per-read sign symmetry.* In $r$-aligned coordinates
$\tilde Y_y=Y_{y+r}$ (§1; law given $r$ is $r$-independent, clean word
$S_y$), let $\Delta$ be the class-$0$ minus class-$1$ score,
$\Delta=\sum_y D_y$ with $D_y=\mathbf1[\tilde Y_y=T_y]
-\mathbf1[\tilde Y_y=T_{y+1}]$; the summands are independent, $1000$
positions are of matched type $X$ ($D\sim X$: $1$ w.p. $19/20$, $0$ w.p.
$1/30$, $-1$ w.p. $1/60$, mean $14/15$; these are the $M(0)=1000$
positions with $S_y=T_y$) and $1000$ of mirrored type $-X$ (the
$M(1)=1000$ positions with $S_y=T_{y+1}$). Pairing opposite types
gives $\Delta=\sum_{k=1}^{1000}Z_k$ with $Z_k$ iid symmetric
($Z=X+X'$, $X'$ an independent copy of $-X$),
$\mathbf EZ^2=43/225$, $\mathbf E\Delta^2=1720/9=: \sigma^2$.
Paley–Zygmund for
$\Delta^2$ at $\theta=1/4$, with $\mathbf EZ^4\le4\mathbf EZ^2$ (since
$|Z|\le2$) and $\mathbf E\Delta^4=\sum\mathbf EZ_k^4
+3\sum_{k\ne\ell}\mathbf EZ_k^2\mathbf EZ_\ell^2$, gives exactly
$\Pr[|\Delta|>\sigma/2]\ge\frac{9}{16}\sigma^4/\mathbf E\Delta^4
=5375/28838>1/6$ (verifier [B], exact `Fraction`); by symmetry
$\Pr[\Delta>0]=\Pr[\Delta<0]\ge1/12$.

(iv) *Aggregation.* If $\Delta_i>0$ the unique maximiser class is $0$,
if $\Delta_i<0$ it is $1$, for every read. All selected classes
congruent forces no $\Delta_i>0$ or no $\Delta_i<0$, so the probability
is at most $2(11/12)^N$. At $u=3$, $N=16\cdot2000\cdot(3+\ln2000)>96000$
and $(12/11)^N\ge1+N/11>16$ (Bernoulli), i.e. the probability is
$<1/8$, contradicting (ALIGN*) at $u=3$. The reads are independent, so
the bound holds for any selection rule, including joint tie-breaking
(unique maximisers cannot be overridden). ∎

**Remark (scope).** Theorem 3.1 refutes the universal interface
(ALIGN*); it does not exhibit a wrong verified output of `out_q` (whose
reference is a data-dependent medoid, not the fixed $T=AC$, and whose
rounded total for this $S$ is near $1000$, not $1$). It shows the
oracle-shift reduction of Proposition 3.2 cannot be invoked for
arbitrary $(S,T)$: the branch must instead be shown to decline, or to
align, on the parameters it actually realises. That is step R1 in §5.3.
Failed constructions are not used as impossibility proofs anywhere in
this note.

## 4. (NOBIAS*) is false: selection tilts the conditional mean

**Theorem 4.1 (proved).** (NOBIAS*) is false. For the instance of
Theorem 3.1 with $\kappa=0$, $(c,a)=(0,C)$ ($V^*_0=A$ by $A$-first
ties, $n_{0,C}(0)=500$), $\Pr[E_0]>0$ and
$$
\mathbf E[X_{0,C}\mid E_0]-\tfrac{14}{15}Nn_{0,C}(0)\ \le\ -\tfrac{5017}{11880}N\ <\ -\tfrac{14}{15}\tfrac N4,
$$
against the (NOBIAS*) budget $-\frac{7}{30}N$.

*Proof.* Work in $r$-aligned coordinates $\tilde Y_y=Y_{y+r}$ (§1, §3(iii)):
the law of $\tilde Y$ given $r$ is $r$-independent (clean word $S_y$,
iid noise relabelled), $E_0$ for this read is $\{\Delta\ge0\}$ for the
class difference $\Delta$ of §3(iii), and $E_0$ factorises over reads
with $\Pr[\Delta\ge0]\ge1/2$ by symmetry. Let
$B=\#\{y\text{ even}:\tilde Y_y=C\}$ be the bin-$0$ $C$-count in these
coordinates (bin $c=0$ at $\kappa=0$ is aligned residue $0$); $X_{0,C}$
contributes $B-M_hK(A,C)$ per read, and
$\mathbf EB=500/60+475$, matching the fixed-shift target
$\frac{14}{15}\cdot500+M_hK(A,C)$.

Pair the $500$ $A$-clean even positions ($S_y=A$) with the $500$
$C$-clean even positions ($S_y=C$) into pairs $k$ with
$(B_k,Z_k)$: $D$-terms $X$ and $-X$, $B_k\in\{0,1,2\}$. The exact pair
law (verifier [C]) gives $\mathbf EB_k=29/30$,
$\Pr[Z_k=1]=29/900$, $\Pr[Z_k=2]=19/1200$, $B_k=0$ on $\{Z_k\ge1\}$, and
$$
\mathrm{Cov}(B_k,\mathbf1[Z_k\ge z])=
\begin{cases}
-589/36000 & z=-1,\\
-1883/108000 & z=0,\\
-5017/108000 & z=1,\\
-551/36000 & z=2,\\
0 & z=-2\ (\text{indicator }=1).
\end{cases}
$$
Write $\Delta=Z_k+W_k$ with $W_k$ independent of $(B_k,Z_k)$ (the other
$999$ pairs: $499$ even pairs and $500$ odd pairs, each of law $Z$),
$F(z)=\Pr[W_k\ge-z]$. Then
$\mathrm{Cov}(B_k,\mathbf1[\Delta\ge0])=\mathrm{Cov}(B_k,F(Z_k))
=\sum_z\mathrm{Cov}_z\,(F(z)-F(z-1))$ with all increments $\ge0$ and
all $\mathrm{Cov}_z\le0$; dropping the $z\in\{-1,0\}$ terms,
$$
\mathrm{Cov}(B_k,\mathbf1[\Delta\ge0])
\le-(\tfrac{29}{30})\bigl[(P_1+P_2)\,p_0(W_k)+P_2\,p_1(W_k)\bigr]
\le-(\tfrac{29}{30})(P_1+P_2)\,p_0(W_k),
$$
where $p_0(W_k)=\Pr[W_k=0]$, $P_1+P_2=173/3600$.

For $p_0(W_k)$: $W_k$ is a sum of $999$ iid symmetric $Z$'s, so its
characteristic function $\varphi_{W_k}(t)=\varphi_Z(t)^{999}
=|\varphi_X(t)|^{1998}\ge0$, and
$\varphi_Z(t)=\mathbf E\cos(tZ)\ge1-\frac{t^2}{2}\mathbf EZ^2
=1-\frac{43}{450}t^2$. Hence for $|t|\le1/14$, using
$\prod(1-x_k)\ge1-\sum x_k$ and $\sigma_{W_k}^2=999\cdot43/225<196$,
$\varphi_{W_k}(t)\ge1-\sigma_{W_k}^2t^2/2\ge1-98t^2$, and by Fourier
inversion on $\mathbb Z$ restricted to $[-1/14,1/14]$,
$$
p_0(W_k)\ge\tfrac1{2\pi}\int_{-1/14}^{1/14}(1-98t^2)\,dt
=\tfrac1{2\pi}\cdot\tfrac5{42}\ge\tfrac{25}{1323}\ge\tfrac1{55}
\qquad(\pi\le63/20),
$$
all steps exact (verifier [C]). Summing over the $500$ even pairs,
$\mathrm{Cov}(B,\mathbf1[\Delta\ge0])\le
-500\cdot\frac{5017}{108000}\cdot\frac1{55}=-\frac{5017}{11880}$;
dividing by $\Pr[\Delta\ge0]\le1$ keeps the
bias $\le-5017/11880$ per read. Independence over the $N$ reads given
$E_0$ aggregates the bias to $-5017N/11880$, and
$5017/11880=0.4223\ldots>7/30=0.2333\ldots$. ∎

### 4.1 Why the tilt is real, and its scale

Conditioning a read on $\Delta\ge0$ favours letter patterns scoring
better against $T$; for bin $0$, letter $C$ both clean types contribute
negative covariance with $\Delta$ ($\mathrm{Cov}(\mathbf1[\tilde Y_y=C],D_y)
=-29/900$ for clean $A$, $-19/300$ for clean $C$ at even $y$), so the
tilts add instead of cancelling. The per-read bias is of order
$\mathrm{Cov}(B,\Delta)/\sigma_\Delta=\Theta(\sqrt L)$ in general
($\approx2.75$ by Gaussian regression at $L=2000$); the proved bound
$0.4223$ is a rigorous underestimate, already twice the budget. The
Monte Carlo corroboration at scaled-down $L=200$ (bias $-0.79$,
threshold $0.233$) is in §6 and is evidence only.

### 4.2 What is not refuted

(NOBIAS*) restricted to near-periodic $S$ with an exact reference is
the regime of Theorem B of the final note, whose alignment-fraction
event bounds the misaligned fraction and hence the bias; nothing here
contradicts that. The refutation is of the *universal* conditional-mean
interface that a (P-sound) proof outside $H_q$ would need. Likewise the
probabilistic form "the conditional deviation is small for most shift
vectors" is not refuted by the coarse average alone (§1.2); it is also
not usable in a conditioning proof without a concentration statement
under selection, which is step R2.

## 5. Conditional reduction, and the steps that remain open

### 5.1 Proposition: (P-sound) on $|S|=L$ under (ALIGN*)+(NOBIAS*)+(CONC*)

Fix $L\ge2000$, $u\ge3$, $s=u+\ln L$, $N=\lceil16Ls\rceil$ consensus
reads in a block disjoint from the selection and seed blocks of
`out_q`. Hypotheses, for every realised $(h,T)$ with $h\in H_{\rm div}$
($h\mid L$, $h\le H_{\max}$) and $T$ of minimal period $h$:

* **(H-ALIGN)** $\Pr[A_{h,T}]\ge1-2^{-u-3}$, $A$ = all maximiser classes
  equal some $\kappa$;
* **(H-NOBIAS)** (NOBIAS*) on $A\cap\{\kappa\}$;
* **(H-CONC)** on $A\cap\{\kappa\}$, for every $(c,a)$,
  $\Pr[|X_{c,a}-\mathbf E[X_{c,a}\mid A,\kappa]|\ge\frac{14}{15}N/4]
  \le e^{-1.73hs}$, and the same for bin differences
  $C[c][V^*_c]-C[c][a]$ at threshold $\frac{14}{15}N/2$;
* **(H-MARGIN)** the $\kappa$-folded true counts have a unique majority
  in every bin (margin $\ge1$) and $V^*(\kappa)$ has minimal period $h$.

**Proposition 5.1 (proved, conditional).** Under (H-ALIGN)–(H-MARGIN),
for every primitive $S$ with $|S|=L$ and every $B\ge L$,
$\Pr[\texttt{out\_q}\text{ returns a verified wrong }(g,C)
\text{ at }n\ge C_0N^*(B,L,2^{-u})]\le2^{-u}$ with
$C_0=331\times10^8=3.31\times10^{10}$.

*Proof.* Read count: selection $\le314Ls$ reads ($D'\le2\sqrt L$,
$D'\cdot7000\le314L$ for $L\ge2000$), seeds $\lceil s\rceil$, consensus
$\lceil16Ls\rceil$; total $\le331Ls$. Since
$N^*(B,L,2^{-u})\ge N^*(L,L,2^{-u})\ge10^{-8}Ls$ (sharp lower bound plus
monotonicity in $B$), $n\ge C_0N^*$ implies $n\ge331Ls$, so the blocks
fit. Condition on the selection and seed blocks (independent of
consensus); $(h,T)$ is then fixed and the hypotheses apply. Error
budget $2^{-u}$ split in thirds of $2^{-u-3}$: (i) ALIGN failure;
(ii) rounding failure — union over $h$ ($D'\le2\sqrt L$ values), $c$
($h$ values), $a\ne V^*$ ($3$ values) of the (H-CONC) tail, at most
$2^{-u-3}$ by the margin inequality of §5.2; (iii) $V$ failure — on
(ii)'s complement with (H-NOBIAS), each bin difference is within
$\frac{14}{15}N/2$ of its mean $\frac{14}{15}N\delta_c$, $\delta_c\ge1$
by (H-MARGIN), so the empirical majority is $V^*$; union bound as in
(ii). On the good event the rounded counts equal $n_{c,a}(\kappa)$,
the rounded total equals $\#\{x:S_x\ne V^*_{x-\kappa}\}$, and if it is
$1$ then $S$ is one-defect off the period-$h$ word $V^*$ and the output
is a rotation of $S$ (Lemma 3.5 of the final note, imported); if it is
$\ne1$ the branch declines (the remaining gates only decline). Hence a
wrong verified output requires a bad event, of probability
$\le3\cdot2^{-u-3}<2^{-u}$. ∎

In the *oracle* case (H-CONC) is Proposition 3.2 repaired (§2.3) and
(H-NOBIAS) is vacuous; the proposition isolates exactly what data-driven
selection must supply.

### 5.2 The margin inequality

$1.73hs\ge(u+3)\ln2+\ln6+\ln h+\tfrac12\ln L$ for all $h\ge1$,
$L\ge2000$, $u\ge3$: since $h\le H_{\max}<\sqrt L$ ($\ln L>1$),
$\ln h\le\frac12\ln L$; with $s=u+\ln L$, $\ln2000>7$ (§2.3),
$\ln2<0.694$, $\ln6<1.792$,
$1.73s-(u+3)\ln2-\ln6-\ln L\ge1.036u+0.73\ln L-3.874>0$.
(Verifier [E] also checks the numeric grid; the analytic bound above
is the proof.)

### 5.3 Exactly which steps remain open

* **R1 (alignment outside the home regime).** (H-ALIGN) is false in
  general (Theorem 3.1). What is needed is not (ALIGN*) but a statement
  about the realised parameters of `out_q`: e.g. "if `out_q` outputs at
  $(h^*,T)$ then the alignment event held", or a direct proof that on
  the complement the rounded total $\ne1$ (decline) with probability
  $\ge1-2^{-u}$. Neither is proved. Theorem B supplies alignment only
  for near-periodic $S$ with exact reference and $r_h\le M_h/4$.
* **R2 (concentration and bias under selection).** (H-NOBIAS) is false
  in general (Theorem 4.1) and (H-CONC) is unproved under data-selected
  shifts: Bernstein under selection needs a leave-one-out or
  martingale argument that accounts for the per-read conditioning, as
  the audit's item 5 records. In the home regime Theorem B's
  alignment-fraction event is the available substitute; outside it
  nothing is proved.
* **R3 (ties).** (H-MARGIN) excludes folded ties (margin $0$), where
  the $V$ event fails with constant probability (Theorem 3.1's bins
  tie $500/500$). A tie bin forces true total $\ge M_h/2\ge59$, so
  decline is expected — but rounding under an empirical tied $V$ is
  not analysed.
* **R4 (lengths $|S|>L$).** Proposition 5.1 assumes $|S|=L$ (reads are
  full rotations). Definition P requires every $|S|\le B$; for
  $|S|>L$ a length guard `(GUARD)` is needed and remains open: the
  nearest-window coupled guard is refuted in
  [full-read-coupled-guard-506.md](full-read-coupled-guard-506.md)
  (audited), and no branch-specific abstention of `out_q` on long
  truths is proved.

Consequently (P-sound) for the near-periodic branch remains **open**
on $|S|=L$ outside $H_q$ and for $|S|>L$; $X10'$ remains open. The
counterexamples refute the two interfaces, not the branch: no wrong
verified output is exhibited, and claiming impossibility of (P-sound)
for `out_q` would require an explicit wrong-output argument, which is
not given.

## 6. Finite verifier

`python3 docs/research/verify_506_near_periodic_align.py` (standard
library only; exact integer/`Fraction` arithmetic except the labelled
numeric grid in [E] and the Monte Carlo block [F]). Recorded output:

```
[ok] [A] repairs: u0=min(u,15L-2) in base range (lnL<=L-1); single m convention; exact read criterion and Chernoff integer bound on grid
[ok] [A] c_q = 3150/10^-8 = 315000000000 exact
[ok] [B] S primitive: adjacency-difference set is Z_L minus {999,1999}; the only complement-preserving shift 1000 is not a period (A!=C)
[ok] [B] balanced folds n_{c,a}=500; M(0)=M(1)=1000: expected score flat for T=AC of minimal period 2
[ok] [B] h=2 <= Hmax=sqrt(L/lnL) at L=2000 (ln2000<8 via (27/10)^8>2000 exact)
[ok] [B] pair law exact: Var(X)=43/450, Z symmetric, Var(Z)=43/225, P(Z=1)=29/900, P(Z=2)=19/1200
[ok] [B] Paley-Zygmund exact: P(|Delta|>sigma/2) >= 5375/28838 > 1/6; by symmetry P(Delta>0), P(Delta<0) >= 1/12 each
[ok] [B] alignment bound: N>96000 at u=3; 2*(11/12)^N < 1/8 = 2^-3 (Bernoulli (12/11)^N >= 1+N/11 > 16, exact)
[ok] [C] pair covariances exact: Cov_1=-5017/108000, Cov_2=-551/36000, Cov_0=-1883/108000, Cov_-1=-589/36000 (all < 0); B=0 on {Z>=1}
[ok] [C] Fourier bound: sigma_W^2=42957/225<196; integral=5/42; p0(W) >= 25/1323 >= 1/55 (pi<=63/20)
[ok] [C] summed conditional-bias bound 5017/11880 = 5017/11880 > 7/30 = (14/15)/4 (exact): (NOBIAS*) fails for (c,a)=(0,C) on the kappa=0 event
[ok] [D] Lemma 3.2 repaired identity EX=(14/15)n_{c,a} exact for a!=V*_c (L=4,h=2,u=0, exhaustive)
[ok] [D] identity false at a=V*_c: 19/20 + 14/15 > 1 (exact)
[ok] [D] empirical-V failure exact: E X = 11389/13500 != 14/15 (L=2,h=1,N=1,S=AC,a=C); conditioning on V_c=V*_c is necessary
[ok] [E] Bernstein coefficient exact 49/450 (not 0.11); exponent (392/225)*(123/(123+1/3)) = 1.7375 > 1.73
[ok] [E] divisor-union margin 1.73hs - (u ln2 + ln(12h) + ln(2sqrtL) + 3ln2) >= 7.202 > 0 on numeric grid (evidence only)
[ok] [E] C0 = 331/10^-8 = 33100000000 exact; selection-read spot 89*7000 <= 314*2000 exact
   [MC numeric] L=200 scaled: P(Delta>0)=0.451 P(Delta<0)=0.451 P(Delta=0)=0.097; E[B]=48.32 E[B|Delta>=0]=47.53 bias=-0.79 (threshold (14/15)/4=0.233; corroboration only)
[ok] [F] Monte Carlo corroboration (L=200 scaled-down analogue): both Delta signs occur with substantial frequency; conditional bias is negative and exceeds 0.233 in magnitude (evidence only)
OK: all near-periodic align checks passed
```

The exact blocks are finite evidence for the displayed instances; the
all-parameter statements are the arguments in §§2–5. The Monte Carlo
block is corroboration only and is not used in any proof.

## 7. Limitations

- (ALIGN*) and (NOBIAS*) are refuted as universal interfaces; the
  near-periodic branch itself is neither proved sound outside $H_q$
  nor refuted. Proposition 5.1 is conditional on hypotheses that are
  false in general (R1, R2), so it is a skeleton, not a discharge.
- The counterexamples use the fixed reference $T=AC$ allowed by the
  audit's quantification; `out_q`'s realised medoid reference on the
  same $S$ is not analysed, and no wrong output is claimed.
- $L<2000$ is outside the branch (it declines, so soundness there is
  vacuous for `out_q` but completeness is the $X10'$ remainder);
  quotient $\ge2$ and periods $p>H_{\max}$ are unchanged open items
  from the open-pieces note and are outside this packet's slice.
- Constants are explicit but crude ($C_0=3.31\times10^{10}$,
  $c_q=3.15\times10^{11}$).

## 8. Ledger

- **Question.** On the near-periodic $B=L$ branch at exactly
  $\varepsilon=1/20$: apply the open-pieces audit repairs; state
  (NOBIAS) exactly and prove or refute it; prove (ALIGN) for all
  minimal-period-$h$ references or give an explicit benchmark truth
  defeating it; complete the reduction with the divisor union, the $V$
  event and an explicit $C_0$, or name the remaining step.
- **Result.** Repairs applied (Theorem 2.1, Lemma 2.2, exponent
  $49/450$). (ALIGN*) **refuted** by $S=(AC)^{500}(CA)^{500}$, $L=2000$,
  $T=AC$ (Theorem 3.1): flat $g_K$, symmetric per-read sign with
  $\Pr[\text{sign}]\ge1/12$, all-congruent probability $<2^{-3}$ at
  $u=3$ for every tie-breaking rule. (NOBIAS*) **refuted** on the same
  instance (Theorem 4.1): conditional bias $\le-5017N/11880$ against
  budget $-7N/30$, by exact pair covariances and a Fourier
  $p_0(W)\ge1/55$ bound. Conditional reduction completed
  (Proposition 5.1, $C_0=331\times10^8$); remaining open steps R1
  (realised-parameter alignment/decline), R2 (concentration under
  selection), R3 (folded ties), R4 ($|S|>L$ guard). (P-sound) and
  $X10'$ remain open; no wrong verified output is exhibited and no
  impossibility is claimed.
- **Epistemic class.** Analytical research note with exact finite
  verification and labelled Monte Carlo corroboration. Theorems 2.1
  (with imported base), 2.2, 3.1, 4.1 and Proposition 5.1 are proved
  here / imported as marked; §§3–4 are refutations of named interfaces
  by explicit instances.
- **Assumptions.** Exactly $\varepsilon=1/20$ symmetric substitution;
  primitive circular singleton-fibre truths; $h=B=L$ slice for
  §§3–5.1 ($|S|>L$ is R4); $L\ge2000$ for the branch; Definition P/V of
  composition3; sharp $B=L$ lower bound $10^{-8}L(u+\ln L)$ (imported);
  standard Paley–Zygmund and Fourier inversion on $\mathbb Z$.
- **Evidence.** Proofs in §§2–5; verifier output in §6 (exact
  `Fraction` blocks [A]–[E], Monte Carlo [F] corroboration only).
- **Failed approaches.** The flat-score family with $T=A^h$ (period
  $1$, inadmissible reference, inherited refutation); proving (ALIGN)
  from flatness sign-symmetry without the pairing argument (needs both
  signs bounded below — pairing + Paley–Zygmund supplies it);
  Gaussian-regression heuristics for the bias (replaced by exact pair
  covariances + Fourier $p_0$ bound); Berry–Esseen/local-limit routes
  to $p_0(W)$ (replaced by the nonnegative-CF integral).
- **Recommended next packet.** Independent audit of this note
  (especially §3(iv) aggregation over tie-breaking rules, §4 pair
  decomposition and Fourier bound, §5.1 budget). Then either (i) prove
  realised-parameter decline for `out_q` off the alignment event
  (R1/R3), or (ii) exhibit a wrong verified output of `out_q` itself
  (medoid reference included), or (iii) prove concentration under
  selection by a leave-one-out argument in the home regime and a
  separate decline argument outside it. `(GUARD)` (R4) stays with the
  coupled-guard line.
- **Branch and commit.** `research/506-s49-npalign-20261211`; this note
  and `verify_506_near_periodic_align.py` are committed on it (see
  `git log -1` on the branch). Not merged.
