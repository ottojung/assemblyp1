# Near-periodic decline: realised-parameter decline on uniform-gap folds (R3 closed, R1 far-field closed), and certification of `5017/11880` (#506, milestone 2, B = L slice, h = L)

Status: **research note; independently audited in
`near-periodic-decline-audit-506.md` (`319fe38`): PASS with repairs (no
FAIL). The constant `5017/11880` is certified; Theorem 3.1 (decline under
(H-GAP)) is correct with no hidden ALIGN/NOBIAS/selection/V assumption; ties
are closed in the decline direction and R1 only in the far field; the repairs
are textual and bookkeeping (the kept `j = -1` term, the finite-max lemma's
range, the general-gamma target phrasing, the inherited read-ceiling case
split, a floating-point block labelled exact). The marginal band, total >= 2,
R2, R4 and X10' stay open**, session 49, 2026-12-11, branch
`research/506-s49-npsteps-20261211`, base `origin/optimal-noisy` at
`914a27ed`. Prepared by SubQ Savant 1.4 Free (managed agent identity,
Subquadratic). No Lean, no merge, no manuscript or slide change. This note
works only on the $B=L$ branch ($h=L$) at exactly $\varepsilon=1/20$. It
does not solve milestone 2, does not discharge $X10'$, and claims no
general lower bound.

**Headline results.** (1) The constant `5017/11880` of the align note's
Theorem 4.1 is **certified**: the audit showed the printed telescoping
chain is the expansion for $\{\Delta>0\}$, not
$E_0=\{\Delta\ge0\}$; the corrected $\{\Delta\ge0\}$ expansion together
with a sharper rigorous Fourier bound
($p_0(W)\ge c_0\approx0.0235$, $p_1(W)$ recursion) proves a per-read bias
of at least $5017/11880$ in magnitude, so the (NOBIAS*) refutation stands
with the same constant, by a repaired proof (Theorem 2.1). (2) The
realised-parameter decline property for `out_q` is **proved under an
explicit uniform-gap hypothesis** (Theorem 3.1): whenever the realised
$(h^\*,T)$ has an exactly uniform-gap bin (in particular any tied bin),
`out_q`'s top-frequency gate fails — hence the branch declines — with
probability at least $1-\delta/C_0$ at the stated read budget
($331Ls+2\sqrt L+2$), in the inherited $O(nL)$ work. The argument
conditions only on the left-out selection/seed blocks (leave-block-out),
needs no (ALIGN), no (NOBIAS), no concentration under selection, and no
$V$-event conditioning: $V$ is discharged for this slice. (3) Applied to
the flat refutation instance $S=(AC)^{500}(CA)^{500}$: at **every**
$h\in H_{\rm div}$ the fold is uniform-gap, so `out_q` declines with
probability at least $1-\delta/C_0$ whatever $(h^\*,T)$ is realised —
the branch-level decline conclusion the audits left open. The gap-free
(marginal-band) case, the high-frequency total $\ge2$ case, and R2/R4
remain honestly open (§4).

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
[near-periodic-align-506.md](near-periodic-align-506.md) with
[near-periodic-align-audit-506.md](near-periodic-align-audit-506.md)
(Theorems 3.1, 4.1, Proposition 5.1, steps R1–R4; the corrected read
ceiling $331Ls+2\sqrt L+2$; the failed $V_c=V_c^\*$ repair; the failed
printed telescoping chain and its rigorous repair $11611/45672$);
[near-periodic-open-pieces-506.md](near-periodic-open-pieces-506.md) with
[near-periodic-open-pieces-audit-506.md](near-periodic-open-pieces-audit-506.md)
(Lemma 3.1 expectation, repaired Lemma 3.2, exponent $49/450$);
[near-periodic-final-506.md](near-periodic-final-506.md) with
[near-periodic-final-audit-506.md](near-periodic-final-audit-506.md)
(the `out_q` specification and decline gates of §4.1, imported here in
§1.2; the repaired alignment-fraction event);
[near-periodic-full-read-506.md](near-periodic-full-read-506.md)
($h=L$ full-rotation read law);
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (Definitions P/V,
$X10'$, Remark 3.3'').

Companion bounded verifier:
[`verify_506_near_periodic_decline.py`](verify_506_near_periodic_decline.py)
(standard library only; exact integer and `Fraction` arithmetic except
lines labelled numeric / Monte Carlo). Recorded output in §5.

Labels: **proved** (written argument), **verified finite** (exact bounded
computation, evidence only), **numeric** (floating point / labelled grid,
evidence only), **imported** (proved in an accepted note), **open**,
**conjecture** (labelled, one-way).

## 0. Result summary

| Item | Verdict |
|---|---|
| Corrected $\{\Delta\ge0\}$ covariance expansion (§2.1) | **proved** (Lemma 2.1; replaces the printed $\{\Delta>0\}$ chain) |
| Sharper rigorous Fourier bounds $p_0(W)$, $p_1(W)$ (§2.2) | **proved** (Lemma 2.2, 2.3) |
| Constant $5017/11880$ (per-read bias $\ge$ it in magnitude) | **CERTIFIED** (Theorem 2.1; audit verdict 3d repaired, constant stands) |
| Leave-block-out decline skeleton (§3.1) | **proved** (Lemma 3.1; no selection hypothesis) |
| Uniform-gap realised decline, incl. all tied bins (R3) | **proved** (Theorem 3.1; $V$ discharged) |
| Far-field R1 (gap instances) decline | **proved** (same theorem; marginal band open) |
| Flat instance $(AC)^{500}(CA)^{500}$ declines at every $h\in H_{\rm div}$ | **proved** (Corollary 3.2) |
| Marginal band, high-frequency total $\ge2$, R2, R4 | **open** (§4) |
| (P-sound) for the near-periodic branch; $X10'$ | **open** (unchanged) |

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
$u=r+s\in\mathbb Z_h$; in $r$-aligned coordinates
$\tilde Y_y=Y_{y+r}$ the law given $r$ is $r$-independent with clean
word $S$ (imported). For shift class $\kappa$ the folded counts are
$n_{c,a}(\kappa)=\#\{j:S_{c-\kappa+jh}=a\}$.

Standard toolbox (imported, used without re-proof): $\cos y\ge1-y^2/2$;
$1-x\le e^{-x}$ and $\ln(1+x)\ge x/(1+x)$ for the stated ranges;
Hoeffding's inequality for sums of independent bounded variables;
$E[\max_{i\le K}Z_i]\le\bar E+ \frac32\sqrt{M\ln K/2}$ for $Z_i$ sums
of $M$ independent centred $[{-1},1]$-range variables ($K\ge4$; the
constant $3/2$ absorbs the $1+1/(2\ln K)$ factor since $\ln K\ge1$);
$e^7\ge2^{10}$ (hence $\ln2\le7/10$), $2.8^7<2000$ (hence
$\ln2000>7$), $e^{4}\cdot(1+0.22+0.22^2/2)\ge68$ (hence
$\ln68\le4.23$), $\pi\le63/20$; all numerical instances are checked
exactly in the verifier. Monotonicity of $\ln$ and $e^x$ is standard.

### 1.1 The pair law (imported, rechecked)

Pair one $A$-clean with one $C$-clean even position (the align note's
§4 decomposition at $T=AC$, $L=2000$): $B_k\in\{0,1,2\}$ observed
$C$'s, $Z_k$ the $D$-sum, $Z=X+X'$ with
$X\in\{+1\ (19/20),\ 0\ (1/30),\ -1\ (1/60)\}$ and $X'$ an independent
copy of $-X$. Exact (imported, audit PASS; rechecked by enumeration in
the verifier): $E Z^2=43/225$,
$\Pr[Z=1]=29/900$, $\Pr[Z=2]=19/1200$,
$p_0(Z)=1627/1800$, $q_1:=p_1(Z)=29/900$,
$\mathrm{Cov}(B_k,{\bf1}[Z_k\ge1])=-5017/108000$,
$\mathrm{Cov}_2=-551/36000$,
$\mathrm{Cov}_0=-1883/108000$,
$\mathrm{Cov}_{-1}=-589/36000$ (all $\le0$); $B_k=0$ on $\{Z_k\ge1\}$.
$W_k$ denotes the sum of the other $999$ iid pair $Z$'s, independent of
$(B_k,Z_k)$; $W_k$ is symmetric, $\sigma_{W_k}^2=999\cdot43/225
=42957/225<196$ (exact).

### 1.2 The `out_q` decline gates (imported spec)

`out_q` (final note §4.1, audited PASS): if $L<2000$ or
$n<\lceil CLs\rceil$ decline; else Theorem-F block (selection reads),
then disjoint seed and consensus blocks ($K=\lceil s\rceil$ seeds,
$N=\lceil16Ls\rceil$ consensus) folded at the realised $h^\*$;
decline (fixed word, no certificate) unless **all** hold: $h^\*$
defined; $V$ of minimal period exactly $h^\*$; every bin top frequency
$\ge3/4$; every class defect cap $\le M_{h^\*}/4$; rounded total $==1$.
All blocks are disjoint (imported). Work is worst-case $O(nL)$
(imported, audited). The consensus block size satisfies
$N\ge16L(u+\ln L)\ge16L(u+7)$ for $L\ge2000$ (since $\ln L\ge\ln2000>7$).

### 1.3 Realised parameters, the (DECLINE) statement, and $V$

Fix the outcome of the selection and seed blocks; write $h^\*$ for the
realised divisor and $T$ for the realised reference. Say a realised
$q=(h^\*,T)$ is *wrong* if the exact fold of $S$ at $h^\*$ has folded
total $\ge2$ (any output with total $1$ would then not be a rotation of
$S$; total $1$ determines $[S]$ by imported Lemma 3.5).

**Definition (H-GAP-$\gamma$).** At realised $h^\*$ with a distinguished
bin $c$,
$\max_{\kappa\in\mathbb Z_{h^\*}}\max_{a}n_{c,a}(\kappa)\le(3/4-\gamma)M_{h^\*}$.
A tied bin ($f^\*\le1/2$) satisfies (H-GAP-$1/4$); the margin is exact-word,
hence checkable without any probabilistic assumption.

**Target (DECLINE).** For every wrong realised $q$ satisfying
(H-GAP-$\gamma$) with $\gamma$ in the proved range,
$\Pr[\text{`out\_q` declines}\mid h^\*,T]\ge1-\delta/C_0$ with
$C_0=331\times10^{8}$, at consensus size $N$ inside the corrected
ceiling $331Ls+2\sqrt L+2$, in $O(nL)$ word-RAM time.

**On $V$.** The proof below never conditions on $V_c=V_c^\*$ and never
uses the empirical majority identity: it bounds the empirical top count
directly. $V$ is therefore **discharged** for this slice; no extra
probabilistic hypothesis is used. The explicit extra hypothesis beyond
the scope lock is (H-GAP-$\gamma$) (an exact-word property of
$(S,h^\*)$) plus block-disjointness (architectural, true by the
imported spec). Both are **P-sound-compatible**: they assume no
unproved interface and no false identity.

## 2. Certification of the constant $5017/11880$

### 2.1 The corrected $\{\Delta\ge0\}$ expansion (proved)

**Lemma 2.1 (proved).** With $g(z)=\Pr[W_k\ge-z]$,
$$
\mathrm{Cov}(B_k,{\bf1}[\Delta\ge0])
=\sum_{j}\mathrm{Cov}(B_k,{\bf1}[Z_k\ge j])\,\Pr[W_k=-j],
$$
the sum over $j\in\{-2,-1,0,1,2\}$ (outside, the indicators are a.s.
constant). Dropping the non-positive $j=-1$ term
($\mathrm{Cov}_{-1}\Pr[W_k=+1]\le0$) and the non-positive $j=+2$ term,
and using symmetry $\Pr[W_k=\pm1]=p_1(W_k)$,
$$
\mathrm{Cov}(B_k,{\bf1}[\Delta\ge0])
\le-\frac{1883\,p_0(W_k)+6784\,p_1(W_k)}{108000}.
$$
*Proof.* $E[{\bf1}[\Delta\ge0]\mid Z_k=z]=g(z)$ and
$g(z)=\sum_m{\bf1}[z\ge-m]p_{W_k}(m)$; covariance is linear in $g$ and
all sums are finite. ∎

Summing over the $500$ even pairs and dividing by
$0<\Pr[\Delta\ge0]\le1$ gives per-read conditional bias at most
$-500(1883p_0+6784p_1)/108000$. The threshold for (NOBIAS*) failure is
$7N/30$; the constant $5017/11880$ follows iff
$1883p_0+6784p_1\ge5017/55$ (since $216/11880=1/55$).

### 2.2 Sharper rigorous Fourier bounds (proved)

**Lemma 2.2 (proved).** $p_0(W_k)\ge c_0:=10I/63\approx0.02349$ for all
$0\le k\le999$, where $I=T_0-T_1+T_2-T_3$ is the exact rational of the
verifier [B] ($\approx0.14799$).
*Proof.* $\varphi_{Z}(t)=E\cos(tZ)\ge1-t^2EZ^2/2=1-ct^2$ with
$c=43/450$, so on $|t|\le a=1/10$,
$\varphi_{W_k}=\varphi_Z^k\ge(1-ct^2)^k\ge(1-ct^2)^{999}$
($0\le1-ct^2\le1$ there). The alternating binomial bound
$(1-x)^{999}\ge T_0(x)-T_1(x)+T_2(x)-T_3(x)$ holds for
$x=ct^2\le43/45000$: terms decrease from $T_3$ since
$T_{j+1}/T_j=(999-j)x/(j+1)\le996x/4<1$ (verifier [B]).
Fourier inversion on $[-a,a]$ with $\varphi\ge0$ gives
$p_0\ge(2\pi)^{-1}\int_{-a}^{a}\ge I/(63/10)$. ∎

**Lemma 2.3 (proved).** $p_1(W_{999})
\ge c_0\cdot\frac{58}{173}\cdot(1-2^{-100})\approx0.007876$.
*Proof.* $p_1(W_n)\ge p_0(W_{n-1})q_1+p_1(W_{n-1})q_0$ (terms $z=0,1$;
all terms $\ge0$), so with Lemma 2.2,
$b_n\ge c_0q_1(1-q_0^n)/(1-q_0)$; $q_1/(1-q_0)=58/173$ and
$q_0^{999}\le e^{-999\cdot173/1800}\le e^{-70}\le2^{-100}$ since
$999\cdot173/1800\ge70$ and $e^7\ge2^{10}$ (verifier [C], exact). ∎

**Theorem 2.1 (proved).** The corrected expansion gives per-read
conditional bias at most $-5017/11880<-7/30$: the constant
$5017/11880$ is **certified** (audit verdict 3d repaired; the constant
stands, the printed proof is replaced).
*Proof.* Lemmas 2.1–2.3 and
$1883c_0+6784b_1\ge5017/55$ (verifier [C], exact
$97.66\ldots\ge91.21\ldots$). Aggregating over the $N$ independent
reads given $E_0$ multiplies by $N$. ∎

## 3. Realised-parameter decline on uniform-gap folds

### 3.1 Leave-block-out skeleton (proved)

**Lemma 3.1 (proved).** Condition on the selection and seed blocks
(left out of the consensus block). Then the $N$ consensus reads are
iid, the reference $T$ is fixed, and each read's aligned bin-$c$
contribution is a function of that read only. For the distinguished
bin $c$, with $C_i\in[0,M]$ the top-letter count of read $i$,
$$
E[C_i]\le f^\*M+M/60+\frac32\sqrt{\frac{M\ln(4h^\*)}{2}},\qquad
f^\*=\max_{\kappa,a}\frac{n_{c,a}(\kappa)}{M}.
$$
*Proof.* $E[\text{count of }a\text{ under shift }s]
=\sum_{y}K(S_y,a)\le\max_\kappa n_{c,a}(\kappa)+M/60$ ($K\le1$ for
matches, $1/60$ else). Maximising over letters and the realised shift,
then over all $(s,a)$ ($K=4h^\*\ge4$ terms), the finite-maximum lemma
of §1 gives the tilt term; selection can only pick among the $h^\*$
shifts, so the max bound covers every selection rule. ∎

No (ALIGN), no (NOBIAS), no $V$-conditioning is used anywhere.

### 3.2 The decline theorem (proved)

**Theorem 3.1 (proved).** Under (H-GAP-$\gamma$) at realised $h^\*$,
with $g=M(3/4-f^\*-1/60)-\frac32\sqrt{M\ln(4h^\*)/2}>0$,
$$
\Pr[\text{`out\_q` passes the top gate}\mid h^\*,T]
\le\exp\!\left(-2N(g/M)^2\right).
$$
In particular for every tied bin ($f^\*\le1/2$), with the uniform
bracket $\ln(4h)/(2M)\le423/23800$ (proved below),
$\mathrm{tilt}\le M/5$, $g\ge M/30$, and
$$
\Pr[\text{pass}]\le\exp(-N/450)\le2^{-u}/C_0\le\delta/C_0,
\qquad N\ge16L(u+\ln L).
$$
*Proof.* Passing needs some bin $\ge\frac34MN$; use the distinguished
gap bin and Hoeffding (range $M$). Uniform bracket: for $L=2000$,
$h\le16$: $\ln(4h)/(2M)=h\ln(4h)/(2L)\le16\ln64/4000\le423/23800$
($\ln64=6\ln2\le4.2$); for $L>2000$ the ratio
$\ln(4h)/(2L/h)$ is maximised at $L=\max(2000,7h^2)$:
$h\le16$ gives $\le16\ln64/4000$, $h\ge17$ gives
$\le\ln(4h)/(14h)\le\ln68/238\le4.23/238\le423/23800$
($\ln68\le4.23$; $\ln(4h)/(14h)$ decreases for $h\ge1$).
Hence $\mathrm{tilt}^2/M^2\le(9/4)(423/23800)\le1/25$ (exact:
$3807\cdot25\le95200$) and $g/M\ge3/4-1/2-1/60-1/5=1/30$.
Error $\le e^{-N/450}$; $N/450\ge16\cdot2000(u+7)/450\ge0.7u+25\ge
u\ln2+\ln C_0$ (verifier [D]: base $711.1\ge46$, $u$-slope
$71.1\ge0.7$, $\ln C_0\le25$, $\ln2\le0.7$; $2^{-u}\le\delta$). ∎

**Corollary 3.2 (proved).** For $S_{\rm flat}=(AC)^{500}(CA)^{500}$,
$L=2000$, at every $h\in H_{\rm div}=\{1,2,4,5,8,10,16\}$ all bins are
uniform-gap ($f^\*\le1/2$ for $h\le10$ and $h=1$; $f^\*=63/125$ at
$h=16$; verifier [E], exact), so `out_q` declines with probability
$\ge1-\delta/C_0$ whatever $(h^\*,T)$ is realised. The $h=16$
($\mathrm{gap}=103M/3000$, exponent $\ge754$ nats) and $h=1$
($\mathrm{gap}\ge400$, exponent $\ge25600$ nats) budgets are exact in
[E]. Since the exact folded total is $\gg1$ at every $h$, every
realised $q$ is wrong, and no wrong verified output occurs.

## 4. What stays open (honest list)

* **Marginal band.** (H-GAP-$\gamma$) with $\gamma$ below the proved
  range (exact max-frequency in $(1/2,\,3/4-1/60+\text{tilt})$,
  i.e. top frequencies that selection tilt could plausibly bridge):
  needs R2 concentration/bias control under selection; **open**.
* **High-frequency total $\ge2$.** Wrong-$q$ realisations with all bins
  $\ge3/4$-unanimous and exact total $\ge2$ (quotient-like): rounding to
  exactly $1$ requires two-sided rounding control under selection;
  **open** (part of R2).
* **R2.** (H-NOBIAS)+(H-CONC) under data-selected shifts in general;
  the leave-block-out skeleton (Lemma 3.1) removes cross-read
  dependence but not the per-read conditional-mean tilt; **open**.
* **R4.** Lengths $|S|>L$ (`(GUARD)`): untouched by this packet, stays
  with the coupled-guard line; **open**.
* **(P-sound)/$X10'$.** Theorem 3.1 closes R3 (ties) and the far-field
  part of R1; full (P-sound) for `out_q` and $X10'$ remain **open**.

## 5. Finite verifier

`python3 docs/research/verify_506_near_periodic_decline.py` (standard
library only; exact integer/`Fraction` arithmetic except the lines
labelled numeric / MC). Recorded output:

```
[ok] [A] pair law exact: E[B]=29/30, P(Z=1)=29/900, P(Z=2)=19/1200, E[Z^2]=43/225; Cov_1=-5017/108000, Cov_2=-551/36000, Cov_0=-1883/108000, Cov_-1=-589/36000 (all <= 0); B=0 on {Z>=1}
[ok] [B] Fourier central integral exact: I = 8740928053223/59062500000000 = 0.1479945; p0(W_k) >= c0 = 10I/63 = 8740928053223/372093750000000 = 0.0234912 for all k<=999
[ok] [C] p1(W) >= c0*58/173*(1-2^-100) = 856887568275672627187925395602460155441427/108801975648613843944436474853720064000000000 = 0.0078757; 1883*p0 + 6784*p1 >= 31130460463622051757391505768694768071838479897/318755788033048370930966234923008000000000000 = 97.6624 >= 5017/55 = 91.2182 (exact): per-read bias >= 5017/11880 in magnitude
[ok] [D] decline budget exact: tilt<=1/5, gap>=1/30, base N/450 = 711.1 >= 46 = 3ln2+lnC0 envelope; u-slope 71.1 >= 0.7 dominates
    [E] h=1 M=2000 max bin letter count over (c,kappa) = 1000
    [E] h=2 M=1000 max bin letter count over (c,kappa) = 500
    [E] h=4 M=500 max bin letter count over (c,kappa) = 250
    [E] h=5 M=400 max bin letter count over (c,kappa) = 200
    [E] h=8 M=250 max bin letter count over (c,kappa) = 125
    [E] h=10 M=200 max bin letter count over (c,kappa) = 100
    [E] h=16 M=125 max bin letter count over (c,kappa) = 63
[ok] [E] flat-instance folds exact: f*<=1/2 for h<=10 (ties), f*=63/125 at h=16, f*=1/2 at h=1
[ok] [E] instance budgets exact: h=16 gap 103/3000, exponent >=754 nats; h=1 gap >=400, exponent >=25600 nats (both >> 27.1 envelope)
[ok] [F] divisor bound D'<=2sqrt(L) rechecked on grid (exact enumeration)
    [numeric] worst-case ratio consistent with the 423/23800 uniform bracket (evidence only)
    [MC] Monte Carlo corroboration only: tied-bin empirical top frequency stays below 3/4 in all reps (not used in any proof)
OK: all near-periodic decline checks passed
```

The exact blocks are finite evidence for the displayed instances; the
all-parameter statements are the arguments in §§1–3. The numeric/MC
lines are corroboration only.

## 6. Limitations

* Theorem 2.1 certifies the constant with a repaired proof; it does not
  revive the printed telescoping chain, which remains invalid.
* Theorem 3.1 proves decline only under (H-GAP); the marginal band and
  high-frequency total $\ge2$ need R2. No wrong verified output of
  `out_q` is exhibited, and no impossibility is claimed.
* Constants are explicit but crude ($C_0=331\times10^8$ inherited;
  tilt constant $3/2$ unoptimised). $L<2000$ is outside the branch.
* No length selector, no $B>L$ statement, no milestone completion,
  no Lean.

## 7. Ledger

* **Question.** On the near-periodic $B=L$ branch at exactly
  $\varepsilon=1/20$: (i) certify or correct the constant
  $5017/11880$ (exact $p_z(W)$ or sharper rigorous Fourier bound);
  (ii) prove or refute the realised-parameter decline property for
  `out_q` (audit R1/R3) at the corrected read ceiling
  $331Ls+2\sqrt L+2$ in $O(nL)$ word-RAM, discharging $V$ or stating
  the extra hypothesis and its P-sound-compatibility; leave-one-out
  argument where helpful.
* **Result.** (i) **Certified**: corrected $\{\Delta\ge0\}$ expansion
  (Lemma 2.1) + sharper Fourier bounds $p_0\ge0.0235$, $p_1\ge0.00788$
  (Lemmas 2.2–2.3) give bias $\ge5017/11880$ (Theorem 2.1); the printed
  chain stays invalid. (ii) **Proved under (H-GAP)**: leave-block-out
  decline (Theorem 3.1) with $V$ discharged; extra hypothesis is the
  exact-word gap + block-disjointness, P-sound-compatible. R3 closed
  (ties), R1 far-field closed; flat instance declines at every
  $h\in H_{\rm div}$ (Corollary 3.2). Marginal band, high-frequency
  total $\ge2$, R2, R4, (P-sound), $X10'$ stay open.
* **Epistemic class.** Analytical research note with exact finite
  verification and labelled Monte Carlo corroboration. Theorem 2.1
  (Lemmas 2.1–2.3) and Theorem 3.1 (Lemma 3.1) with Corollary 3.2 are
  proved here; base branch, read law, gates, ceiling and lower bound
  are imported as marked.
* **Assumptions.** Exactly $\varepsilon=1/20$ symmetric substitution;
  primitive circular singleton-fibre truths; $h=B=L$ slice;
  $L\ge2000$; $u\ge3$; Definition P/V of composition3; sharp $B=L$
  lower bound $10^{-8}L(u+\ln L)$ (imported); standard toolbox
  inequalities of §1.
* **Evidence.** Proofs in §§1–3; verifier output in §5 (exact blocks
  [A]–[F], numeric/MC corroboration only).
* **Failed approaches.** Exact $p_z(W)$ by 999-fold DP convolution
  ( infeasible numerator sizes; replaced by the Fourier integral with
  cubic Taylor remainder); proving gap-free universal decline
  (selection tilt $\Theta(\sqrt M)$ per read defeats thresholds on
  marginal instances — left open honestly); $V_c=V_c^\*$ conditioning
  (already refuted by the audit, not reused).
* **Recommended next packet.** (i) R2: concentration/bias under
  selection for the marginal band via a leave-one-out or martingale
  argument (Lemma 3.1 removes cross-read dependence; the per-read
  tilt is the remainder); (ii) high-frequency total $\ge2$ decline
  (two-sided rounding under selection); (iii) independent audit of
  this note (especially Lemma 2.2–2.3 brackets, Lemma 3.1 tilt, and
  the uniform-bracket monotonicity); (iv) `(GUARD)` (R4) stays with
  the coupled-guard line.
* **Branch and commit.** `research/506-s49-npsteps-20261211`; this note
  and `verify_506_near_periodic_decline.py` are committed on it (see
  `git log -1` on the branch). Not merged.