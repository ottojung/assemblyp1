# The full-read minimax sample size at 5% noise: $N^*(L,L)=\Theta(L(t+\log L))$ (#506)

Status: **research note, independently audited** in
`full-read-nstar-sharp-audit-506.md` (both bounds PASS for the declared
single-strand oriented read law; the stated ln 2, ln 3 bounds give 15.5, not
15.4, and the final chain still closes; under a double-strand read model the
target would have to be the rotation/reversal class), session 49, 2026-12-11, branch
`research/506-s49-blnstar-20261211`, prepared by Muse Ember 1.1 Free
(managed agent identity, OpenCode). No Lean, no merge, no manuscript or
slide change. This note settles only the computationally unrestricted
sample threshold at $B=L$. It does **not** give an $O(nL)$ algorithm,
does not solve milestone 2, is not length-blind, and does not claim
milestone completion. An independent audit of this note (2026-12-11)
found no fatal gap; its minor §4 repairs (support transitivity,
supported-class wording, multiset representations, sign of $R$) are
incorporated below.

Controlling plan: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(owner directive 2026-12-08, exactly $\varepsilon=1/20$ symmetric
substitution). Scope lock followed: exactly $5\%$ symmetric substitution,
primitive circular singleton own-length $L$-spectrum fibre truths,
branching allowed, $n$ iid uniform-start oriented reads of common length
$L$, estimator gets neither $h$ nor $B$ in the general problem; for the
$B=L$ threshold below the unrestricted comparator is allowed, per the
plan, to know $B=L$.

Companion bounded verifier:
[`verify_506_s49_blnstar.py`](verify_506_s49_blnstar.py) (standard library
only; exact `Fraction`/integer arithmetic except where a check is
labelled numeric). Recorded output is in §6.

## 0. Result

Uniformly in $L\ge2$ and $0<\delta\le1/8$, put $t=\log_2(1/\delta)$
(so $t\ge3$). For primitive circular singleton-fibre truths of length
$L$ at exactly $5\%$ symmetric substitution noise,

$$
10^{-8}\,L\,(t+\ln L)\ \le\ N^*(L,L,\delta)\ \le\ 15000\,L\,(t+\ln L).
$$

Here $\log L$ in the packet statement is read as $\ln L$; $\ln L$ and
$\log_2 L$ differ by the constant $\ln2$, so this is the scale
$\Theta(L(t+\log L))$. The lower constant is $10^{-8}$; the upper
constant comes from the threshold $14000$ in (C) plus integer rounding
($14000X+1\le15000X$ for $X=L(t+\ln L)\ge6$), with $14000$ a crude
rational bound verified exactly (§4.1).

- **Lower bound (§3).** One-defect pair $A^{L-1}C$ vs $A^{L-1}G$ gives
  the $Lt$ term by a binary affinity test with per-read
  $KL\le K_1/L$, $K_1=29792/5$. Two-defect spacings
  $d=1,\dots,\lfloor(L-1)/2\rfloor$ give the $L\ln L$ term by Fano with
  per-read $KL\le K_2/L$, $K_2=4135405568/225$. Both KL bounds are
  $\chi^2$ bounds against the all-$A$ law $P_0$; the two-defect one is
  the orthogonality computation sketched in the archived full-length
  note, here carried out with explicit constants (no import of its
  unaudited status).
- **Upper bound (§4).** All one-hot pattern counts of order
  $r\le9$ at distinct offsets are recovered exactly from
  $n=O(L(t+\ln L))$ reads (Bernstein). Equality of these counts
  determines a word up to rotation: scalar moments of order $\le9$
  determine all zero-sum Fourier products of length $\le9$, and these
  determine the Fourier phases up to one global character. The latter
  is proved by unit-sum representations in $\mathbf Z_d$ (at most $3$
  units), a cocycle/local reconstruction on each order-$d$ frequency
  class, and generalized-CRT alignment of the per-order characters.
  Unrestricted search over the $\le4^L$ words then gives the decoder.
  No $O(nL)$ runtime is claimed; the search is unrestricted, as
  $N^*$ allows.

A naive maximum-likelihood union bound over the $4^L/L$ rotation
classes is **not** used: the mixture affinity bound
$\rho(P_S,P_{S'})\le L\rho_1^{d_{\rm cyc}}$ is vacuous for the closest
pairs ($d_{\rm cyc}=1$), and a per-read divergence bound
$\ge c\,d_{\rm cyc}/L$ for all pairs is not proved here (and is not
needed). §5 records this failed route precisely, because the yardstick
for fast $h=L$ decoders is the $\Theta(L(t+\log L))$ rate above, not a
divergence shell bound.

## 1. Setting

Alphabet $\Sigma=\{A,C,G,T\}$. Channel: $K(a,a)=19/20$,
$K(a,b)=1/60$ for $a\ne b$; inverse $M=K^{-1}$,
$M(a,a)=59/56$, $M(a,b)=-1/56$ ($a\ne b$), $\alpha:=59/56$.

$N^*(L,L,\delta)$ is the least $n$ for which a randomized estimator
(allowed to depend on $L,\delta,n$ and on the knowledge $B=L$; no
computation bound) satisfies, for every promised truth $S$,
$\Pr[\text{output rotation class}=[S]]\ge1-\delta$. Truths are
primitive circular words of length $h=L$ with singleton own-length
$L$-spectrum fibre. Reads are iid: choose a uniform rotation of $S$,
then apply $K$ independently per coordinate. Write $q_S$ for the
one-read law:
$q_S(y)=\frac1L\sum_{r\in\mathbf Z_L}\prod_i K(S_{i+r},y_i)$.

Norms/identifiers $0\le i<L$ are read modulo $L$. Rotation classes are
orbits under cyclic shift; outputs are compared up to rotation.

**Lemma 1.1 (promise automatic at $h=L$).** Every length-$L$ word has
singleton own-length spectrum fibre.

*Proof.* The own-length $L$-spectrum is the multiset of the $L$
rotations. If $W$ (length $L$) has the same multiset, then $W$ itself,
the rotation by $0$, occurs in that multiset, hence equals a rotation
of $S$. So the fibre is $\{[S]\}$. ∎

Thus the $B=L$ promised class is exactly the primitive circular words
of length $L$. Standard ingredients used below and labelled as such:
Bernstein's inequality for bounded iid sums, Fano's inequality,
$\log x\le x-1$, Jensen, and the generalized Chinese remainder theorem
(proved in outline in §4.3). No other external theorem is imported.

## 2. What was re-checked in the notes relied on

The packet named four sources. Their status after re-reading, and
precisely what this note does or does not import from them:

| Source | Status used here |
|---|---|
| `full-read-degeneracy-sharp-rate-506.md` on `origin/optimal-noisy` + audit `full-read-degeneracy-audit-506.md` (commit `26b2431`) | **Audit verdicts adopted.** Theorem 4.1 (exact labelled pair counts) is audited **only at $h=L$**; its $h>L$ clause and its deterministic $h=L$ vs $h>L$ test are **rejected by the audit** (observability counterexamples) and are not used. This note needs no length test: the $B=L$ comparator knows $B$. The pair-counts-at-$h=L$ concentration idea is re-derived in §4.1 for orders $\le9$, not imported. |
| `pair-spectrum-phase-ambiguity-506.md` (`fc91c56`, unaudited) | Re-read line by line. Its §5.1 repeats the rejected uniform pair theorem and deterministic length test of the full-read note; **not relied on**. Its Fourier identity (pair data $=F(k)F(k)^*$) and Galois equivariance are standard and are re-derived where needed (§4.3 uses only $F$ support invariance, proved there). Its Proposition 4.2/§5 census values are not used. |
| `pair-class-decoder-506.md` (`090377a`, unaudited) | Re-read. Its two refutations (non-integral phases at $L=7$; triple collision at $L=12$) are finite computations that are **not needed** here: §4 bypasses pair-class enumeration entirely (brute force over words matching order-$\le9$ counts). Its variance lemma for order-$r$ moments is re-derived in §4.1 with a sharper constant. Its conditional decoder (Thm 6.1) is not used. |
| `noisy5-channel-algebra-lower-506.md` (`15dd634`) and archived `full-length-noisy-sharp-506.md` §1 | The Lean packet correctly records that no note on `main` proved the $B=L$ lower bound. The archived §1 two-defect Fano sketch is **re-derived from scratch in §3** with explicit $\varepsilon=1/20$ constants; the archived §3–§3.4 constructive phase/precision algorithm is **not imported** — §4.3 proves uniqueness from exact moments and §4.4 uses unrestricted search, avoiding floating-point phase extraction. |

Nothing below relies on the unaudited claims flagged FAIL above.

## 3. Lower bound

### 3.1 Two tools

Let $P_0=K_A^{\otimes L}$ be the all-$A$ product law on $\Sigma^L$,
$K_A,K_C,K_G$ the one-coordinate laws from clean $A,C,G$. Put
$R^C(y)=K_C(y)/K_A(y)$, $Z^C=R^C-1$, and $Z^G$ analogously. Under $P_0$
the coordinate variables $Z^C_i,Z^G_i$ are independent across $i$ and
centred: $\mathbf E_{P_0}Z^C_i=\sum_yK_A(y)(K_C(y)/K_A(y)-1)=0$.
Exact values (verifier, `Fraction`):
$R^C\in\{57\;(y{=}C),\,1/57\;(y{=}A),\,1\;(y{=}G,T)\}$,
$Z^C\in\{56,-56/57,0,0\}$,

$$
v:=\mathbf E_{K_A}[(Z^C)^2]=\frac{45472}{855},\qquad
w:=\mathbf E_{K_A}[(Z^C-Z^G)^2]=\frac{1568}{15}.
$$

For laws $p,q$ on a finite set, $KL(p\|q)\le\chi^2(p,q)
=\sum(p-q)^2/q$: indeed $\sum p\log(p/q)\le\sum p(p/q-1)
=\sum(p-q)^2/q$ by $\log x\le x-1$ and $\sum p=\sum q=1$.

**Binary testing lemma.** If $P,Q$ are one-read laws and a
(randomized) test from $n$ reads has both errors $\le\delta\le1/8$,
then $n\,KL(P\|Q)\ge\ln\frac1{4\delta}$.

*Proof.* Let $\rho=\sum\sqrt{pq}$ be the affinity; for $n$ reads
$\rho_n=\rho^n$. By Jensen,
$\rho=\mathbf E_P\sqrt{Q/P}\ge\exp(\tfrac12\mathbf E_P\log(Q/P))
=\exp(-KL(P\|Q)/2)$ (all channel entries $>0$, so no support issue).
The Bayes error is $p^*=\tfrac12\sum\min(p,q)$ on the $n$-fold laws,
and $p^*$ is at most the test's average error $\le\delta$. By
Cauchy–Schwarz, $\rho_n=\sum\sqrt{\min\cdot\max}
\le\sqrt{(\sum\min)(\sum\max)}=\sqrt{2p^*\cdot2(1-p^*)}\le2\sqrt{p^*}$,
so $p^*\ge\rho_n^2/4\ge\tfrac14\exp(-nKL(P\|Q))$. Hence
$\delta\ge\tfrac14\exp(-nKL)$, i.e. $nKL\ge\ln\frac1{4\delta}$.
Randomized tests are covered by enlarging the observation with the
test's independent randomness, which does not change affinity. ∎

### 3.2 The $t$ term: one-defect pair

Let $S^C=A^{L-1}C$ ($C$ at $0$), $S^G=A^{L-1}G$. Both are primitive
(the unique non-$A$ position cannot be moved by a nontrivial rotation
fixing the word; equivalently a repetition factor would divide the
count $1$ of the special letter), distinct rotation classes, hence in
the promised class (Lemma 1.1).

The density of $q_{S^C}$ against $P_0$ averages over the position $i$
of the unique $C$:
$q_{S^C}/P_0=\frac1L\sum_iR^C(y_i)=1+\frac1L\sum_iZ^C_i$, and similarly
for $G$. Hence, by independence and centring under $P_0$,

$$
\mathbf E_{P_0}\big[(q_{S^C}/P_0-q_{S^G}/P_0)^2\big]
=\frac1{L^2}\cdot L w=\frac{w}{L}.
$$

Also $q_{S^G}/P_0\ge\min_yR^G(y)=1/57$. Therefore

$$
KL(q_{S^C}\|q_{S^G})\le\chi^2\le57\cdot\frac{w}{L}=\frac{K_1}{L},
\qquad K_1=57w=\frac{29792}{5}.
$$

Any feasible estimator at sample size $n$ distinguishes $S^C,S^G$ with
both errors $\le\delta$ (output class $=[S^C]$ vs not), so by §3.1,
with $a:=\ln2/(3K_1)$,

$$
n\ \ge\ \frac{L\ln(1/4\delta)}{K_1}
=\frac{L(t-2)\ln2}{K_1}\ \ge\ aLt,
\qquad\text{since }t\ge3\Rightarrow t-2\ge t/3. \tag{A}
$$

### 3.3 The $\ln L$ term: Fano over two-defect spacings

For $L\ge5$ and $d\in\{1,\dots,M\}$, $M=\lfloor(L-1)/2\rfloor$, let
$S_d$ be $A$ everywhere except $C$ at $0$ and $d$. These are distinct
rotation classes (the cyclic gap $\min(d,L-d)=d$ is rotation
invariant) and primitive: a repetition factor $q>1$ would divide the
$C$-count $2$, so $q=2$ and the two $C$'s would be antipodal,
$d=L/2$, excluded. They lie in the promised class by Lemma 1.1.

Density: averaging over the position $i$ of the $C$ at $0$,
$q_d/P_0=\frac1L\sum_iR^C_iR^C_{i+d}
=1+\frac2L\sum_iZ^C_i+\frac1L\sum_iZ^C_iZ^C_{i+d}$.
For $d\ne e$ the linear terms cancel. Let
$\mathcal E_d=\{\{i,i+d\}:i\in\mathbf Z_L\}$ ($L$ distinct unordered
pairs, since $2d\not\equiv0$). For distinct unordered pairs
$\{i,j\}\ne\{k,l\}$, $\mathbf E_{P_0}[Z_iZ_jZ_kZ_l]=0$ (some centred
coordinate occurs to the first power), and each pair contributes
$v^2$. The sets $\mathcal E_d,\mathcal E_e$ are disjoint: an unordered
pair in $\mathcal E_d$ has cyclic distance $\min(d,L-d)=d$. Hence

$$
\mathbf E_{P_0}\big[(q_d/P_0-q_e/P_0)^2\big]=\frac{2Lv^2}{L^2}
=\frac{2v^2}{L}.
$$

Since $q_e/P_0\ge(1/57)^2$,

$$
KL(q_d\|q_e)\le57^2\cdot\frac{2v^2}{L}=\frac{K_2}{L},
\qquad K_2=57^2\cdot2v^2=\frac{4135405568}{225}\approx1.838\times10^7.
$$

(Exact fraction; verifier.) Let $D$ be uniform on the $M$ spacings
and $Y^n$ the reads. Mutual information
$I(D;Y^n)\le\frac1{M^2}\sum_{d,e}nKL(q_d\|q_e)\le nK_2/L$
(KL to a mixture is at most the average pairwise KL, by convexity;
internal estimator randomness independent of $(D,Y^n)$ does not
increase $I$). A feasible estimator decoded to a spacing ($d$ of the
output class if it lies in the family, else default $1$) has average
error $P_e\le\delta$. Fano (natural logs, $h$ binary entropy):
$\ln M\le I+h(P_e)+P_e\ln(M-1)\le I+h(1/8)+\delta\ln M$, using
$P_e\le\delta\le1/8$ and $h$ increasing on $[0,1/2]$. Thus

$$
\frac78\ln M-h(1/8)\ \le\ \frac{nK_2}{L}.
$$

For $L\ge4$, $M\ge(L-2)/2\ge L/4$, so $\ln M\ge\ln L-\ln4$, and

$$
n\ \ge\ L\big(b\ln L-e\big),\qquad
b=\frac7{8K_2},\quad e=\frac{\frac78\ln4+h(1/8)}{K_2},
\qquad(L\ge5). \tag{B}
$$

### 3.4 Combining (A) and (B): constant $10^{-8}$

Use $0.69<\ln2<0.70$. Then $a=\ln2/(3K_1)>3.8\times10^{-5}$ (since
$3K_1=17875.2$ and $0.69/17875.2>3.8\times10^{-5}$). Also
$b/4=7/(32K_2)>10^{-8}$ iff $K_2<21875000$, true for the exact
fraction above (verifier integer check).

- **$L\le64$.** $\ln L\le6\ln2<4.2\le1.4t$ (as $t\ge3$), so
  $t+\ln L\le2.4t$ and (A) gives $n\ge(a/2.4)L(t+\ln L)>10^{-8}L(t+\ln L)$.
- **$L>64$, $t\ge\ln L$.** $t+\ln L\le2t$; (A) gives
  $n\ge(a/2)L(t+\ln L)>10^{-8}L(t+\ln L)$.
- **$L>64$, $t<\ln L$.** $t+\ln L<2\ln L$. Moreover
  $2e/b=2\ln4+\frac{16}{7}h(1/8)\le\ln64=3\ln4$, because
  $h(1/8)\le\frac7{16}\ln4$ is equivalent (multiplying by $8$ and
  using $h(1/8)=\ln8-\frac78\ln7$) to $8^8\le14^7$, and
  $8^8=16777216<105413504=14^7$. Hence $\ln L\ge2e/b$, so by (B)
  $n\ge L(b\ln L-e)\ge\frac b2L\ln L>\frac b4L(t+\ln L)
  >10^{-8}L(t+\ln L)$.

This proves $N^*(L,L,\delta)\ge10^{-8}L(t+\ln L)$ for all feasible
$n$, uniformly in $L\ge2$, $0<\delta\le1/8$. The argument is written
with named standard lemmas (binary affinity, Fano) and exact channel
algebra, so each step is a formalizable statement. ∎

## 4. Upper bound

### 4.1 Exact order-$\le9$ one-hot counts from $O(L(t+\ln L))$ reads

For $1\le r\le9$, distinct offsets $t_1=0,t_2,\dots,t_r\in\mathbf Z_L$
(pairwise distinct), and pattern $c\in\Sigma^r$, define the integer
count $D_{t,c}(S)=\#\{x:S_{x+t_i}=c_i\ \forall i\}\in\{0,\dots,L\}$.
On one read $Y$ put
$T_{t,c}(Y)=\frac1L\sum_x\prod_{i=1}^rM(c_i,Y_{x+t_i})$.
Conditioned on the latent rotation, the $r$ coordinates in each
product are distinct clean positions with independent noise, and
$\mathbf E[M(c,Y)\mid\text{clean }u]=\mathbf 1[u=c]$, so the
conditional mean is $D_{t,c}(S)/L$ for every rotation. Also
$|T_{t,c}|\le\alpha^r\le\alpha^9=:B_1$, and
$\operatorname{Var}(T_{t,c}\mid\text{rotation})\le r^2\alpha^{2r}/L$:
indeed $\operatorname{Var}(T\mid\cdot)=\frac1{L^2}\sum_{x,x'}
\operatorname{Cov}(Z_x,Z_{x'})$ (writing $Z_x$ for the $x$-summand
product), the covariance is $0$ unless the
coordinate sets $\{x+t_i\},\{x'+t_i\}$ meet, i.e.
$x'-x=t_i-t_j$ for some $i,j$ (at most $r^2$ values of $x'-x$), and
$|\operatorname{Cov}|\le\alpha^{2r}$ by Cauchy–Schwarz. The mean is
rotation-independent, so unconditionally
$\operatorname{Var}(T_{t,c})\le V_9/L$ with $V_9=81\alpha^{18}$
($r^2\alpha^{2r}$ is increasing in $r$).

The number of queries is
$Q=\sum_{r\le9}4^rL^{r-1}\le9\cdot4^9L^8$ (distinct-offset tuples with
$t_1=0$ number at most $L^{r-1}$). Bernstein for the average of $n$
iid copies at deviation $\varepsilon=1/(2L)$ (centred variables
bounded by $2B_1$, variance $\le V_9/L$) gives per-query failure at
most $2\exp(-n/(C_BL))$ with
$C_B=8V_9+\frac83B_1$.
Union bounding, all $\widehat{D}_{t,c}:=L\cdot\overline{T}_{t,c}$
round to the exact integers $D_{t,c}(S)$ with probability
$\ge1-\delta$ provided $n\ge C_BL\big(\ln(2Q)+t\ln2\big)$.
Now $\ln(2Q)\le\ln18+9\ln4+8\ln L$ and, using the standard bounds
$\ln2<0.7$, $\ln3<1.1$ (so $\ln18+9\ln4<0.7+2.2+12.6=15.5$),
$\ln(2Q)+t\ln2<15.5+0.7t+8\ln L\le8(t+\ln L)$ for $t\ge3$
(since $15.5\le7.3t$). Finally
$8C_B=64\cdot81\alpha^{18}+\frac{64}{3}\alpha^9\le14000$ by exact
rational arithmetic ($\alpha=59/56$; verifier). Hence

$$
n\ \ge\ 14000\,L\,(t+\ln L)\quad\Longrightarrow\quad
\text{all order-}\le9\text{ one-hot counts exact, w.p. }\ge1-\delta.
\tag{C}
$$

### 4.2 From one-hot counts to Fourier products

Encode letters by $g(A)=1,g(C)=2,g(G)=3,g(T)=4$ and write
$f_x=g(S_x)$, $F(a)=\sum_xf_x\omega^{ax}$, $\omega=e^{2\pi i/L}$.

**Lemma 4.1.** Equality of all $D_{t,c}$ ($r\le9$, distinct offsets)
for words $S,S'$ implies equality of all scalar moments
$D_r^{\rm scal}(t_1,\dots,t_r)=\sum_x\prod_{\ell}f_{x+t_\ell}$
($r\le9$, arbitrary offsets).

*Proof.* Translate offsets so the first is $0$ (counts and scalar
moments are invariant under simultaneous translation of offsets, by
reindexing $x$). Group equal offsets; with distinct values
$u_1=0,u_2,\dots,u_s$ and multiplicities $m_j$,
$D_r^{\rm scal}=\sum_{a\in\Sigma^s}\big(\prod_jg(a_j)^{m_j}\big)
D_{(u,a)}$. ∎

**Lemma 4.2.** For $a_1,\dots,a_r\in\mathbf Z_L$ with
$\sum a_\ell=0$ and $r\le9$,
$\prod_\ell F(a_\ell)=\sum_{t_2,\dots,t_r}
D_r^{\rm scal}(0,t_2,\dots,t_r)\,\omega^{\sum_{\ell\ge2}a_\ell t_\ell}$.

*Proof.* Expand the product, substitute $j=x_1$, $t_\ell=x_\ell-x_1$;
the exponent's $j$-coefficient is $\sum a_\ell=0$. ∎

In particular $r=2$ gives $|F(a)|^2$ for all $a$ (tuple $(a,-a)$), so
$S,S'$ with equal counts have the same magnitudes and the same
support $A_{\rm supp}=\{a:F(a)\ne0\}$; $F(0)=\sum f>0$ is common.

### 4.3 Uniqueness: order-$\le9$ moments determine $S$ up to rotation

**Theorem 4.3.** If $S,S'$ have the same one-hot counts of order
$\le9$ at distinct offsets, then $S'$ is a rotation of $S$.

The proof is the archived degree-9 phase argument made exact; no
numerical phase extraction is needed because only existence of the
reconstruction is used (§4.4 searches by integer counts).

*Support.* $\sigma_u(F(a))=F(ua)$ for $u\in(\mathbf Z/L)^\times$,
$\sigma_u(\zeta)=\zeta^u$; $F(a)\in\mathbf Z[\zeta]$, so
$F(ua)=0$ iff $F(a)=0$. As $u$ ranges over $(\mathbf Z/L)^\times$,
$ua$ ranges over all elements of the same order as $a$ (the map
$(\mathbf Z/L)^\times\to(\mathbf Z/d)^\times$ is surjective by CRT
over prime powers, where $d=\operatorname{ord}(a)$). Hence the support
is a union of full order classes; write
$A_d=\{a\in\operatorname{supp}F:\operatorname{ord}(a)=d\}$ ($d\mid L$),
plus $0$.

*Unit sums.* **Lemma.** Every $\xi\in\mathbf Z_d$ ($d\ge2$) is a sum
of at most $3$ units of $\mathbf Z_d$. *Proof.* We find $2$ units
summing to $\xi$, except odd $\xi$ for even $d$, which is
$1+(\text{even case})$. For odd $d$: for each prime $p\mid d$ choose
$u_p\bmod p$ different from $0$ and from $\xi\bmod p$ (possible,
$p\ge3$); CRT over the distinct primes gives $U$ with
$U\equiv u_p(p)$, hence $U$ and $\xi-U$ prime to every $p\mid d$,
i.e. units mod $d$. For even $d$ and even $\xi$: choose $U$ odd and
$U\equiv u_p(p)$ for odd $p\mid d$ as above; then $U$ and $\xi-U$
(the latter odd, and nonzero mod odd $p$) are units. For even $d$
and odd $\xi$: $\xi-1$ is even, so $\xi=1+U+V$. ∎

*Local phases.* Fix $d>1$ with $A_d\ne\emptyset$ (in the sense just
defined, i.e. $d$ occurs in $\operatorname{supp}F$),
$e_d=L/d$, $H_d=\{je_d\}$. For $x\in H_d$ choose, once from the common
support, a representation $R_d(x)$ — an ordered tuple (multiset)
of elements of $A_d$ summing to $x$, repetitions allowed (e.g. $1+1$
in $\mathbf Z_4$): empty if $x=0$, $\{x\}$ if $x\in A_d$, else the
Lemma's $\le3$ units (transported to $H_d$). All choices
($R_d$, orderings, roots below, and the $s_d$ in Alignment) are fixed
once from common data before the proof is applied to $S$ or $S'$;
only the phases $z_a$ vs $z'_a$ differ.
Put $w_d(x)=\prod_{a\in R_d(x)}z_a$, $z_a=F(a)/|F(a)|$. The cocycle
$C_d(x,y)=w_d(x)w_d(y)/w_d(x+y)$ equals the phase of the zero-sum
product over $R_d(x),R_d(y),-R_d(x+y)$ (length $\le9$,
$F(-a)=\overline{F(a)}$), hence is determined by Lemma 4.2 — the
same values for $S$ and $S'$. The product is nonzero, as every
frequency occurring lies in the supported class $A_d$ (negatives of
$A_d$-elements are again in $A_d$). Fix, from these common values, any
$d$-th root $\tilde\zeta$ of $\prod_{j=0}^{d-1}C_d(je_d,e_d)
=w_d(e_d)^d$ and define $\tilde w_d$ by
$\tilde w_d(0)=1$, $\tilde w_d((j{+}1)e_d)
=\tilde w_d(je_d)\tilde\zeta/C_d(je_d,e_d)$. Then
$\tilde w_d(je_d)/w_d(je_d)=\eta_d^{\,j}$ with
$\eta_d=\tilde\zeta/w_d(e_d)$, $\eta_d^d=1$; write
$\eta_d=e^{2\pi it_d/d}$. For $a\in A_d$, $R_d(a)=\{a\}$, so
$\tilde w_d(a)=\tilde z_a$ equals $z_a$ times the character
$e^{2\pi it_da/L}$.

*Alignment.* For supported $d,e$ let $r=\gcd(d,e)$,
$x_0=L/r\in H_d\cap H_e$. The ratio $w_d(x_0)/w_e(x_0)$ is a zero-sum
product phase of length $\le6$ (common data, Lemma 4.2), and so is
$\tilde w_d(x_0)/\tilde w_e(x_0)$ (fixed reconstruction). Their ratio
is $e^{2\pi i(t_d-t_e)/r}$; denote the residue
$k_{de}\equiv t_d-t_e\pmod r$ — common to $S,S'$, since both ratios
are moment-determined phases (the primed computation gives the same
$k_{de}$). Choose integers
$s_d\bmod d$ with $s_d-s_e\equiv k_{de}\pmod{\gcd(d,e)}$:
inductively, $s_i$ must satisfy $s_i\equiv s_j+k_{ij}
\pmod{\gcd(d_i,d_j)}$ ($j<i$); pairwise compatibility modulo
$\gcd(d_i,d_j,d_k)$ follows from $s_j-s_k\equiv k_{jk}$ and
$k_{ij}+k_{jk}\equiv k_{ik}$ (all from the $t$'s), so the generalized
CRT (pairwise-compatible congruences are solvable modulo the lcm —
standard induction via the two-modulus Bezout step, using
$\gcd(\operatorname{lcm}(m_1,m_2),m_3)
=\operatorname{lcm}(\gcd(m_1,m_3),\gcd(m_2,m_3))$) gives $s_i$.
This choice depends only on common data. For either word put
$T_d=t_d-s_d\bmod d$; then $T_d\equiv T_e\pmod{\gcd(d,e)}$ for all
pairs, so generalized CRT gives $T\bmod\operatorname{lcm}$ of the
supported orders with $T\equiv T_d\ (d)$. Correcting
$\tilde z_a$ by $e^{-2\pi is_da/L}$ ($a\in A_d$) gives, for $S$
resp. $S'$, $z_a$ resp. $z'_a$ times $e^{2\pi iTa/L}$ resp.
$e^{2\pi iT'a/L}$ for a common global $T,T'$. Hence
$z'_a=z_ae^{2\pi i(T-T')a/L}$, i.e.
$F'(a)=F(a)e^{2\pi iRa/L}$ for $R:=T-T'$ on the support, and $0=0$
off it. Inverse DFT gives $f'_x=f_{x-R}$: $S'$ is the rotation of $S$
by $R$. (If no $d>1$ is supported, $F=F'(0)>0$ at $0$ and $0$
elsewhere, and $R=0$ works.) ∎

### 4.4 Assembly

Decoder (unrestricted computation): enumerate all $W\in\Sigma^L$,
compute $D_{t,c}(W)$, output any $W$ matching the rounded estimates
of §4.1. On the event (C) the truth $S$ matches, so a match exists;
by Theorem 4.3 every match is a rotation of $S$. Error $\le\delta$
at $n\ge14000L(t+\ln L)$; hence
$N^*\le\lceil14000L(t+\ln L)\rceil\le15000L(t+\ln L)$.
This proves the upper bound in §0. The
decoder assumes $h=L$ (the $B=L$ comparator may know $B$); it is not
length-blind and its runtime ($4^L$ enumeration) is unrestricted, as
$N^*$ permits. ∎

## 5. Failed approach recorded: naive ML shell bound

For completeness: pairwise ML error is at most
$\rho(P_S,P_{S'})^n$ with $\rho$ the per-read affinity. Writing each
law as a mixture over $L$ rotations and using
$\sqrt{(\sum_rp_r)(\sum_{r'}p'_{r'})}\le(\sum_r\sqrt{p_r})
(\sum_{r'}\sqrt{p'_{r'}})$ gives only
$\rho(P_S,P_{S'})\le L\rho_1^{d_{\rm cyc}}$, where
$\rho_1=2\sqrt{19/1200}+1/30\approx0.285$ is the one-coordinate
affinity and $d_{\rm cyc}$ the minimum Hamming distance over
rotations. For $d_{\rm cyc}=1$ this exceeds $1$ for $L\ge4$: the
rotation mixture destroys the componentwise bound, exactly the
$1/L$ dilution seen in §3. A bound $\rho\le\exp(-cd_{\rm cyc}/L)$
would give the rate by shell counting, but it is **not proved here**
— low-order collisions (pair-equal words at $L=6$, triple-equal at
$L=12$ in the unaudited pair-class note) show any such proof must use
higher-order structure, which is what §4.3 supplies through moments
rather than through a divergence estimate. No larger rate on an
explicit subfamily is claimed: §3 shows $L(t+\ln L)$ is necessary
already on one-/two-defect words, and §4 shows it suffices for all
primitive truths.

## 6. Finite verifier

`python3 docs/research/verify_506_s49_blnstar.py` (exact rational
arithmetic; float only where labelled). Recorded output 2026-12-11:

```
[ok] channel moments: v=45472/855, w=1568/15
[ok] K1=29792/5 and K2=4135405568/225 (exact)
[ok] two-defect chi-square identity E[(qd-qe)^2]=2v^2/L for L=5,6,7 (exact enumeration over Sigma^L)
[ok] one-defect chi-square identity = w/L for L=2..6 (exact enumeration)
[ok] K2 <= 21875000 and b/4 > 1e-8 (exact integer check)
[ok] h(1/8) <= 7 ln4/16 reduced to 8^8 < 14^7 (exact integers)
[ok] singleton own-length fibre for all ternary words L<=6
[ok] unit-sum lemma: every residue mod d is a sum of <=3 units, d<=200 (exhaustive sets)
[ok] order<=9 counts determine word up to rotation: ternary L<=7 (grouping by signature)
[ok] order<=9 counts determine word up to rotation: binary L<=11 (grouping by signature)
[ok] moment statistic: E[T]=D/L and Var<=r^2 alpha^(2r)/L, ternary L=3, r<=3 (exact enumeration)
[ok] Bernstein constant: 8*C_B = 13296.36 <= 14000 (exact Fraction: 59/56 powers)
[ok] numeric (float): KL(q_d||q_e)*L <= K2 for sampled pairs; ln2=0.6931, ln(18*4^9)=15.3670
OK: all blnstar checks passed
```

These are finite checks supporting the exact algebra and the
lemma statements at small parameters; the all-$L$ statements are the
proofs in §3–§4, not the computations.

## 7. Limitations

- The upper bound is computationally unrestricted ($4^L$ search);
  no fast decoder and no $O(nL)$ claim is made. The yardstick for a
  fast $h=L$ decoder is $n=\Theta(L(t+\ln L))$ samples.
- The upper-bound decoder knows $B=L$ (allowed for $N^*(L,L)$); it
  is not the length-blind estimator of the general problem, and
  nothing here addresses $B>L$ or milestone completion.
- Constants $10^{-8}$ and $15000$ are crude (dominated by
  $\chi^2$ conversion in §3 and by $\alpha^{18}$ in §4.1); no sharp
  constant is claimed.
- Standard inequalities (Bernstein, Fano, generalized CRT) are used
  by name; a Lean formalization would still need them in the
  repository's probability library. §3's constants and §4.3's
  reconstruction are stated so as to be formalizable step by step.

## 8. Ledger

- **Question.** What is $N^*(L,L)$ at exactly $5\%$ noise, uniformly
  in $L\ge2$, $0<\delta\le1/8$, over primitive circular
  singleton-fibre truths of length $L$ — in particular is the scale
  $CL(t+\log L)$, $t=\log_2(1/\delta)$, both necessary and sufficient
  for unrestricted estimators?
- **Result.** Yes:
  $10^{-8}L(t+\ln L)\le N^*(L,L)\le15000L(t+\ln L)$ (§0). Lower:
  one-defect binary test ($K_1=29792/5$) for $t$, two-defect Fano
  ($K_2=4135405568/225$) for $\ln L$. Upper: exact order-$\le9$
  one-hot counts at $n\ge14000L(t+\ln L)$ plus a proved uniqueness
  theorem (moments $\le9$ determine the word up to rotation) and
  unrestricted search.
- **Epistemic class.** Mathematical proof in this note (analysis),
  with a finite exact verifier as supplement. Rejected imports
  (deterministic length test, uniform-in-$h$ pair theorem) are
  identified in §2 and not used; the archived full-length sketch is
  re-derived, not cited as proved.
- **Assumptions.** Exactly $\varepsilon=1/20$ symmetric substitution;
  $h=B=L$; primitive circular truth; singleton fibre automatic at
  $h=L$ (Lemma 1.1); $n$ iid uniform-start oriented reads;
  comparator may know $B=L,\delta$ and is computationally
  unrestricted. Standard Bernstein/Fano/generalized-CRT named.
- **Evidence.** Proofs in §3–§4; verifier output in §6 (exact
  $\chi^2$ identities by enumeration at $L\le7$, unit-sum lemma
  exhaustive $d\le200$, uniqueness grouping exhaustive ternary
  $L\le7$/binary $L\le11$, exact rational constant checks).
- **Failed approaches.** Naive ML affinity shell bound
  ($\rho\le L\rho_1^{d_{\rm cyc}}$ vacuous at $d_{\rm cyc}=1$);
  pair-statistics-only decoding (collision at $L=6$); bispectrum-only
  phases ($A^3C^3$ at $L=6$); deterministic $h=L$ length test
  (not observable, audited). Recorded in §2 and §5.
- **Recommended next packet.** A fast (ideally $O(nL)$) decoder at
  $h=L$ with $n=O(L(t+\log L))$ using the order-$\le9$ statistics of
  §4.1 without $4^L$ search — i.e. a polynomial-time version of the
  §4.3 phase reconstruction with exact-arithmetic cost accounting —
  then a length-blind selector. Formalize §3 (constants $K_1,K_2$)
  in Lean first, as it is the yardstick any such decoder must match.
- **Branch and commit.** `research/506-s49-blnstar-20261211`;
  this note and `verify_506_s49_blnstar.py` (see branch history).
