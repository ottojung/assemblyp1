# Independent audit of the near-periodic (ALIGN)/(NOBIAS) note (#506, milestone 2, X10')

Status: **independent audit**, session 49, 2026-12-11, branch
`research/506-s49-naaudit-20261211`, based on `origin/optimal-noisy` at
`af7cfcb`. The auditor wrote neither the audited note nor its verifier. The
audited packet is `near-periodic-align-506.md` together with
`verify_506_near_periodic_align.py` at commit `5916a75` of
`origin/research/506-s49-npalign-20261211`; the audited branch was not
edited. This audit settles no milestone, makes no Lean claim, supplies no
estimator and proves no general lower bound.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2; exactly $\varepsilon=1/20$ symmetric substitution; primitive
circular singleton own-length $L$-spectrum fibre truths of unknown length
$h\ge L\ge2$; branching allowed; $n$ iid uniform-start oriented reads of
common length $L$; the estimator gets neither $h$ nor $B$; target
$N_A\le C\,N^*(B,L,\delta)$ uniformly in $B\ge L$ and $0<\delta\le1/8$;
worst-case word-RAM $O(nL)$ for $n\ge1$, including preprocessing and
output). This audit stays on the $B=L$ branch ($h=L$) at exactly
$\varepsilon=1/20$, which is the slice the audited note treats.

Sources read on `origin/optimal-noisy` before starting:
[near-periodic-open-pieces-506.md](near-periodic-open-pieces-506.md) with
[near-periodic-open-pieces-audit-506.md](near-periodic-open-pieces-audit-506.md)
(the open list, the flat-score Proposition 3.3 and the repairs);
[near-periodic-final-506.md](near-periodic-final-506.md) with
[near-periodic-final-audit-506.md](near-periodic-final-audit-506.md)
(Theorems F, B, C, the corrected existential $H_q$ of audit §5.2 and the
range $s\le16L-3$);
[near-periodic-repair-506.md](near-periodic-repair-506.md) with
[near-periodic-repair-audit-506.md](near-periodic-repair-audit-506.md);
[near-periodic-full-read-506.md](near-periodic-full-read-506.md) with
[near-periodic-full-read-audit-506.md](near-periodic-full-read-audit-506.md);
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (Definition P,
Definition V, $X10'$).

Companion bounded verifier:
[verify_506_near_periodic_align_audit.py](verify_506_near_periodic_align_audit.py)
(standard library only; exact integer and `Fraction` arithmetic except the
lines labelled numeric / Monte Carlo). It was written from the definitions
and imports neither the audited verifier nor any other shipped verifier.
Recorded output is in §7.2.

Labels: **proved** (written argument), **verified finite** (exact bounded
computation, evidence only), **numeric** (floating point / Monte Carlo,
corroboration only), **imported** (proved in an accepted note), **open**,
**conjecture**.

## 0. Summary of verdicts

| # | Claim of the audited note | Verdict |
|---|---|---|
| 1a | $u_0=\min(u,15L-2)$ puts every base run in range; one $m$ convention | **PASS** |
| 1b | Lemma 3.2 for $a\ne V^*_c$ under oracle-shift conditioning | **PASS** |
| 1c | "For the empirical $V_c$ the identity is valid after conditioning on $V_c=V^*_c$" | **FAIL** (exact counterexample; §2.2) |
| 1d | Bernstein exponent $49/450$ and $\ge1.73\,hs$ | **PASS** |
| 2a | $S=(AC)^{500}(CA)^{500}$ is a primitive truth in $\mathcal C_{506}(2000)$ | **PASS** |
| 2b | $T=AC$ is allowed by (ALIGN): minimal period exactly $h=2\le H_{\max}$ | **PASS** |
| 2c | $g_K$ is flat ($M(0)=M(1)=1000$) | **PASS** |
| 2d | Per-read sign probabilities $\ge1/12$ | **PASS** |
| 2e | All-congruent probability $<2^{-3}$ at $u=3$, every tie-breaking rule | **PASS** |
| 2f | The instance reaches the near-periodic branch | **PASS for the note's scope** (it claims only the interface refutation): the instance is not in $H_q$ and the branch declines at every $h\in H_{\rm div}$, so no wrong output is produced (§3.4) |
| 3a | (NOBIAS*) is a precise statement | **PASS with stated repairs**: $E_\kappa$ does not pin the selected class on ties; the sentence "on $E_\kappa$ the binning residue is $\kappa$ however ties are broken" is false (§4.1) |
| 3b | Exact pair law and covariances | **PASS** |
| 3c | Fourier $p_0(W)\ge1/55$ | **PASS** |
| 3d | Telescoping gives the conditional bias $\le-5017N/11880$ | **FAIL as printed**: the printed chain is the expansion for $\{\Delta>0\}$, not $\{\Delta\ge0\}$. A correct expansion still proves the $7N/30$ budget is exceeded (rigorously $11611/45672$), but not the printed constant $5017/11880$ (§4.4) |
| 4a | Proposition 5.1: conditional reduction with divisor union, $V$ event, $C_0=331\times10^8$ | **PASS with repairs** (read ceiling $+2$; the $V$ event is not established by the stated hypotheses) |
| 4b | The four remaining steps R1-R4 are exactly what is missing | **PASS with stated repairs**: essentially yes, but the $V$-event bias belongs to R2/R3 and is not discharged (§5.3) |
| 5 | No wrong verified output claimed, no impossibility claimed, (P-sound) and $X10'$ left open | **PASS** |
| 6 | Verifier blocks [A]-[F] test the claims they name; Monte Carlo only corroboration | **PASS with stated repairs**: [C] does not test the telescoping step and [D] does not test the conditional claim; the Monte Carlo block is correctly labelled and unused in proofs (§7.1) |

## 1. What is audited

The audited note works at $h=B=L$, $\varepsilon=1/20$,
$K(a,a)=19/20$, $K(a,b)=1/60$ ($a\ne b$), with
$t=\log_2(1/\delta)$, $u=\lceil\max(3,t)\rceil$, $s=u+\ln L$,
$H_{\max}=\sqrt{L/\ln L}$, $M_h=L/h$. A consensus read is
$Y_x=S_{x-R}$ for a uniform latent $R$, then coordinatewise noise. Aligning
to a reference $T\in\Sigma^h$ by shift $s$, the class is $u=r+s\in\mathbb Z_h$
and
$g_K(u)=\sum_yK(S_y,T_{y+u})=\frac{L}{60}+\frac{14}{15}M(u)$,
$M(u)=\#\{y:S_y=T_{y+u}\}$ (Lemma 3.1 of the open-pieces note, imported,
audited PASS).

The audited note states three groups of results: the open-pieces audit
repairs (§2), a refutation of (ALIGN*) by an explicit instance (§3), and a
refutation of (NOBIAS*) on the same instance (§4), followed by a
conditional reduction (§5). I re-derived each group below. I did not
re-prove the imported base branch (Theorem C of the final note) or the
sharp lower bound $N^*(L,L,\delta)\ge10^{-8}L(t+\ln L)$; I checked their
uses and constants.

## 2. The repairs

### 2.1 $u_0$ and the $m$ convention: correct

The base branch is valid only for $s=u+\ln L\le16L-3$. The text's original
$u_0=\min(u,16L-3)$ violates this by $\ln L$, since
$(16L-3)+\ln L>16L-3$. The repair $u_0=\min(u,15L-2)$ is correct:
$\ln L\le L-1$ gives $u_0+\ln L\le16L-3$, and $u_0\ge15L-2\ge317$ for
$L\ge2000$.

The single $m$ convention is also correct: $m=1$ for $u\le u_0$ (the base
run already has error $2^{-u_0}=2^{-u}$) and $m=3\lceil u/u_0\rceil$ for
$u>u_0$. For $u>u_0$ one has $m\le3(u+u_0)/u_0$, and
$(u+u_0)(16L-3)\le3uu_0$ because $3u/(u+u_0)$ is increasing in $u$ with
value $3/2$ at $u=u_0$ and $(3/2)u_0\ge16L-3$; hence
$mN_{\rm base}(u_0)\le3150\,Lu\le3150\,L(u+\ln L)$. The Chernoff step
$mD(1/2\|2^{-u_0})\ge(u+1)\ln2$ uses
$D\ge\frac12(u_0-2)\ln2$ and $m(u_0-2)\ge2(u+1)$, which the verifier checks
exactly. **PASS.**

### 2.2 Lemma 3.2: the true-majority identity passes, the "conditioning" repair does not

The identity
$\mathbf E[C[c][a]]=M_hK(V^*_c,a)+\frac{14}{15}n_{c,a}$ for $a\ne V^*_c$
is correct by linearity: per position
$K(S_y,a)=K(V^*,a)+\frac{14}{15}\mathbf 1[S_y=a]$ when $a\ne V^*$. It fails
at $a=V^*$ because $K(V^*,V^*)=19/20$ while $19/20+14/15>1$. The audited
verifier checks both facts exhaustively at $L=4$, $h=2$.

The note then says: "For the algorithm's empirical $V_c$ the identity is
valid only after further conditioning on the event $V_c=V^*_c$." This is
**false**. Conditioning on $V_c=V^*$ changes the law of the aligned
letters, so the conditional mean is not the fixed-majority mean. Exact
counterexample (my [D], re-derived from the read law):

$$L=2,\quad h=1,\quad N=1,\quad S=AC,\quad a=C,\quad V^*=A,$$
$$\Pr[V_c=A]=\frac{1141}{1200},\qquad
\mathbf E[X_{0,C}\mid V_c=A]=\frac{10453}{11410}
\ne\frac{14}{15}.$$

The unconditional mean is the audited failure $\mathbf EX=11389/13500$;
conditioning moves it to $10453/11410$, not to $14/15$. The correct
statement is: the identity holds with $V^*$ in place of the empirical
$V_c$, and separately one must bound the selection bias caused by
conditioning on $V_c=V^*$ (which is what (H-NOBIAS) is for). **FAIL for
1c; PASS for the $a\ne V^*$, oracle-shift part.**

### 2.3 The exponent: correct

With $\tau=\frac{14}{15}N/2$ and $V\le NM_h$,
$$\frac{\tau^2}{2(V+\tau/3)}
\ge\frac{(14/15)^2N}{8(M_h+1/3)}
=\frac{49}{450}\frac{N}{M_h}\frac{M_h}{M_h+1/3}
=\frac{392}{225}hs\,\frac{M_h}{M_h+1/3}.$$
Since $M_h\ge\sqrt{L\ln L}>118$ (using $\ln L>7$),
$\frac{392}{225}\cdot\frac{118}{118+1/3}>1.73$. The open-pieces note's
printed $0.11\,N/M_h=1.76\,hs$ is indeed not proved because
$0.11>49/450$. **PASS.**

## 3. The (ALIGN) refutation

### 3.1 Membership and the reference

$S=(AC)^{500}(CA)^{500}$ has length $2000$. I checked primitivity by brute
force over all $1999$ shifts (no circular period). Since the truth slice is
$h=L$, the own-length $L$-spectrum fibre is automatic: the multiset of
$L$-windows of a word is its rotation multiset, so equal multisets mean
equal rotation classes (checked exhaustively on all $4^7$ length-$7$
words). Hence $S\in\mathcal C_{506}(2000)$.

$T=AC$ has minimal cyclic period exactly $h=2$, and
$h=2\le H_{\max}=\sqrt{2000/\ln2000}$ (as $4\ln2000<32\le2000$). So $T$ is
an allowed reference under the exact (ALIGN) statement, unlike the earlier
flat-score family with $T=A^h$ (period $1$). This is the substantive advance
of §3 over Proposition 3.3 of the open-pieces note. **PASS.**

### 3.2 Flatness and per-read sign symmetry

Even positions of $S$ hold $500$ $A$'s and $500$ $C$'s, and so do odd
positions; hence $M(0)=M(1)=1000$ and
$g_K(0)=g_K(1)=2000/60+(14/15)1000=2900/3$. **PASS.**

In $r$-aligned coordinates the clean word is $S$ itself. With
$D_y=\mathbf1[\tilde Y_y=T_y]-\mathbf1[\tilde Y_y=T_{y+1}]$, the $1000$
matched positions have $D\sim X$ with
$\Pr[X=1]=19/20$, $\Pr[X=0]=1/30$, $\Pr[X=-1]=1/60$, mean $14/15$ and
variance $43/450$; the $1000$ mirrored positions have $D\sim-X$. Pairing
gives $\Delta=\sum_{k=1}^{1000}Z_k$ with $Z_k$ iid symmetric,
$\mathbf EZ^2=43/225$, $\Pr[Z=1]=29/900$, $\Pr[Z=2]=19/1200$.

Paley-Zygmund for $\Delta^2$ at $\theta=1/4$, with $|Z|\le2$ so
$\mathbf EZ^4\le4\mathbf EZ^2$, gives
$\Pr[|\Delta|>\sigma/2]\ge\frac{9}{16}\frac{(\mathbf E\Delta^2)^2}{\mathbf E\Delta^4}$.
With the coarser bound the value is exactly $5375/28838>1/6$ (the audited
verifier's number); with the exact $\mathbf EZ^4=257/450$ it is
$231125/1237859>1/6$. By symmetry
$\Pr[\Delta>0]=\Pr[\Delta<0]\ge\frac12\Pr[|\Delta|>\sigma/2]>1/12$.
**PASS.**

### 3.3 Aggregation and tie-breaking

If $\Delta_i>0$ then class $0$ is the unique maximiser of read $i$; if
$\Delta_i<0$ then class $1$ is. Any selection rule, deterministic,
randomised or joint across reads, must then select $0$ or $1$ respectively.
Hence
$$\Pr[\text{all selected classes congruent mod }2]
\le2(1-p)^N,\qquad p\ge1/12.$$
At $u=3$, $N=16Ls>96000$ (as $\ln2000>7$), and
$(12/11)^{96000}\ge1+96000/11>16$ gives $2(11/12)^{96000}<1/8=2^{-3}$.
**PASS**, including the weakest existential reading and every tie-breaking
rule.

### 3.4 Does the instance reach the near-periodic branch?

It does not reach the branch's home class. At every divisor
$h\in H_{\rm div}=\{1,2,4,5,8,10,16\}$ (the divisors $h\le H_{\max}$, using
$16<H_{\max}<20$), the folded top frequency is $<3/4$ (exactly $1/2$ for
$h\le10$ and $63/125$ at $h=16$) and the folded defect total is at least
$992>1$. So $S\notin H_q$, and `out_q` declines at the top-frequency gate at
every candidate $h$ whatever the selection returns. The exact $D_h$ values
are $1998,4,8,1990,16,20,32$, so $h=2$ is the unique exact $D$-argmin and
the branch's front end is in fact directed at $h=2$, where the fold is tied
$500/500$.

Thus the instance refutes (ALIGN*), the universal interface over
$(S,T)$, but it produces no wrong verified output of `out_q`. The audited
note says exactly this in its scope remark; the refutation is a statement
about the proof interface, not about the branch. **PASS for the
refutation of the interface; no branch-level conclusion.**

## 4. The (NOBIAS*) refutation

### 4.1 The exact statement and a tie caveat

The note defines $E_\kappa$ as "class $\kappa$ is an empirical score
maximiser for every one of the $N$ reads" and states, for every $c$ and
$a\ne V^*_c(\kappa)$,
$$\bigl|\mathbf E[X_{c,a}\mid E_\kappa]-\tfrac{14}{15}N\,n_{c,a}(\kappa)\bigr|
\le\tfrac{14}{15}\tfrac N4=\tfrac{7N}{30}.$$
This is a precise conditional-mean statement (Definition-P tuple, $X$
centred at $V^*$). One caveat: $E_\kappa$ does **not** pin the selected class
on ties. With $\Delta=0$ both classes are maximisers, and a rule may select
the other one; the sentence "on $E_\kappa$ the binning residue is $\kappa$
however ties are broken" is therefore false. The event that pins the
selected class is $A\cap\{\kappa\}$, which is what Proposition 5.1 actually
uses. The (NOBIAS*) statement itself is still well defined if $X_{c,a}$ is
read with the bins of class $\kappa$.

### 4.2 Pair law and covariances: correct

Pairing one $A$-clean with one $C$-clean even position, with
$B_k\in\{0,1,2\}$ the number of observed $C$'s and $Z_k$ the $D$-sum, the
exact joint law is
$$(-2,2):\tfrac{19}{1200},\quad(-1,1):\tfrac{29}{900},\quad
(0,0):\tfrac{1}{900},\quad(0,1):\tfrac{65}{72},\quad
(1,0):\tfrac{29}{900},\quad(2,0):\tfrac{19}{1200},$$
with $\mathbf EB_k=29/30$ and $B_k=0$ on $\{Z_k\ge1\}$. The covariances
$\mathrm{Cov}(B_k,\mathbf1[Z_k\ge z])$ are
$$z=1:-\tfrac{5017}{108000},\quad z=2:-\tfrac{551}{36000},\quad
z=0:-\tfrac{1883}{108000},\quad z=-1:-\tfrac{589}{36000},\quad z=-2:0.$$
I recomputed all of these from the read law. **PASS.**

### 4.3 The Fourier bound: correct

$W_k$ is a sum of $999$ iid symmetric $Z$'s, so
$\varphi_W=\varphi_Z^{999}=|\varphi_X|^{1998}\ge0$, and
$\varphi_Z(t)\ge1-\frac{t^2}{2}\mathbf EZ^2=1-\frac{43}{450}t^2$. On
$|t|\le1/14$ this gives $\varphi_W(t)\ge1-98t^2$ (as
$999\cdot43/450<196$), and Fourier inversion restricted to a
nonnegative $\varphi_W$ gives
$$p_0(W)\ge\frac1{2\pi}\int_{-1/14}^{1/14}(1-98t^2)\,dt
=\frac1{2\pi}\frac5{42}\ge\frac{25}{1323}\ge\frac1{55}$$
using $\pi\le63/20$. **PASS.**

### 4.4 The covariance expansion: FAIL as printed

With $W_k$ independent of $(B_k,Z_k)$, the exact identity is
$$\mathrm{Cov}(B_k,\mathbf1[\Delta\ge0])
=\sum_z\mathrm{Cov}(B_k,\mathbf1[Z_k\ge z])\Pr[W_k=-z].$$
The increments $\Pr[W_k=-z]$ are $p_0(W)$ at $z=0$, $p_1(W)$ at $z=\pm1$ and
$p_2(W)$ at $z=\pm2$. Dropping the negative $z=\pm2$ terms,
$$\mathrm{Cov}\le-\tfrac{1883}{108000}p_0-\tfrac{5017+1767}{108000}p_1.$$

The note's printed chain uses $\mathrm{Cov}_1$ together with $p_0$:
$$500\cdot\tfrac{5017}{108000}\cdot\tfrac1{55}=\tfrac{5017}{11880}.$$
That is not the expansion above: at the $z=0$ increment the covariance is
$\mathrm{Cov}_0=-1883/108000$, not $\mathrm{Cov}_1=-5017/108000$. In fact
the printed formula is exactly what one obtains for the *different* event
$\{\Delta>0\}$, for which
$\mathbf E[\mathbf1[\Delta>0]\mid Z]=\Pr[W\ge1-Z]$ has increments $p_0$ at
$z=1$ and $p_1$ at $z=2$. Since $E_0=\{\Delta\ge0\}\ne\{\Delta>0\}$, the
chain proves a statement about the wrong event.

What is still true. The same Fourier integral bounds $p_1(W)$: by the
recursion $b_n\ge p_0\,b_{n-1}+\frac1{55}p_1(Z)$ (valid because
$p_0(W_n)\ge1/55$ for all $n\le999$) and $p_0(Z)<10/11$, one gets
$p_1(W)\ge29/9515$. Hence
$$\text{per-read bias magnitude}\ \ge\ \tfrac{500}{108000}
\Bigl(\tfrac{1883}{55}+\tfrac{6784\cdot29}{9515}\Bigr)
=\tfrac{11611}{45672}>\tfrac{7}{30}.$$
A floating-point evaluation of the exact expansion gives a per-read bias of
about $-1.377$ (numeric, corroboration only). So the budget $7N/30$ is
exceeded, but the exact constant $5017/11880$ is not proved, and the printed
derivation is invalid.

### 4.5 What is not refuted

The near-periodic regime with an exact reference is Theorem B's regime, and
nothing here contradicts it. The refutation addresses the universal
conditional-mean interface, and the probabilistic-over-shift-vectors form is
a different statement, as the note says.

## 5. Proposition 5.1 and the remaining steps

### 5.1 Divisor union, read budget, constants

The divisor union is correct in outline: there are $D'\le2\sqrt L$
divisors, the union has at most $D'\,h\,3\le6h\sqrt L$ terms, and
$1.73hs\ge(u+3)\ln2+\ln6+\ln h+\frac12\ln L$ gives the union bound
$2^{-u-3}$ (the analytic margin is re-derived in my [E]: with
$\ln h\le\frac12\ln L$, $\ln2<0.694$, $\ln6<1.792$, $\ln L>7$,
$1.73(u+\ln L)-(u+3)0.694-1.792-\ln L=1.036u+0.73\ln L-3.874>0$).

The read budget needs a small ceiling repair. Selection is
$D'\lceil7000s\rceil$, seeds $\lceil s\rceil$, consensus $\lceil16Ls\rceil$,
so the total is at most $331Ls+D'+2\le331Ls+2\sqrt L+2$, not $331Ls$.
Since $C_0N^*\ge331Ls$ only, the ceilings are not covered by the displayed
inequality. The branch's guard declines below $\lceil350Ls\rceil$; for
$n\ge350Ls$ one has $331Ls+2\sqrt L+2\le350Ls$ ($L\ge2000$, $s\ge3$; at
$L=2000$, $2\sqrt L+2<94$ while $19Ls>114000$), so the proof works with
the case split "declines, or the blocks fit". This is minor but real.

### 5.2 The $V$ event

The note argues: "each bin difference is within $(14/15)N/2$ of its mean
$(14/15)N\delta_c$, $\delta_c\ge1$ by (H-MARGIN), so the empirical
majority is $V^*$." The mean claim is not justified: (H-NOBIAS) is stated
only for $a\ne V^*$, so the bias of $C[c][V^*]$ is uncontrolled, and
$\mathbf E[C[V^*]-C[a]]=(14/15)N(n_{V^*}-n_a)+\text{bias}_{V^*}-\text{bias}_a$.
Using the identity $\sum_aX_{c,a}=0$ one can recover a rigorous but
non-strict inequality
$C[V^*]-C[a]\ge(14/15)N(n_{V^*}-n_a-1)\ge0$, which does not strictly
separate the majority at margin $1$. A strict separation needs the
concentration of the bin differences under selection directly, i.e. part of
R2/R3. So the $V$ event is not discharged by the stated hypotheses.

### 5.3 Are R1-R4 exactly what is missing?

R1 (realised-parameter alignment/decline) is (H-ALIGN); R2 (concentration
and bias under selection) is (H-NOBIAS)+(H-CONC); R3 (folded ties) is
(H-MARGIN); R4 ($|S|>L$) is the extension beyond Proposition 5.1. That maps
the note's four steps onto the four hypotheses. Two qualifications: the
$V$-event bias of §5.2 belongs to R2/R3 and is not discharged by
Proposition 5.1 as proved; and the read-ceiling $+2$ is a bookkeeping
repair. With those, the list is a fair statement of what remains, and
(P-sound) for the near-periodic branch is honestly open.

## 6. The honesty claims

The note claims no wrong verified output of `out_q`, and exhibits none. It
claims no impossibility: it says explicitly that an impossibility claim
would need an explicit wrong-output argument, which is not given. It states
that (P-sound) for the near-periodic branch and $X10'$ remain open, and
that the counterexamples refute two interfaces, not the branch. These
claims are accurate, and the refutations of (ALIGN*) and (NOBIAS*) do not
promote themselves into lower bounds or branch refutations. **PASS.**

## 7. Verifier audits

### 7.1 The shipped verifier

`verify_506_near_periodic_align.py` is standard-library and exact apart from
the labelled numeric grid and the Monte Carlo block. Its blocks:

* **[A]** checks $u_0+\ln L\le16L-3$ via $(15L-2)+(L-1)=16L-3$, the exact
  read criterion and $m(u_0-2)\ge2(u+1)$ on a grid, and
  $c_q=3150/10^{-8}$. It tests what it names.
* **[B]** checks the adjacency-defect set, one non-period shift, the balanced
  folds, the flat $g_K$, the pair law, Paley-Zygmund and the 96000-read
  bound. It is finite evidence for the instance; the primitivity argument is
  only partially mechanised (my [B] brute-forces all shifts).
* **[C]** checks the pair law, covariances, the $p_0$ integral and
  $25/1323\ge1/55$, and finally
  $500\cdot(5017/108000)\cdot(1/55)=5017/11880$. That last assertion is an
  arithmetic identity, **not** the telescoping identity of §4.4: the block
  cannot detect that the chain uses the wrong event. Its `[ok] summed
  conditional-bias bound ... (NOBIAS*) fails` overstates what is checked.
* **[D]** checks the true-majority identity (exhaustive small case), the
  failure at $a=V^*$ and the empirical-$V$ failure. It does **not** check
  the note's claimed conditional repair, which is false (§2.2).
* **[E]** checks $49/450<0.11$, the exact value at $M=123$, a numeric margin
  grid (labelled), $C_0$ and one selection-read spot. The grid is evidence
  only, and the note says so.
* **[F]** is Monte Carlo, explicitly labelled and never used in a proof.

So the verifier supports the finite fragments of the claims, with the two
gaps above; the analytical statements rest on the note's prose, as it says.

### 7.2 Recorded output of my verifier

`python3 docs/research/verify_506_near_periodic_align_audit.py`
(standard library only; exact `Fraction` arithmetic except the two lines
labelled numeric / MC):

```
[ok] [A] u0=min(u,15L-2) in base range (lnL<=L-1); single m convention; read criterion and Chernoff integer bound exact on the grid
[ok] [A] c_q = 3150/10^-8 = 315000000000 exact
[ok] [B] S=(AC)^500(CA)^500 is primitive (brute force over all 1999 shifts)
[ok] [B] h=L spectrum principle: on all 4^7 length-7 words, equal L-window multisets <=> the same rotation class (S in C_506 at h=L)
[ok] [B] T=AC has minimal period h=2 and g_K is flat: M(0)=M(1)=1000, g=2900/3
[ok] [B] h=2 <= Hmax=sqrt(L/lnL) at L=2000 (ln2000<8 via (27/10)^8>2000)
[ok] [B] pair law exact: Var(X)=43/450, Z symmetric, Var(Z)=43/225, P(Z=1)=29/900, P(Z=2)=19/1200
[ok] [B] Paley-Zygmund exact: P(|Delta|>sigma/2) >= 231125/1237859 > 1/6; hence P(Delta>0), P(Delta<0) > 1/12
[ok] [B] N=16Ls>96000 at u=3 and 2(11/12)^96000 < 1/8 = 2^-3 (Bernoulli, exact)
[ok] [B] branch-side: h=2 is the unique exact D-argmin (D_2=4); at every h in H_div the top frequency is < 3/4 and the folded total is > 1, so out_q declines and S is not in H_q (no wrong verified output)
[ok] [C] pair covariances exact: Cov_1=-5017/108000, Cov_2=-551/36000, Cov_0=-1883/108000, Cov_-1=-589/36000 (all <= 0); B=0 on {Z>=1}
[ok] [C] Fourier p_0(W): sigma_W^2=42957/225<196, integral=5/42, p_0 >= 25/1323 >= 1/55 (pi<=63/20)
[ok] [C] rigorous p_1(W) >= 29/9515 (same nonnegative-CF integral, recursion b_n >= p0 b_{n-1} + p1/55)
[ok] [C] corrected per-read bias bound >= 11611/45672 > 7/30 (exact)
[ok] [C] printed chain: 500*(5017/108000)*(1/55) = 5017/11880, but it needs Cov_0=-1883/108000 at the z=0 increment; the printed step is invalid
   [numeric] P(W=0)=0.028919; Cov(B,1[Delta>=0])=-0.002754; per-read bias=-1.3770 (corroboration only)
[ok] [D] true-majority identity E C[c][a] = M K(V*,a)+(14/15) n_{c,a} exact for a != V* (L=4,h=2, exhaustive)
[ok] [D] identity false at a=V*: 19/20 + 14/15 > 1
[ok] [D] empirical-V failure exact: E X = 11389/13500 != 14/15 (L=2,h=1,N=1,S=AC,a=C)
[ok] [D] the claimed repair FAILS: E[X | V_c=V*] = 10453/11410 != 14/15 (exact; conditioning on V_c does not restore the identity)
[ok] [E] Bernstein coefficient exact 49/450 < 0.11; (392/225)*M/(M+1/3) > 1.73 already at M=118
[ok] [E] margin 1.73hs >= (u+3)ln2+ln6+ln h+(1/2)ln L analytic for u>=3, L>=2000 (using lnL>7 and ln h <= (1/2)lnL)
[ok] [E] C0 = 331/10^8 = 33100000000; 14000 sqrt(L) <= 314 L at L=2000; 331Ls+D'+2 <= 331Ls+2sqrt(L)+2 <= 350Ls (guard range)
   [MC numeric] L=200: P(Delta>0)=0.458 P(Delta<0)=0.448; E[B]=48.33 E[B|Delta>=0]=47.56 bias=-0.77 (threshold 7/30=0.233; corroboration only)
[ok] [F] Monte Carlo corroboration only: both Delta signs occur and the conditional bias is negative and exceeds 7/30 in the finite sample
OK: all near-periodic align audit checks passed
```

## 8. Limitations

- I did not re-prove the imported base branch, the sharp $B=L$ lower bound,
  or the composition interface; I checked their uses and constants.
- The exact per-read (NOBIAS) bias is quoted only numerically; the rigorous
  repaired bound is $11611/45672$. Computing $p_z(W)$ exactly would need a
  large exact convolution, which I did not run.
- The $V$-event discussion shows that the stated hypotheses do not suffice;
  it does not show that the event is false or that a sharper argument cannot
  close it.
- No statement is made about $B>L$, a length selector, Lean, or milestone
  completion.

## 9. Ledger

- **Question.** Is the near-periodic align note correct in (1) the applied
  audit repairs ($u_0$, $m$, Lemma 3.2 under conditioning, exponent
  $49/450$); (2) the (ALIGN) refutation by
  $S=(AC)^{500}(CA)^{500}$, $T=AC$, including membership, flatness, the
  sign bound and the aggregation over tie-breaking rules; (3) the
  (NOBIAS*) refutation with the exact statement, the pair covariances and
  the Fourier bound; (4) Proposition 5.1 with the divisor union, the $V$
  event and $C_0=331\times10^8$; (5) whether it honestly leaves (P-sound)
  and $X10'$ open and claims no wrong output or impossibility; (6) whether
  the verifier tests what it names?
- **Result.** (1) $u_0$ and $m$ PASS, the $a\ne V^*$ oracle-shift identity
  PASS, the exponent PASS; the "conditioning on $V_c=V^*$" repair FAILS
  ($\mathbf E[X\mid V_c=V^*]=10453/11410\ne14/15$). (2) PASS:
  $S\in\mathcal C_{506}$ (primitive, brute force), $T=AC$ is admissible,
  $g_K=2900/3$ flat, signs $\ge1/12$, all-congruent $<2^{-3}$ at $u=3$.
  The instance is not in $H_q$ and the branch declines at every candidate
  $h$, so it refutes the interface, not the branch. (3) The statement, the
  pair law/covariances and $p_0\ge1/55$ PASS; the printed telescoping chain
  FAILS (it is the $\{\Delta>0\}$ expansion), though a correct expansion
  proves $>7/30$ (rigorously $11611/45672$; numerically $\approx1.377$ per
  read). (4) Proposition 5.1 PASS with repairs: the read ceiling is
  $331Ls+2\sqrt L+2$ (fits once the guard range is active), and the $V$
  event is not established by the stated hypotheses. R1-R4 are essentially
  the missing steps, with the $V$-event bias in R2/R3. (5) PASS. (6) PASS
  with the stated verifier gaps.
- **Epistemic class.** Independent audit of an analytical research note:
  re-derived proofs, exact finite arithmetic, interface/quantifier
  reconciliation. No Lean, no estimator, no lower bound, no milestone.
- **Assumptions.** The #506 benchmark and scope lock; exactly
  $\varepsilon=1/20$; primitive circular truth; $h=B=L$ for the audited
  claims; Definition P with Definition V; the audited sources at their
  corrected statements, including the sharp $B=L$ lower bound.
- **Evidence.** The audited note and verifier at `5916a75`; the context
  notes and audits listed in the header; the re-derivations in §§2-5; the
  independent verifier output in §7.
- **Failed approaches.** In the audited note: using $V_c=V^*$ as a
  conditioning repair; applying the $\{\Delta>0\}$ telescoping to
  $E_0=\{\Delta\ge0\}$; treating the $V$ event as discharged by
  (H-NOBIAS)+(H-CONC)+(H-MARGIN); the $331Ls$ read count without the
  ceiling $+2$. In this audit: my first truncated Laurent-polynomial
  evaluation of $\Pr[W=z]$ was invalid (truncation loses cancelling
  intermediate degrees); I replaced it by the Fourier lower bounds and a
  full-range floating-point DP labelled numeric.
- **Recommended next packet.** Either (i) finish the exact $p_z(W)$
  computation (or a sharper Fourier bound) to certify or correct the
  constant $5017/11880$ and then audit R1-R4; or (ii) prove
  realised-parameter decline for `out_q` off the alignment event (R1/R3);
  or (iii) exhibit a wrong verified output of `out_q` itself; or (iv) prove
  concentration under selection by a leave-one-out argument in the home
  regime. `(GUARD)` (R4) stays with the coupled-guard line.
- **Branch and commit.** `research/506-s49-naaudit-20261211`, based on
  `origin/optimal-noisy` at `af7cfcb`; this note and
  `verify_506_near_periodic_align_audit.py` are committed on it (see
  `git log` on the branch). Not merged.
