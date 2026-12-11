# Blocks branch on longer truths: an explicit $h=L+1$ family refutes full (P-sound) (#506)

Status: **research note; independently audited in
`full-read-blocks-abstain-audit-506.md` (`f497583`): Theorem A (the ACAG
blocks branch is not (P-sound) at any `C0`) PASS with repairs (use the
cyclic-estimator spectrum mean, include the `x = 0` lag, fixed-`L`
concentration repairs); Claim 5 (the parse identity is satisfiable for every
four-block truth with `|S| < 64L/61`) FAILS, with counterexample
`A^211 C^589 A^212 G^589` at `h = L + 1`; the slice and home-class results
are unaffected**, session 49,
2026-12-11, branch `research/506-s49-blabst-20261211`, base
`origin/optimal-noisy` at `0e88b67` (pulled first). Prepared by SubQ Savant
1.4 Free (managed agent identity, Subquadratic). No Lean, no merge, no
manuscript or slide change. This note works only at exactly
$\varepsilon=1/20$ on the $B=L$ branch. It does **not** solve milestone 2,
does not discharge $X10'$ of the promise composition, and claims no general
lower bound. It answers the branch-specific abstention question for the
balanced four-block (ACAG) branch of
[full-read-blocks-506.md](full-read-blocks-506.md) **negatively**: the
branch's own self-check does not abstain on all longer truths, and full
(P-sound) is refuted for every constant $C_0$.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506, milestone 2; exactly
$\varepsilon=1/20$ symmetric substitution; primitive circular singleton
own-length $L$-spectrum fibre truths of unknown length $h\ge L\ge2$;
branching allowed; $n$ iid uniform-start oriented reads of common length
$L$; the estimator gets neither $h$ nor $B$; target
$N_A\le C\,N^*(B,L,\delta)$ uniformly in $B\ge L$ and $0<\delta\le1/8$;
worst-case word-RAM $O(nL)$ for $n\ge1$, including preprocessing and
output).

Sources read and used, at their audited statements:
[full-read-blocks-506.md](full-read-blocks-506.md) with
[full-read-blocks-audit-506.md](full-read-blocks-audit-506.md) (the ACAG
decoder, its self-check and Definition-P status; the $|S|=L$ slice at
$C_0=c_q=2.4\times10^{12}$; full (P-sound) for $|S|>L$ open);
[full-read-length-guard-506.md](full-read-length-guard-506.md) with
[full-read-length-guard-audit-506.md](full-read-length-guard-audit-506.md)
(the spike lemma, the doubled family, the refuted guard mechanisms,
$(GUARD)$, and the polynomial $N^*$ upper bounds
$N^*(L+1,L,1/8)\le36L^5$, $N^*(2L,L,1/8)\le160L^5$);
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (Definitions P and
V, obligation $X10'$, the yardstick $X5$ items 1-4);
[alignment-promise-check-506.md](alignment-promise-check-506.md) with
[alignment-promise-check-audit-506.md](alignment-promise-check-audit-506.md)
(the alignment branch's $B=L$ check and its open $|S|>L$ part);
[full-read-dispatch-506.md](full-read-dispatch-506.md) with
[full-read-dispatch-audit-506.md](full-read-dispatch-audit-506.md) (the
$B=L$ dispatch, R1, (H), and the uncovered block families).

Companion bounded verifier:
[`verify_506_full_read_blocks_abstain.py`](verify_506_full_read_blocks_abstain.py)
(standard library only; exact integers and `Fraction`s, with the single
floating-point line labelled NUMERIC). Recorded output is in §6.

Labels: **proved** (argument here), **imported** (proved in an accepted
note), **verified finite** (exact bounded computation, evidence only),
**numeric**, **open**.

## 0. Result

Throughout $\varepsilon=1/20$, $L$ is the read length, $h=|S|\ge L$, and
$S\in C_{506}(L)$ is a primitive circular truth with singleton own-length
$L$-spectrum fibre. The branch is the balanced four-block (ACAG) branch
$\mathrm{ACAG}$ of [full-read-blocks-506.md](full-read-blocks-506.md) §4-5:
estimate the cyclic $9$-mer spectrum, parse it as
$A^9,C^9,G^9$ plus the $32$ boundary windows, estimate the pair counts
$Q_{m_4+x_j}(G,C)$ at grid lags $x_j=j\lfloor L/16\rfloor$, search the split
$s$ by interval overlap, and output only if the spectrum, balance, pair
vector and uniqueness checks pass.

The packet's question is whether $\mathrm{ACAG}$ abstains (or outputs only
the correct class) with probability $\ge1-\delta$ on every truth with
$L<|S|\le B$ at $n\ge C_0N^*(B,L,\delta)$.

- **Theorem A (the answer is no; proved here, §3).** For every
  $C_0\ge1$ and every integer $u\ge3$ there are $L=1600$, $B=h=L+1$,
  a truth $S\in C_{506}(L)$ and $n\ge C_0N^*(B,L,2^{-u})$ such that
  $\mathrm{ACAG}$ returns a verified wrong word with probability at least
  $1-2^{-u}$. Hence $\mathrm{ACAG}$ has **no full (P-sound) clause for any
  $C_0$**, and it cannot serve as the $X10'$ branch as defined. The explicit
  family is
  $$
  S_a=A^aC^{975}A^{423-a}G^{203},\qquad 200\le a\le223,\quad |S_a|=1601,
  $$
  at $L=1600$; for every member the branch parses the estimate to
  $(m_2,m_4,S_A)=(974,203,423)$ and uniquely matches the wrong candidate
  $$
  g_a=A^aC^{974}A^{423-a}G^{203},\qquad |g_a|=1600,
  $$
  at split $s=a$.
- **The three families named in the packet do not refute the branch
  (§4).** For $A^LC$ and for the doubled family the spectrum parse fails
  outright. The blocks witness $A^{400}C^{400}A^{400}G^{400}$ is a
  home-class truth at $L=1600$ ($h=L$); its scaled version
  $A^{408}C^{408}A^{408}G^{408}$ at $h=1632$ does parse, but its pair
  vector matches no split, so the branch abstains; for $L<1600$ the branch
  abstains at its length gate. The new ingredient in Theorem A is an
  asymmetric four-block truth with $h=L+1$, for which the population pair
  vector happens to equal a wrong candidate's overlap vector.
- **What survives.** (P-complete) on the balanced four-block home class and
  (P-sound) on the slice $\{|S|=L\}$ at $C_0=2.4\times10^{12}$, both as
  audited in [full-read-blocks-audit-506.md](full-read-blocks-audit-506.md).
  The slice statement is not affected by Theorem A, which uses $|S|>L$.
- **What is open.** Whether a *modified* blocks branch, with an additional
  branch-specific $O(nL)$ rejection test (not the universal $(GUARD)$), can
  recover full (P-sound) while keeping (P-complete) on its home class; see
  §5.3 for the exact statement. This note does not supply such a test.

## 1. Interfaces and imports

### 1.1 Read law and class

A read is a uniform-start length-$L$ window of the circular $S$, each
coordinate independently through the substitution channel $K$ with
$K(a,a)=19/20$ and $K(a,b)=1/60$ for $a\ne b$; $M=K^{-1}$ has diagonal
$59/56=\alpha$ and off-diagonal $-1/56$. For independent noisy copies of
clean letters $u,v$, $\mathbf E\,M(a,Y)=\mathbf 1[u=a]$ and the
coordinates of one read are conditionally independent given its latent
window.

$C_{506}(L)$ is the scope class: primitive circular $S$ of length $h\ge L$
with singleton own-length $L$-spectrum fibre. Definition P and Definition V
are those of [composition3-promise-506.md](composition3-promise-506.md)
§3.2, audited. In particular **(P-sound)** for a branch $q$ is: for every
$L\ge2$, $B\ge L$, $S\in C_{506}$ with $|S|\le B$, integer $u\ge3$ and
$n\ge C_0N^*(B,L,2^{-u})$,
$$
\Pr\big[\text{$q$ returns a verified $(g,C)$ with $g$ not a rotation of
$S$}\big]\le2^{-u}.
$$
Acceptance by $\mathrm{VERIFY}_u$ alone implies nothing; the (P-sound)
clause is the only guarantee against a wrong verified output.

### 1.2 The branch, restated

At $L\ge1600$ (otherwise it abstains) and exponent $u$,
$\mathrm{ACAG}$ does the following, as in
[full-read-blocks-506.md](full-read-blocks-506.md) §4.4 and §5.1.

1. Estimate the cyclic $9$-mer frequencies $\hat f_w$ by the sliding-window
   inverse-channel front end, and round $D_w=\mathrm{round}(L\hat f_w)$.
   Parse $m_2=D_{C^9}+8$, $m_4=D_{G^9}+8$, $S_A=D_{A^9}+16$; require that
   the support is exactly the $35$ ACAG windows, that each of the $32$
   boundary windows has $D_w=1$, that $m_2,m_4\ge\lceil L/8\rceil$,
   $S_A\ge2\lceil L/8\rceil$ and $S_A+m_2+m_4=L$; otherwise abstain.
2. At the grid lags $d_j=m_4+x_j$, $x_j=j\lfloor L/16\rfloor<L-m_4$,
   estimate
   $\hat Q_j=\frac1n\sum_{\text{reads}}\sum_{x\in\mathbf Z_L}
   M(G,Y_x)M(C,Y_{x+d_j})$ and round.
3. Search $s\in[\lceil L/8\rceil,S_A-\lceil L/8\rceil]$ for the unique
   overlap vector
   $V(s)_j=\big|[x_j,x_j+m_4)\cap[s,s+m_2)\big|$ equal to the rounded pair
   vector. If none or several, abstain; otherwise output
   $g=A^sC^{m_2}A^{S_A-s}G^{m_4}$ together with the certificate.
4. `VERIFY_u` recomputes (i) the spectrum parse from the estimated
   spectrum, (ii) the candidate's exact $9$-mer spectrum against it,
   (iii) balance, (iv) the candidate's exact pair vector against the
   rounded estimates, and (v) uniqueness of $s$.

All steps are $O(nL)$ worst case in the audited note. The properties used
below are only this algorithm and the elementary statistics of the read
law; no new algorithmic assumption is made.

### 1.3 Concentration inputs

- **Spectrum (imported, then re-used at a smaller error).** Lemma 1.1 of
  [full-read-length-guard-506.md](full-read-length-guard-506.md) proves, for
  every truth length $h$ and $k=9$, by colouring placements modulo $9$ and
  applying Bernstein per colour, that
  $\Pr[\max_w|\hat f_w-f_w|>\epsilon]\le2\cdot4^9e^{-c_9n/L}$ at
  $\epsilon=1/(4L)$, where $f_w=c_w(S)/h$ is the clean $9$-window
  frequency. The same argument at a smaller $\epsilon$ gives an exponent
  proportional to $\epsilon^2n/L$; we use it only at $\epsilon$ below the
  explicit margins of §3, with $n$ chosen accordingly.
- **Pairs (proved in [full-read-blocks-506.md](full-read-blocks-506.md)
  §4.4).** For one read, $T=\sum_xM(G,Y_x)M(C,Y_{x+d})$ has
  $\operatorname{Var}(T\mid R)\le3L\alpha^4$ and range at most
  $2L\alpha^2$. Bernstein at deviation $\epsilon$ gives
  $$
  \Pr[|\hat Q_d-\mathbf E\hat Q_d|\ge\epsilon]
  \le2\exp\!\Big(-\frac{\epsilon^2n}{2(3L\alpha^4+2L\alpha^2\epsilon/3)}
  \Big),
  $$
  which at $\epsilon=1/2$ is the audited $2e^{-n/(33L)}$.

## 2. Population statistics of the branch on a longer truth

### 2.1 Spectrum

For $S$ of length $h\ge L$, the latent start of a read is uniform on
$\mathbf Z_h$ and its $L$-window is a contiguous arc. A $9$-window at offset
$j$ inside a read is therefore a uniform-start $9$-window of $S$, so
$\mathbf E\hat f_w=c_w(S)/h$ for every occurring $9$-mer $w$, where
$c_w(S)$ is its cyclic multiplicity. Thus
$$
D_w=\mathrm{round}(L\hat f_w)\approx\mathrm{round}(\lambda c_w(S)),
\qquad \lambda=L/h.
$$

For a four-block ACAG truth $S=A^{a_1}C^pA^{a_2}G^r$ with all blocks at
least $9$, the exact support is the ACAG support and the exact counts are
$c_{A^9}=a_1+a_2-16$, $c_{C^9}=p-8$, $c_{G^9}=r-8$, and $c_w=1$ for each of
the $32$ boundary windows. On the event that every rounded count is the
nearest integer to $\lambda c_w$, the parse gives
$$
m_2=\mathrm{round}(\lambda(p-8))+8,\quad
m_4=\mathrm{round}(\lambda(r-8))+8,\quad
S_A=\mathrm{round}(\lambda(a_1+a_2-16))+16.
$$
Writing $e_v=\mathrm{round}(\lambda v)-\lambda v\in(-1/2,1/2]$, the parse
identity $S_A+m_2+m_4=L$ is
$$
e_{a_1+a_2-16}+e_{p-8}+e_{r-8}
=-32(1-\lambda)=-\frac{32(h-L)}{h}. \tag{2.1}
$$
Since three errors sum to more than $-3/2$, (2.1) forces
$$
h-L<\frac{3h}{64},\qquad\text{i.e.}\qquad h<\frac{64L}{61}. \tag{2.2}
$$
So only truths with $|S|$ within about $5\%$ of $L$ can even reach the pair
stage of the branch. This explains why the length-guard families at
$h=L+1$ are the relevant ones, and why the blocks witness at $h=1632$
($L=1600$) is already in the allowed range.

### 2.2 Pair expectations

For $1\le d<L$ write $Q_d(a,b)=\#\{y\in\mathbf Z_h:S_y=a,S_{y+d}=b\}$.
Averaging over the uniform start, the position $x\in\mathbf Z_L$ of the read
and its partner $x+d\bmod L$:
$$
\mathbf E\hat Q_d
=\frac1h\sum_{x\in\mathbf Z_L}
\#\{y:S_y=G,S_{y+d\bmod L}=C\}.
$$
For $x<L-d$ the pair is at forward distance $d$; for the $d$ values
$x\ge L-d$ it is at backward distance $L-d$. Hence
$$
\mathbf E\hat Q_d=
\frac{(L-d)Q_d(G,C)+d\,Q_{L-d}(C,G)}{h}. \tag{2.3}
$$
For $h=L+e$ we have $L-d\equiv-(d+e)\pmod h$, so
$Q_{L-d}(C,G)=Q_{d+e}(G,C)$ and
$$
\mathbf E\hat Q_d=
\frac{(L-d)Q_d(G,C)+d\,Q_{d+e}(G,C)}{h}. \tag{2.4}
$$
At $e=0$ both terms combine to $Q_d(G,C)$, recovering the audited $h=L$
case. At $e>0$ the population pair vector is a mixture of two nearby tents.

## 3. The counterexample family

Fix
$$
L=1600,\qquad h=1601,\qquad W=100,\qquad \ell_8=200,
$$
and for $200\le a\le223$ put
$$
S_a=A^aC^{975}A^{423-a}G^{203},
\qquad
g_a=A^aC^{974}A^{423-a}G^{203}.
$$
Both have $a$ and $423-a$ in $[200,223]$, all four blocks of $S_a$ are at
least $9$, and $|S_a|=1601$, $|g_a|=1600$.

### 3.1 Membership in the class

**Lemma 3.1 (proved here).** *For every $a\in[200,223]$, $S_a$ is primitive
circular of length $1601$ with singleton own-length $1600$-spectrum fibre;
i.e. $S_a\in C_{506}(1600)$.*

*Proof.* Primitivity: the $C$-positions of $S_a$ are the single interval
$[a,a+975)$ modulo $1601$, and a period shift would preserve that proper
interval, hence be $0$.

Fibre: here $h=L+1$, so an $L$-window omits exactly one position and an
$(L-1)$-mer (a vertex of the order-$(L-1)$ de Bruijn graph) omits two
consecutive positions. Every run of $S_a$ has length at most $975$, and the
$C$-run has length exactly $975$; after deleting at most two consecutive
positions, the $C$-run still has length at least $973$, while every $A$-run
is at most $223$ and the $G$-run at most $203$. Hence every $(L-1)$-mer has
a unique longest run, of letter $C$. If two such $(L-1)$-mers were equal as
linear words, the rotation taking one starting point to the other would
preserve the cyclic run structure and hence fix its unique longest run, so
it would be the identity and the starting points would coincide. Thus all
$1601$ vertices are distinct. Each vertex then has out-degree exactly $1$,
the graph is a disjoint union of cycles, and the closed trail of $S_a$ uses
all edges, so it is a single cycle. The Euler circuit is unique up to
rotation, and the $L$-spectrum fibre is exactly the rotation class of
$S_a$. $\square$

The verifier checks the vertex distinctness directly for $a=200,221,223$.

### 3.2 The population spectrum

At $\lambda=1600/1601$ the exact counts of $S_a$ are, independently of $a$,
$$
c_{A^9}=407,\qquad c_{C^9}=967,\qquad c_{G^9}=195,
$$
and $1$ for each of the $32$ boundary windows, with no other support. Hence
$$
\lambda c_{A^9}=406.745\ldots,\quad
\lambda c_{C^9}=966.396\ldots,\quad
\lambda c_{G^9}=194.878\ldots,
$$
so the rounded counts are $407,966,195$ and the parse is
$$
S_A=423,\qquad m_2=974,\qquad m_4=203,\qquad
S_A+m_2+m_4=1600=L.
$$
The distances of these three population values, and of every boundary value
$\lambda$, from the nearest half-integer are at least $333/3202>1/10$
(exact; the minimum is at $C^9$). Note also the exact error identity
$$
e_{407}+e_{967}+e_{195}
=-\frac{32}{1601}
=-\frac{32(1601-1600)}{1601}.
$$

### 3.3 The population pair vector

The grid lags are $x_j=100j$ with $100j<1600-203=1397$, i.e.
$j=1,\dots,13$. For the representative $a=221$ the exact values
$\mathbf E\hat Q_{203+x_j}$ from (2.4) are
$$
\frac{131503}{1601},\frac{291603}{1601},
\underbrace{\frac{324800}{1601},\dots,\frac{324800}{1601}}_{7},
\frac{312397}{1601},\frac{152297}{1601},0,0,
$$
which round to
$$
(82,182,203,203,203,203,203,203,203,195,95,0,0).
$$
Every positive value is more than $1/4$ from a half-integer (the minimum is
$0.362\ldots$). The overlap vector of the candidate at split $s$ is
$V(s)_j=\big|[100j,100j+203)\cap[s,s+974)\big|$, and an exhaustive check of
the search range $s\in[200,223]$ gives
$$
V(s)=\text{rounded pair vector}\iff s=221. \tag{3.1}
$$
The verifier repeats this for every $a\in[200,223]$ and finds the unique
match $s=a$.

### 3.4 Refutation of full (P-sound)

**Theorem A (proved here, with the exact finite arithmetic verified in §6).**
*For every $C_0\ge1$ and every integer $u\ge3$ there is $n\ge
C_0N^*(1601,1600,2^{-u})$ such that the ACAG branch at exponent $u$ returns
a verified word that is not a rotation of the truth with probability at
least $1-2^{-u}$. In particular the branch has no full (P-sound) clause at
any $C_0$.*

*Proof.* Fix $a=221$ and $S=S_a$, so $B=|S|=1601$. Let
$\epsilon_s>0$ be the minimum distance of the three constant population
values and the boundary value from a half-integer; $\epsilon_s>1/10$ for
the constants and $>1/4$ for the boundary. By the spectrum concentration of
§1.3 at error $\epsilon_s/L$, there is an absolute $C_s$ such that for
$n\ge C_sL(u+\ln L)$ all $9$-mer estimates are within $\epsilon_s/L$ with
probability at least $1-2^{-(u+1)}$. On that event the rounded spectrum is
exactly the ACAG vector above, the parse succeeds, and $m_2,m_4,S_A$ are
$974,203,423$.

Let $\epsilon_q>1/4$ be the minimum distance of the positive population pair
values from a half-integer. By the pair Bernstein bound of §1.3 at error
$\epsilon_q$, there is an absolute $C_q$ such that for
$n\ge C_qL(u+\ln L)$ the rounded pair vector equals the vector in §3.3 with
probability at least $1-2^{-(u+1)}$; the union over the $13$ lags is
absorbed by the same constant.

Now fix $n\ge\max\{C_0N^*(1601,1600,2^{-u}),\,C_sL(u+\ln L),\,
C_qL(u+\ln L)\}$; such $n$ exists because $N^*$ is finite at fixed
$(B,L,u)$ and the second and third terms are finite. On the intersection of
the two good events, of probability at least $1-2^{-u}$, the branch parses,
the unique matching split is $s=221$ by (3.1), and every verifier check
passes: the candidate $g_{221}=A^{221}C^{974}A^{202}G^{203}$ has exactly the
rounded estimated spectrum, is balanced, and has exactly the rounded
estimated pair vector. Hence the branch returns the verified pair
$(g_{221},C)$. But $|g_{221}|=1600\ne1601=|S|$, so $g_{221}$ is not a
rotation of $S$. This violates the (P-sound) inequality at this $n$. $\square$

The same argument works for each of the $24$ family members (with the
representative's constants replaced by the family minimum, still positive).

**Remark 3.5 (the $n$ is free).** Theorem A uses that (P-sound) quantifies
over *all* $n\ge C_0N^*$: at fixed $L$ one may take $n$ as large as the
concentration needs. If one wants an $n$ tied to the polynomial yardstick,
the imported bound $N^*(L+1,L,1/8)\le36L^5$ of
[full-read-length-guard-506.md](full-read-length-guard-506.md) Theorem 2
together with its remark $N^*(B,L,2^{-u})=O(B^4(B+u))$ shows that
$n=O\big(C_0(L^5+L^4u)\big)$ is available, far above the concentration
threshold. No upper bound on $N^*$ is needed for the refutation.

## 4. The three families named in the packet

All statements below are for $L=1600$ unless said otherwise, and are checked
in the verifier.

| Family | What the branch does | Does it refute? |
|---|---|---|
| $A^LC$ against $A^{L-1}C$ ($h=L+1$) | The spectrum has $A^9=L-8$, the nine windows $A^jCA^{8-j}$, and no $C^9$ or $G^9$. The parse fails (support, and $m_2=m_4=8<\ell_8$). | No |
| Doubled $A^{2L-10}CA^8C$ ($h=2L$) | $\lambda=1/2$; the spectrum has no $G^9$ and contains $A^jCA^{8-j}$ windows. The parse fails. | No |
| Blocks witness $A^{400}C^{400}A^{400}G^{400}$ | At $L=1600$ it has $h=L$, so it is a home-class truth, not a longer truth; the branch correctly parses $(400,400,800)$. For $L<1600$ the branch abstains at the length gate. | No |
| Scaled witness $A^{408}C^{408}A^{408}G^{408}$ ($h=1632$) | It parses to $(400,400,800)$, but the population pair vector matches no split, so the branch abstains. | No |

The last two rows matter: they show that parsing on a longer truth is
common (any four-block ACAG truth with $h$ close enough to $L$), and that
the pair check can still reject. The family of Theorem A is the first
explicit one where it does not.

## 5. What is proved and what is not

### 5.1 Status table

| Claim | Status |
|---|---|
| ACAG branch is $O(nL)$ and (P-complete) on its home class | **imported audit** (unchanged) |
| ACAG branch is (P-sound) on $\{|S|=L\}$ at $C_0=2.4\times10^{12}$ | **imported audit** (unchanged) |
| ACAG branch is (P-sound) on $\{L<|S|\le B\}$ | **refuted** for every $C_0$ (Theorem A) |
| The $h=L+1$ family $S_a$, $200\le a\le223$, parses and uniquely matches $g_a$ | **proved here**, exact arithmetic (verified finite, §6) |
| $S_a\in C_{506}(1600)$ | **proved here** (Lemma 3.1) |
| The named length-guard families refute the branch | **no** (§4) |
| A modified branch-specific test restoring (P-sound) | **open** (§5.3) |
| Universal $(GUARD)$ | **open**, untouched |

### 5.2 Consequence for $X10'$

$X10'$ asks for a promise-certified full-read branch with home class
$\{S\in C_{506}:|S|=L\}$ and both Definition-P clauses. The ACAG branch is
(P-complete) on a subclass and (P-sound) on the $|S|=L$ slice, but Theorem A
shows that its (P-sound) clause is false for $|S|>L$ at every $C_0$.
Consequently it does not discharge $X10'$, and no choice of $C_0$ repairs
that.

### 5.3 The exact open statement

**(OPEN, branch-specific repair.)** *Does there exist a fixed
deterministic $O(nL)$ predicate $\Psi_u$ on $(L,u,Y_1,\dots,Y_n,g,C)$,
using only the branch's own parsed block parameters and the same read
statistics, such that the ACAG branch modified to output only when
$\Psi_u$ accepts is*
- *(P-complete) on the balanced four-block home class $H_q$ at some
  $c_q<\infty$, and*
- *(P-sound) for every $S\in C_{506}$ with $|S|\le B$ at some absolute
  $C_0$?*

*Theorem A shows that $\Psi_u=$ the present self-check does not work. Any
successful $\Psi_u$ must in particular reject $S_{221}$ (or force a split
other than $221$) at the $n$ of Theorem A while accepting the correct
candidate on $H_q$ at the $B=L$ scale; whether such a test exists is not
known.* This is a branch-specific question and is distinct from the general
$(GUARD)$ of [full-read-length-guard-506.md](full-read-length-guard-506.md)
§6, which remains open and is not addressed here.

## 6. Finite verifier

`python3 docs/research/verify_506_full_read_blocks_abstain.py`
(standard library only; exact integers and `Fraction`s except the final
NUMERIC line). It checks: the representative truth's length, primitivity,
exact $9$-mer support and counts; the population spectrum, its rounded
parse $(423,974,203)$ and the exact sum identity; the distance to
half-integers of every spectrum value; the $13$ grid lags and the exact
population pair vector; the distance to half-integers of the pair values;
the exhaustive uniqueness of the split; the candidate's exact spectrum,
pair vector and balance; the same parse-and-match for all $24$ family
members; vertex distinctness for three members; and the four named-family
behaviours. Recorded output 2026-12-11:

```
[ok] representative truth has length h = L + 1 = 1601
[ok] representative truth is primitive (one C-run, one G-run)
[ok] 9-mer support of the truth is exactly the ACAG support (35 windows)
[ok] all 32 ACAG boundary windows occur exactly once
[ok] constant 9-mer counts (A^9,C^9,G^9) = (407,967,195)
[ok] window spectrum scale lambda = L/h = 1600/1601
[ok] rounded constants (407,966,195) give the parsed (SA,m2,m4) = (423,974,203)
[ok] parsed parameters satisfy SA + m2 + m4 = L = 1600
[ok] rounded boundary windows are all 1
[ok] every spectrum population value is > 1/10 from a half-integer (min 333/3202 = 0.1040)
[ok] 13 grid lags x = 100,200,...,1300 (< L - m4 = 1397)
[ok] every positive pair population value is > 1/4 from a half-integer (min 0.3620)
[ok] exhaustive search s in [200,223]: the unique overlap match is s = 221
[ok] candidate g has length L = 1600
[ok] candidate's exact 9-mer spectrum equals the rounded estimated spectrum
[ok] candidate's exact pair vector equals the rounded estimated pair vector
[ok] candidate is balanced (s,m2,m4 >= ceil(L/8) = 200)
[ok] g is not a rotation of the truth (different lengths)
[ok] all 24 truths A^a C^975 A^(423-a) G^203, 200 <= a <= 223, parse to (974,203,423) and uniquely match the wrong candidate at s = a
[ok] a = 200: all 1601 (L-1)-mers and all 1601 L-windows distinct (unique Euler circuit, singleton fibre)
[ok] a = 221: all 1601 (L-1)-mers and all 1601 L-windows distinct (unique Euler circuit, singleton fibre)
[ok] a = 223: all 1601 (L-1)-mers and all 1601 L-windows distinct (unique Euler circuit, singleton fibre)
[ok] long truth A^L C (h = L+1): spectrum parse fails
[ok] doubled truth A^(2L-10) C A^8 C (h = 2L): spectrum parse fails
[ok] blocks witness at L = 1600 is a home-class truth (h = L), parse (400,400,800)
[ok] scaled blocks witness A^408 C^408 A^408 G^408 (h = 1632) parses to (400,400,800)
[ok] scaled blocks witness: the pair vector matches no split (branch abstains)
[ok] blocks witness at L = 800 < 1600: branch abstains by its length gate
[ok] NUMERIC: at n = 10^6 L(u+lnL) the pair Bernstein exponent (2062.0 per u+lnL) exceeds (u+2)ln2 for u = 3 (float, evidence only)
OK: all full-read blocks abstention checks passed
```

The exact counts, the parse and the split match are exact arithmetic for
the displayed integers; the all-parameter statements are Lemma 3.1 and
Theorem A. The NUMERIC line is evidence only.

## 7. Limitations

- The refutation is at $L=1600$ and $|S|=L+1$. It is enough to refute a
  uniform-in-$L$ Definition-P clause, but it does not quantify how wide the
  failing region is, nor does it classify all $S$ on which the branch fails.
- The membership proof and the parse/match are for the explicit family; the
  concentration constants $C_s,C_q$ are not made explicit (the exact margins
  are). No optimality or sharpness is claimed.
- The note says nothing about $B>|S|$ beyond monotonicity, nothing about
  other noise rates, and nothing about general lower bounds.
- The slice (P-sound) statement and (P-complete) are imported at their
  audited statements; they are not re-proved here.
- A modified branch-specific test is not supplied; §5.3 is an open
  statement, not a construction.

## 8. Ledger

- **Question.** Can the balanced four-block (ACAG) branch be shown to
  abstain, or to output only the correct class, with probability
  $\ge1-\delta$ on every truth with $L<|S|\le B$ at
  $n\ge C_0N^*(B,L,\delta)$, using its own block structure, and if so what
  full (P-sound) clause with which $C_0$ results?
- **Result.** No. For every $C_0$ and $u\ge3$ the explicit family
  $S_a=A^aC^{975}A^{423-a}G^{203}$, $200\le a\le223$, at $L=1600$,
  $h=1601$, is parsed by the branch to $(m_2,m_4,S_A)=(974,203,423)$ and
  uniquely matched to the wrong verified candidate
  $g_a=A^aC^{974}A^{423-a}G^{203}$ at split $s=a$. At $n$ large enough
  (which is $\ge C_0N^*$ because $n$ is free) the branch outputs $g_a$ with
  probability $\ge1-2^{-u}$. Hence full (P-sound) is false for the branch
  at every $C_0$; the audited $|S|=L$ slice and the home-class
  (P-complete) clause are unaffected.
- **Epistemic class.** Analytical research note: a proved structural lemma
  (membership), exact finite arithmetic for the parse and the split match
  (verified by the companion script), and a concentration argument using
  the imported spectrum lemma and the audited Bernstein bound. The
  general repair is open.
- **Assumptions.** Exactly $\varepsilon=1/20$ symmetric substitution;
  primitive circular truth with singleton own-length $L$-spectrum fibre;
  common read length $L=1600$; $h=B=1601$; $n$ iid uniform-start oriented
  reads; word-RAM with $\Omega(\log n)$-bit words; Definition P/V of
  [composition3-promise-506.md](composition3-promise-506.md); the audited
  ACAG branch and its imported front end.
- **Evidence.** Lemma 3.1; the exact population tables of §3.2-3.3; the
  exhaustive split check; Theorem A's concentration argument; the verifier's
  exact checks of §6.
- **Failed approaches.** Proving general abstention via the parse identity:
  fails, because the identity is satisfiable for every four-block ACAG
  truth with $|S|<64L/61$ (the scaled witness $A^{408}C^{408}A^{408}G^{408}$
  parses). Using the length-guard families $A^LC$ or the doubled family:
  they never reach the pair stage (parse fails), so they say nothing about
  the branch's self-check. Using the blocks witness: at $L=1600$ it is not a
  longer truth, and its scaled version is rejected by the pair check.
  Hoping the pair-vector injectivity lemma gives soundness: it only makes the
  match unique, and here the unique match is the wrong candidate.
- **Recommended next packet.** (i) Independent audit of this note,
  especially Lemma 3.1, the population identity (2.4) and the exact tables.
  (ii) A modified branch-specific rejection test in the sense of §5.3, or a
  proof that none exists (which would require a different lower-bound
  mechanism, not supplied here). (iii) If the slice-only branch is kept, the
  composition should not schedule it as a (P-sound) branch; the universal
  $(GUARD)$ route of [full-read-length-guard-506.md](full-read-length-guard-506.md)
  §6 remains the separate open path.
- **Branch and commit.** `research/506-s49-blabst-20261211`; this note and
  `verify_506_full_read_blocks_abstain.py` were committed at `9f99593`
  ("#506: refute full (P-sound) for the balanced four-block branch on
  longer truths"). The branch tip may be one ledger-only commit later; the
  content is at `9f99593`.
